"""Finite Euler sections, reciprocal roots and two certified finite examples.

Run with Python 3.9+ and assertions enabled. No continuation or zero theorem
for an infinite Euler product is used. A single section cannot decide a limit.
"""

import sys
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt, prod


def section(n, places):
    """Local inversion followed by convolution, in the variable z."""
    # Each input is (r,t) with r=u/(1-u), u=b*q^(-a), t=2*a*log(q).
    # For E=exp(-t*z/(1-z)), (1-z)^2 E'=-t E and E'(0)=-t.
    c = [1] + [0]*n
    for r, t in places:
        e = [1, -t]
        for j in range(1, n):
            e.append(((2*j - t)*e[j] - (j-1)*e[j-1]) / (j+1))
        f = [1+r]
        for j in range(1, n+1):
            f.append(r*sum(e[h]*f[j-h] for h in range(1, j+1)))
        c = [sum(f[h]*c[j-h] for h in range(j+1)) for j in range(n+1)]
    return c


def denominator_method(n, places):
    """Multiply denominators in w=z/(1-z), invert once, then substitute."""
    # (1-u*exp(-tw))/(1-u) = 1+r*(1-exp(-tw)).
    d = [1] + [0]*n
    constant = 1
    for r, t in places:
        constant *= 1+r
        local = [1]
        power = 1
        for j in range(1, n+1):
            power = -t*power / j
            local.append(-r*power)
        for j in range(n, 0, -1):
            d[j] += sum(local[h]*d[j-h] for h in range(1, j+1))
    f = [constant]
    for j in range(1, n+1):
        f.append(-sum(d[h]*f[j-h] for h in range(1, j+1)))
    # The coefficient of z^j in w^h is binom(j-1,h-1) for j >= h >= 1.
    return [f[0]] + [sum(comb(j-1, h-1)*f[h] for h in range(1, j+1))
                     for j in range(1, n+1)]


def exact_coefficients():
    # Through order n both algorithms give polynomials of degree <= n+1
    # in each r (including the constant factor) and <= n in each t.
    # The rectangular grid therefore checks polynomial identities over Q.
    for count, n in ((1, 12), (2, 4)):
        grid = list(product(map(F, range(n+2)), map(F, range(n+1))))
        for places in product(grid, repeat=count):
            assert section(n, places) == denominator_method(n, places)
    # Nonintegral data, opposite signs and a repeated local parameter t.
    places = [(F(2, 3), F(3, 5)), (F(-1, 4), F(3, 5)),
              (F(1, 9), F(7, 2)), (F(0), F(11, 3))]
    assert section(16, places) == denominator_method(16, places)
    print("Coefficient identities verified through order 12 for one factor and 4 for two.")


def newton_means(c, order):
    """Return n^(-1) sum_i (1/z_i)^k for k=1,...,order, including repeats."""
    # The reversed polynomial, divided by c[0], is monic with roots 1/z_i.
    n = len(c)-1
    assert n > 0 and c[0] and c[n]
    sums = [F(n)]
    for k in range(1, order+1):
        rhs = k*c[k] if k <= n else 0
        rhs += sum(c[j]*sums[k-j] for j in range(1, min(n, k-1)+1))
        sums.append(-rhs / c[0])
    return [s/n for s in sums[1:]]


def pole_models():
    # For a=8, 1/(s(z)-1)=(1-z)/(7+9z) is its geometric principal part
    # minus 1/9. This rational model is separate from the finite Euler data.
    R, beta = F(7, 9), F(-9, 7)
    assert R < F(4, 5) and 16*(1-R**2) - (1+R)**2 == F(256, 81)
    for n in (2, 3, 9, 16, 31):
        c = [F(16, 63)*beta**j for j in range(n+1)]
        # The geometric section has roots -R times all nontrivial
        # (n+1)-st roots of unity. Check even the first two wraparounds.
        means = newton_means(c, 2*(n+1))
        for k, mean in enumerate(means, 1):
            assert mean == beta**k * (n if k % (n+1) == 0 else -1) / n
        assert abs(c[-1]/c[0])*R**n == 1
        # (Re alpha)^2 = (|alpha|^2 + Re(alpha^2))/2. The variance has a
        # nonzero limit, ruling out concentration at one real coordinate.
        assert means[0] == -beta/n
        second = (1/R**2 + means[1])/2
        assert second == F(n-1, 2*n)/R**2
        assert second - means[0]**2 == F((n-2)*(n+1), 2*n*n)/R**2

        c[0] -= F(1, 9)
        assert c[0] == F(1, 7)
        assert newton_means(c, n) == [(1-beta**k)/n for k in range(1, n+1)]
        # Coefficients of 7(1-beta*z) times the section, in increasing order.
        lhs = [7*(x - beta*y) for x, y in zip(c+[0], [0]+c)]
        assert lhs == [1, -1] + [0]*(n-1) + [(1-beta)*beta**n]
        assert sum(x*(-R)**j for j, x in enumerate(c)) > 0
    print("Reciprocal Newton means verified in both pole models for n = 2, 3, 9, 16, 31.")


# Integer fixed-point intervals [lo/SCALE, hi/SCALE]. All rounding is outward.
SCALE = 10**72


class Box:
    def __init__(self, lo, hi=None):
        if hi is None:
            lo = hi = lo*SCALE
        assert isinstance(lo, int) and isinstance(hi, int) and lo <= hi
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, x):
        if isinstance(x, int):
            x = Box(x)
        return Box(self.lo+x.lo, self.hi+x.hi)

    __radd__ = __add__

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        if isinstance(x, int):
            x = Box(x)
        ends = (self.lo*x.lo, self.lo*x.hi, self.hi*x.lo, self.hi*x.hi)
        return Box(min(ends)//SCALE, -((-max(ends))//SCALE))

    __rmul__ = __mul__

    def __truediv__(self, n):
        assert isinstance(n, int) and n > 0
        return Box(self.lo//n, -((-self.hi)//n))

    def abs_upper(self):
        return F(max(abs(self.lo), abs(self.hi)), SCALE)


def log_ratio(m, n):
    """Enclose log((1+x)/(1-x)), x=m/n in [0,1/3]."""
    assert 0 <= 3*m <= n and n > 0
    # Each of 80 summands loses less than one unit. The omitted tail is
    # at most 2*(1/3)^161/(1-1/9), also less than one scaled unit.
    assert 9*SCALE < 4*3**161
    low = sum(2*SCALE*m**j // (j*n**j) for j in range(1, 161, 2))
    return Box(low, low+81)


def finite_data(n, d):
    a = 4*d + 4
    cutoff = 2**((n+d-1)//d)
    log2 = log_ratio(1, 3)
    zeta, chi = [], []
    for p in range(2, cutoff+1):
        if any(p % h == 0 for h in range(2, isqrt(p)+1)):
            continue
        j = p.bit_length()-1
        t = 2*a*(j*log2 + log_ratio(p-2**j, p+2**j))
        zeta.append((Box(1)/(p**a-1), t))
        if p != 2:
            b = 1 if p % 4 == 1 else -1
            chi.append((Box(b)/(p**a-b), t))
    return cutoff, zeta, chi


def enclosed(n, places):
    c = section(n, places)
    other = denominator_method(n, places)
    assert len(c) == len(other) == n+1
    for x, y in zip(c, other):
        assert max(x.lo, y.lo) <= min(x.hi, y.hi)
        assert max(x.hi-x.lo, y.hi-y.lo)*10**50 < SCALE
    return c


def horner(c, x):
    value = c[-1]
    for coefficient in reversed(c[:-1]):
        value = value*x + coefficient
    return value


def rounded(x, digits=24):
    """Print a decimal only if the interval determines its rounding."""
    unit = SCALE//10**digits
    value = (x.lo + unit//2)//unit
    assert (2*value-1)*unit < 2*x.lo <= 2*x.hi < (2*value+1)*unit
    whole, part = divmod(abs(value), 10**digits)
    return ("-" if value < 0 else "") + f"{whole}.{part:0{digits}d}"


def bisect(c, lo, hi):
    """Refine a positive-to-negative sign change on the fixed-point grid."""
    for _ in range(100):
        m = (lo + hi)//2
        y = horner(c, Box(m, m))
        if y.lo > 0:
            lo = m
        else:
            assert y.hi < 0
            hi = m
    return Box(lo, hi)


def zero_free(c, radius):
    # For real coefficients set B(z)=P(radius*z), B*(z)=z^j B(1/z).
    # On the unit circle |B*|=|B|. If the reduced polynomial has no
    # boundary zeros then neither does B. With |b_j| < b_0, Rouche's
    # theorem gives the same interior count for B and b_0 B - b_j B*.
    b, power = [], Box(1)
    for v in c:
        b.append(v*power)
        power *= radius
    loss = F(1)
    while len(b) > 1:
        first, last = b[0], b[-1]
        assert 2*max(abs(last.lo), abs(last.hi)) < first.lo
        loss *= first.abs_upper() + last.abs_upper()
        b = [first*x - last*y for x, y in zip(b, reversed(b))][:-1]
    # On the boundary each reduction increases the modulus by at most
    # the indicated factor. The minimum principle now applies inside.
    assert F(b[0].lo, SCALE) / loss > F(1, 25)


def perturbations(z, derivative):
    """Rouche bounds for arbitrary complex errors <= 2^(-11) per coefficient."""
    center, radius, error = F(501, 512), F(1, 1024), F(len(z), 2048)
    assert center + radius < F(49, 50)
    assert 16*(1-(center+radius)**2) - (1-center+radius)**2 > F(1, 50)
    x = Box(501)/512
    assert horner(z, x).abs_upper() < F(1, 1000)
    assert horner(derivative, x).hi < -9*SCALE
    # On |z| <= 1 this bounds half the second derivative in modulus.
    assert sum(comb(j, 2)*c.abs_upper() for j, c in enumerate(z)) < 256
    # The linear Taylor term dominates on this small circle. For the
    # character section compare the error with the bound in zero_free.
    assert F(1, 1000) + 256*radius**2 + error < 9*radius
    assert error < F(1, 25)


def finite_examples():
    # A nonintegral n/d tests the ceiling. Check the center values separately.
    cutoff, zeta, chi = finite_data(7, 2)
    assert (cutoff, len(zeta), len(chi)) == (16, 6, 5)
    for data, signs in ((zeta, (1, 1, 1, 1, 1, 1)), (chi, (0, -1, 1, -1, -1, 1))):
        exact = prod(F(p**12, p**12-b) for p, b in zip((2, 3, 5, 7, 11, 13), signs))
        c0 = enclosed(7, data)[0]
        assert c0.lo <= exact*SCALE <= c0.hi

    n, d = 9, 1
    cutoff, zeta, chi = finite_data(n, d)
    assert (cutoff, len(zeta), len(chi)) == (512, 97, 96)
    z, c = enclosed(n, zeta), enclosed(n, chi)
    left, right = Box(97)/100, Box(49)/50
    positive, negative = horner(z, left), horner(z, right)
    assert positive.lo > 0 > negative.hi
    derivative = [j*z[j] for j in range(1, n+1)]
    assert horner(derivative, Box(left.lo, right.hi)).hi < 0
    root = bisect(z, left.lo, right.hi)
    # For a=8, g(x)=(1-x)(15+17x) exceeds 1/50 throughout the bracket.
    assert ((1-right)*(15+17*left)).lo > (Box(1)/50).hi
    zero_free(c, right)
    perturbations(z, derivative)
    print("Finite Euler sections with d = 1, n = 9 and cutoff 512.")
    print("Zeta section P(97/100) =", rounded(positive))
    print("Zeta section P(49/50)  =", rounded(negative))
    print("The zeta section has one simple real zero in (97/100, 49/50).")
    print("Its value rounded to 24 decimal places is", rounded(root))
    print("The nonprincipal character section modulo 4 has no zero on |z| <= 49/50.")
    print("With complex coefficient errors <= 2^(-11), the k = 50 test set")
    print("still contains a zeta section zero and no character section zero.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    sys.stdout.reconfigure(newline="\n")
    exact_coefficients()
    pole_models()
    finite_examples()
    print("All checks passed.")
