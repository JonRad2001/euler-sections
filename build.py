"""Build the manuscript from source. Run from any directory.

Use --verify-figures to check the plotted roots with the standard library only.
Build requirements: pdflatex with the packages listed in the TeX source, Python 3.10+,
pypdf and reportlab. No shell escape, remote assets or downloaded fonts.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from io import BytesIO
from math import isqrt
import re
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
FILE = "Sections"
TITLE = "Zeros of polynomial approximations to Euler products and Dirichlet series"
RUNNING = "ZEROS OF POLYNOMIAL APPROXIMATIONS"
PAGES = 23
EPOCH = "1798675200"  # date of manuscript, midnight UTC
MARGIN = 30 * 72 / 25.4


def folio(i, w, h):
    from pypdf import PdfReader
    from reportlab.pdfgen.canvas import Canvas
    from reportlab.lib.colors import HexColor
    buf = BytesIO()
    canvas = Canvas(buf, pagesize=(w, h), invariant=1, pageCompression=1)
    canvas.setFillColor(HexColor("#466072"))
    canvas.setFont("Helvetica", 8.5)
    canvas.drawString(MARGIN, h - 49, "JONATHAN RADECK     /     RESEARCH PREPRINT")
    canvas.setFont("Helvetica-Bold", 8.5)
    canvas.setFillColor(HexColor("#096E67"))
    canvas.drawRightString(w - MARGIN, h - 49, RUNNING)
    canvas.setStrokeColor(HexColor("#B4C7CD"))
    canvas.setLineWidth(0.55)
    canvas.line(MARGIN, h - 57, w - MARGIN, h - 57)
    canvas.line(MARGIN, 61, w - MARGIN, 61)
    canvas.setFillColor(HexColor("#466072"))
    canvas.setFont("Helvetica", 8.5)
    canvas.drawString(MARGIN, 44, "31 December 2026     /     Preprint v1")
    canvas.setFillColor(HexColor("#174862"))
    canvas.setFont("Helvetica-Bold", 9.5)
    canvas.drawRightString(w - MARGIN, 44, f"{i:02}   /   {PAGES:02}")
    canvas.save()
    return PdfReader(buf).pages[0]


def build():
    from pypdf import PdfReader, PdfWriter
    environment = {**os.environ, "SOURCE_DATE_EPOCH": EPOCH, "FORCE_SOURCE_DATE": "1",
                   "TZ": "UTC", "MIKTEX_ENABLEINSTALLER": "0"}
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        tmp = Path(tmp)
        source = FILE + ".tex"
        shutil.copyfile(HERE / source, tmp / source)
        version = subprocess.check_output(["pdflatex", "--version"], env=environment)
        options = ["--disable-installer"] if b"MiKTeX" in version else []
        for _ in range(3):
            r = subprocess.run(["pdflatex", *options, "-no-shell-escape", "-interaction=nonstopmode",
                                "-halt-on-error", source], cwd=tmp, env=environment,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if r.returncode:
                raise RuntimeError(r.stdout.decode(errors="replace")[-2000:])
        log = (tmp / (FILE + ".log")).read_text(errors="replace")
        for marker in ["Overfull", "Missing character:", "undefined references",
                       "undefined citations", "multiply defined", "Label(s) may have changed"]:
            if marker in log:
                raise RuntimeError("Typesetting error: " + log[log.index(marker):][:350])
        reader = PdfReader(tmp / (FILE + ".pdf"))
        if len(reader.pages) != PAGES:
            raise RuntimeError(f"Check page breaks: found {len(reader.pages)} pages")
        writer = PdfWriter(clone_from=reader)
        for i, page in enumerate(writer.pages, 1):
            page.merge_page(folio(i, float(page.mediabox.width), float(page.mediabox.height)))
            page.compress_content_streams()
        writer.add_metadata({
            "/Title": TITLE,
            "/Subject": "Analytic number theory, research preprint v1, 31 December 2026",
            "/Author": "Jonathan Radeck (project lead), with GPT-6.3 Astra in Codex",
            "/Creator": "pdfLaTeX, ReportLab and pypdf",
            "/Producer": "Jonathan Radeck research project",
            "/CreationDate": "D:20261231", "/ModDate": "D:20261231",
        })
        dest = HERE / (FILE + ".pdf")
        writer.write(dest)
        result = PdfReader(dest)
        if len(result.pages) != PAGES or len(result.outline) != PAGES:
            raise RuntimeError("Missing pages or bookmarks")
        print(dest.name, PAGES, "pages")


# Fixed-point intervals [lo, hi] / SCALE. All endpoint operations are integer.
SCALE = 10**40
ONE = (SCALE, SCALE)
ZERO = (0, 0)
DEGREE = 16


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def times(a, k):
    return (a[0]*k, a[1]*k) if k >= 0 else (a[1]*k, a[0]*k)


def divide(a, k):
    # k > 0. Python's // rounds down, including on negative inputs.
    return a[0]//k, -((-a[1])//k)


def product(a, b):
    ab = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return divide((min(ab), max(ab)), SCALE)


def log_ratio(m, d):
    """Enclose 2 atanh(m/d) for 0 <= m/d <= 1/3."""
    # Tail <= (9/4) * 3^(-101) < 1/SCALE. Each floor loses < 1 unit.
    if not 0 <= 3*m <= d or not 9*SCALE < 4*3**101:
        raise ArithmeticError("logarithm bound")
    num, den, lower = 2*m*SCALE, d, 0
    for k in range(50):
        lower += num // ((2*k+1)*den)
        num *= m*m
        den *= d*d
    return lower, lower+51


def update(c, e, p8, sign):
    # Multiply in place by (1 - sign * E / p^8)^(-1).
    for j in range(len(c)):
        acc = ZERO
        for ell in range(1, j+1):
            acc = add(acc, product(e[ell], c[j-ell]))
        c[j] = divide(add(times(c[j], p8), times(acc, sign)), p8-sign)


def coefficients():
    n = DEGREE
    zeta = [ONE] + [ZERO]*n
    beta = zeta.copy()
    y = 2**n
    sieve = bytearray([1])*(y+1)
    for p in range(2, isqrt(y)+1):
        if sieve[p]:
            for j in range(p*p, y+1, p):
                sieve[j] = 0
    log2 = log_ratio(1, 3)
    primes = 0
    for p in range(2, y+1):
        if not sieve[p]:
            continue
        primes += 1
        h = p.bit_length()-1
        logp = add(times(log2, h), log_ratio(p-2**h, p+2**h))
        negx = times(logp, -16)
        e = [ONE, negx]
        for j in range(1, n):
            t = product(add(times(ONE, 2*j), negx), e[j])
            e.append(divide(add(t, times(e[j-1], 1-j)), j+1))
        update(zeta, e, p**8, 1)
        if p > 2:
            update(beta, e, p**8, 1 if p % 4 == 1 else -1)
    if primes != 6542:
        raise ArithmeticError("prime count")
    return zeta, beta


def evaluate(coeffs, x, y):
    """Exact Horner evaluation for real rational coefficients at x+iy."""
    u = v = Q(0)
    for b in reversed(coeffs):
        u, v = u*x-v*y+b, u*y+v*x
    return u, v


def verify(name, intervals, counts):
    source = (HERE / (FILE + ".tex")).read_text(encoding="utf-8-sig")
    data = re.search(r"\\def\\" + name + r"\{([^}]+)\}", source)[1]
    centers = []
    for item in data.split(","):
        x, y = map(Q, item.strip().split("/"))
        centers.extend(((x, y), (x, -y)))
    if len(centers) != DEGREE or len(intervals) != DEGREE+1:
        raise ArithmeticError("point count")
    rho, bound = Q(1, 10**7), Q(5, 4)
    coeffs = [Q(lo, SCALE) for lo, hi in intervals]
    deriv = [j*b for j, b in enumerate(coeffs) if j]
    err = sum(Q(hi-lo, SCALE)*bound**j for j, (lo, hi) in enumerate(intervals))
    tail = sum(j*(j-1)//2*abs(b)*bound**(j-2) for j, b in enumerate(coeffs) if j >= 2)
    inside = [0, 0]
    ratios = []
    for i, (x, y) in enumerate(centers):
        if x*x+y*y >= (bound-rho)**2:
            raise ArithmeticError("disk outside the bound")
        if any((x-u)**2+(y-v)**2 <= 4*rho*rho for u, v in centers[:i]):
            raise ArithmeticError("overlapping disks")
        residual = sum(map(abs, evaluate(coeffs, x, y)))
        slope = max(map(abs, evaluate(deriv, x, y)))
        ratio = (residual + err + tail*rho**2)/(rho*slope)
        if ratio >= Q(1, 10):
            raise ArithmeticError(f"Rouche test failed at {x}, {y}")
        ratios.append(ratio)
        for j, radius in enumerate((Q(4, 5), Q(1))):
            if x*x+y*y < (radius-rho)**2:
                inside[j] += 1
            elif x*x+y*y <= (radius+rho)**2:
                raise ArithmeticError("uncertain radial comparison")
    if inside != counts:
        raise ArithmeticError("unexpected counts")
    print(name, len(centers), "isolated roots. Within 4/5 and 1:", *inside)
    print("Largest Rouche ratio (rounded):", round(float(max(ratios)), 6))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--verify-figures", action="store_true",
                        help="certify both root plots without building the PDF")
    if parser.parse_args().verify_figures:
        zeta, beta = coefficients()
        verify("zetapoints", zeta, [2, 16])
        verify("betapoints", beta, [0, 4])
    else:
        build()
