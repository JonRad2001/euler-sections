# Zeros of polynomial approximations to Euler products and Dirichlet series

[Preprint v1](Sections.pdf) · 31 December 2026 · [LaTeX source](Sections.tex) · [Cite iis:2612.02145](https://isitsolved.com/journal/2612.02145/zeros-of-polynomial-approximations-to-euler-products-and)
Project lead [Jonathan Radeck](https://github.com/JonRad2001)

[External Lean check](https://isitsolved.com/lean/receipts/a1220b3a3f6b) · 16 selected theorems accepted at [2332316](https://github.com/JonRad2001/euler-sections/tree/2332316910c2ac1ec92dadff998e47df31944070/Lean). See the [scope of the proof](#formal-scope-and-contributions) for the separate local comparison with the original H2 statement.

The paper gives two ways to distinguish failure of holomorphic continuation from a genuine zero off the critical line. Each uses zeros of polynomials formed from finitely many inputs. The tests concern a sequence of polynomials. A finite list of successful stages does not establish either criterion.

## Gaussian sections of Dirichlet series

Let $A(s)=\sum_{n\ge1}a_n n^{-s}$ converge absolutely for $\Re s>1$ and suppose its sum is not identically zero. Put $\Omega=\{s:\Re s>0\}$ and $\Lambda=\{s:\Re s=1/2\}$. For $N\ge2$ write $t=\log N$ and form

$$
B_N(s)=\sum_{n\le N^4}a_n w_N(n)n^{-s},
\qquad w_N(n)=\frac{1}{\sqrt\pi}\int_{(\log n-t)/\sqrt t}^\infty e^{-u^2}\,du .
$$

Let $G_N$ be the Taylor polynomial of $B_N$ at zero through degree $d_N$, allowing complex errors at most $e^{-t^2}$ in each final coefficient. Choose nonnegative integers $d_N$ with $d_N/t\to\infty$ and $d_N=o(t^2)$, for example $d_N=\lceil t^{3/2}\rceil$. Count roots with multiplicity.

**Theorem D** in Section 13 gives two equivalences. Fix any admissible sequence of rows. In both tests, take every compact set $E\subset\Omega\setminus\Lambda$ separately.

| Analytic property of the sum | Equivalent condition on $G_N$ |
| --- | --- |
| Holomorphic continuation to $\Omega$ | The number of roots in $E$ is $o(\log N)$. |
| Holomorphic continuation to $\Omega$ with all zeros there on $\Lambda$ | Eventually there are no roots in $E$. |

Dyadic indices $N=2^m$ suffice. One may then use $d_N=m\lceil\sqrt m\rceil$ and approximate each final coefficient by a complex rational within $2^{-m^2}$. Section 21 gives a countable exhaustion by rational test sets and the exact integer quantifiers. With computable input coefficients, each individual stage can be reduced to real algebraic tests. No growth condition at large heights is imposed on a continuation.

**Theorem E** in Section 20 is local. Suppose $A$ extends to $\Re s>1/2$ and $s_0\in\Lambda$. Holomorphic continuation through $s_0$ is equivalent to the $o(\log N)$ bound on every compact subset strictly to the left of the line in some neighbourhood of $s_0$. The proof reflects local logarithmic potentials and recovers the continuation by inverting the dyadic Gaussian sums.

For example, the series with sum $1/(1-2^{1/2-s})$ has a pole at $1/2$. In any neighbourhood of the pole, some fixed compact set strictly to the left contains at least $c\log N$ roots for infinitely many dyadic $N$, with $c>0$. The lower bound holds simultaneously for all allowed coefficient errors and all integers $jt\le d_N\le t^2/j$ for a fixed integer $j\ge1$ (Section 21). Every admissible degree sequence eventually enters this range.

The entire sum $1-2^{3/4-s}$ has a simple zero at $3/4$. Each sufficiently small disk about that point eventually contains exactly one root. Thus the counting test holds while eventual exclusion fails.

## Disk sections of Euler products

Let $K$ be a number field, $S$ a finite set of finite places, $q_v$ the prime ideal norms and $|b_v|\le1$ outside $S$. Write

$$
L(s)=\prod_{v\notin S}(1-b_v q_v^{-s})^{-1}\qquad(\Re s>1).
$$

Fix an integer $d\ge1$. Write $a=4d+4$, $s(z)=a(1+z)/(1-z)$ and $Y_n=2^{\lceil n/d\rceil}$. At stage $n$, keep only the places outside $S$ with $q_v\le Y_n$ and form the Taylor polynomial $P_n$ through degree $n$ of that finite product in $z$ at zero. Put

$$
E_k=\{z: |z|\le 1-1/k,\quad |2a(1-|z|^2)-|1-z|^2|\ge1/k\}.
$$

**Theorem A** in Section 2 characterizes continuation to $\Omega$ with every zero there on $\Lambda$. For every integer $k\ge2$ there must be a threshold beyond which $P_n$ has no zero in $E_k$. The threshold may depend on the data, $d$ and $k$. Checking only $n=j^2$ suffices.

- Sections 5 to 7 use the classical Jentzsch–Szegő method. Failure of continuation forces a positive proportion of the roots into a fixed $E_k$ along a subsequence. With continuation, every compact subset of the open disk has bounded root counts. In particular $o(n)$ roots in each $E_k$ is equivalent to continuation alone.
- Section 8 gives another proof of the obstruction for the critical circle using two reciprocal moments.
- Arbitrary errors tending uniformly to zero in the **final polynomial coefficients** preserve the disk tests. With effective local data one may use dyadic coefficients within $1/n$ of the target coefficients. The local input precision needed to achieve this can be much higher. Section 9 gives the exact distance in coefficient norm to a polynomial with a forbidden root.

## Relation to H2

Section 10 gives the specialization to [Open Math Agents, rank one, H2, lines 38 to 58](https://github.com/lefttosolve2/open-math-agents/blob/9aa97e742ec3df52bce6723c93deeb129c167399/reductions/wp-grand-riemann-hypothesis.R1.H1.R2.lean#L38-L58). It preserves the given exceptional set, the local representative sums and the exclusion of a single common real twist. Section 13 explains how the same data yield Gaussian sections. Each eventual exclusion criterion, quantified over all the admissible data, is equivalent to H2. **Proving H2 remains open.** No higher-rank hypothesis is used. The earlier [report on boundary limits](https://isitsolved.com/journal/2612.02142/boundary-limits-and-weighted-rigidity-for-rank-one-hecke) concerns a different conditional reduction.

## Rebuild the PDF

Use Python 3.10 or later, pypdf, ReportLab and pdfLaTeX with the packages listed in [Sections.tex](Sections.tex). From the repository root run

```sh
python build.py
```

[build.py](build.py) compiles the source three times with shell escape disabled, checks the log and page count, adds running heads and folios and verifies the bookmarks. TikZ draws all four figures from data in the source. No network access, supplementary test script or stored intermediate file is required. Two builds with Python 3.13.17, pypdf 7.1.0, ReportLab 5.1.3 and MiKTeX 25.12 gave byte-identical PDFs. Other toolchains may produce different bytes.

## Reproduce the finite examples

These two checks use only the Python standard library. Run with assertions enabled.

```sh
python check.py
python build.py --verify-figures
```

Both examples use $K=\mathbb Q$ and $d=1$, so $a=8$. The zeta data have $S=\varnothing$ and $b_p=1$. They fail the regularity hypothesis of H2 at $t=0$. The character data have $S=\{2\}$ and the nonprincipal character $\chi_4$ modulo four at odd primes. Section 12 constructs the corresponding idèle class character.

**Degree 9.** The supplementary [check.py](check.py) compares two coefficient recurrences and verifies reciprocal Newton means in rational pole models. For the actual Euler sections the cutoff is 512, with 97 primes for zeta and 96 for $\chi_4$. The zeta section has one simple real root in $(97/100,49/50)$, equal to $0.978612342038368272584867$ to 24 decimal places. The character section has no zero in $|z|\le49/50$. With complex errors at most $2^{-11}$ per coefficient, the zeta section still has a zero in $E_{50}$ and the character section has none there.

**Degree 16.** The figure check reads the plotted decimal centres from the TeX source. It uses outward-rounded integer intervals to enclose the coefficients of both finite products up to the cutoff 65536. Exact rational bounds certify a strict Rouché inequality on each of 32 disjoint disks within its respective panel, each of radius $10^{-7}$. There is one root per disk. The disks avoid both radial counting boundaries. The diagnostic ratios are rounded only for display.

| Data | Retained primes | Roots in the unit disk | Roots in $E_5$ |
| --- | ---: | ---: | ---: |
| Zeta | 6542 | 16 | 2 |
| Character modulo four | 6541 | 4 | 0 |

For $a=8$ the set $E_5$ is exactly $|z|\le4/5$. Section 11 proves analytically that every zeta section root eventually lies there, with uniform $O(1/n)$ displacement from the nontrivial $(n+1)$st roots of unity scaled by $-7/9$. The finite plots alone imply no asymptotic conclusion.

## Formal scope and contributions

The [Lean 4.33.1 supplement](Lean/README.md) extends the checks described in Section 22 of the [original preprint](https://github.com/JonRad2001/euler-sections/releases/tag/preprint-20261231-f2d8659be5). The manuscript and the examples in that release are unchanged.

* **Theorem A.** [NumberFieldTest.lean](Lean/NumberFieldTest.lean) proves that eventual exclusion of roots from every fixed test set is equivalent to holomorphic continuation with all zeros on the critical line.
* **Continuation alone.** [Continuation.lean](Lean/Continuation.lean) proves the corresponding equivalence with sublinear counts of roots, including multiplicity. Both results allow coefficient errors tending uniformly to zero within the rows.
* **Theorem C.** The [separate comparison](Comparison/README.md) imports the original H2 statement from Open Math Agents. Lean checks that, for every fixed positive integer $d$, H2 is equivalent to the test for the full family of admissible data. This comparison uses external definitions and has its [own local verification record](Comparison/Verification.txt).

The [library audit](Lean/Verification.txt) covers 21 modules with 219 explicitly named declarations, including 178 theorems. [Sixteen selected theorems](Lean/Receipt.lean) use a single public import. The Gaussian criteria have paper proofs. The question of whether every admissible tuple passes every test eventually remains open.

Jonathan Radeck led the project. Gemini 4 Neon suggested the reflection argument. GPT-6.3 Astra in Codex developed the criteria and proofs, including the local inversion of dyadic samples, wrote the paper and prepared the figure checks. No human peer review is claimed. [CITATION.cff](CITATION.cff) records the citation information.
