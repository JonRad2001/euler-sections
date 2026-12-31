# Theorem C · A polynomial test for the original rank-one H2

Jonathan Radeck, 2026. AI-assisted formalization in Lean 4.33.1.

[H2Sections.lean](H2Sections.lean) proves the equivalence in Section 10 of
*Zeros of polynomial approximations to Euler products and Dirichlet series*.

```lean
theorem EulerSections.oma_h2_iff (d : ℕ) (hd : 0 < d) :
    OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.H2 ↔ EulerSections.OMAH2Sections d
```

Both sides of the equivalence remain open. The proof uses Theorem A for
each admissible tuple. It has no dependency on a subsequent reduction of H2.

## The two statements

Fix a positive integer $d$ before choosing any number field. The left side
is [the original H2](https://github.com/lefttosolve2/open-math-agents/blob/9aa97e742ec3df52bce6723c93deeb129c167399/reductions/wp-grand-riemann-hypothesis.R1.H1.R2.lean#L38-L58).
It asks for a holomorphic function on $\operatorname{Re}s>0$, with all
zeros there on $\operatorname{Re}s=1/2$, representing the unordered product
in the sense of `HasProd` on $\operatorname{Re}s>1$.

The right side keeps the source's universe `K : Type` and the entire list
of premises, including smoothness, the Hecke conditions, unit norm and the
exclusion of a common norm twist. The coefficient $b_v$ is defined at every
finite place. Only places outside $S$ occur in either product. The bound
required by Theorem A follows from $|b_v|=1$ there.

For $a=4d+4$, let $P_n$ be the degree-at-most-$n$ Taylor section at zero of

$$
\prod_{v\notin S,\ q_v\leq 2^{\lceil n/d\rceil}}
\left(1-b_v q_v^{-a(1+z)/(1-z)}\right)^{-1},
\qquad q_v=\operatorname{absNorm}(v).
$$

For every admissible tuple and each integer $k\geq2$, all sufficiently
large $n$ must satisfy $P_n(z)\ne0$ whenever

$$
|z|\leq 1-1/k,\qquad
\big|2a(1-|z|^2)-|1-z|^2\big|\geq1/k.
$$

The threshold in $n$ may depend on the tuple and $k$. It is uniform in
$z$. A finite sample of indices cannot establish this condition.

## Independent checks

[Receipt.lean](Receipt.lean) imports the compiled comparison. Lean checks
two equalities by definitional equality (`rfl`).

* `originalStatement` compares the imported H2 to its full source expression.
* `polynomialStatement` compares the new proposition to the original premises
  followed by a test with the curve, coordinate map, residue norms and
  finite product written out.

The separate `cutoff` lemma checks the index set against the bound
$2^{\lfloor(n+d-1)/d\rfloor}$. This is $2^{\lceil n/d\rceil}$ for $d>0$.
The lemma `positiveThreshold` verifies that the eventual quantifier allows
a positive threshold even though Lean indexes the sections from zero.
The receipt prints the final theorem type and eight axiom reports. The
allowlist consists of `propext`, `Classical.choice` and `Quot.sound`.
[Verification.txt](Verification.txt) records the inputs and results of the
reference run. Compare its source hashes with a new run to identify any
changes to the inputs.

## Offline reproduction

Use Python 3.10 or later with the standard library. The reference platform
is Windows x86-64. Prepare the following local inputs using Lean 4.33.1
and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

1. Supply the [Open Math Agents sources](https://github.com/lefttosolve2/open-math-agents/tree/9aa97e742ec3df52bce6723c93deeb129c167399)
   at revision `9aa97e742ec3df52bce6723c93deeb129c167399`.
   The script reads only the three Lean sources listed below. Preserve
   their exact bytes and LF endings.
2. Supply the matching prepared Formal Conjectures (FC) project with
   `lean-toolchain`, `lake-manifest.json` and the corresponding three source
   modules. Each module needs its `.olean` under `.lake/build/lib/lean` or
   the directory selected by `--fc-lib`.
3. Build the companion EulerSections library in the sibling directory
   `Lean/` according to its own instructions. Keep the comparison in
   `Comparison/` outside the library.
   The module `NumberFieldTest` must export `EulerSections.theorem_A`.
   Include all its transitive imports and the full Lean build artifacts,
   including the private parts of modules. Use `--lib` once per additional
   compiled library root.
4. Put the Mathlib and dependency library roots in a one-line UTF-8 search
   path file, separated by the native path separator (`;` on Windows,
   `:` on POSIX). Relative paths are resolved from the directory in which
   the script is invoked. The FC import root is excluded automatically.

| OMA source | Matching source in the prepared FC project |
| --- | --- |
| [statements/wp-grand-riemann-hypothesis.lean](https://github.com/lefttosolve2/open-math-agents/blob/9aa97e742ec3df52bce6723c93deeb129c167399/statements/wp-grand-riemann-hypothesis.lean) | `OMAStatements/S_wp_grand_riemann_hypothesis.lean` |
| [reductions/wp-grand-riemann-hypothesis.R1.lean](https://github.com/lefttosolve2/open-math-agents/blob/9aa97e742ec3df52bce6723c93deeb129c167399/reductions/wp-grand-riemann-hypothesis.R1.lean) | `OMAReductions/R_wp_grand_riemann_hypothesis_R1.lean` |
| [reductions/wp-grand-riemann-hypothesis.R1.H1.R2.lean](https://github.com/lefttosolve2/open-math-agents/blob/9aa97e742ec3df52bce6723c93deeb129c167399/reductions/wp-grand-riemann-hypothesis.R1.H1.R2.lean) | `OMAReductions/R_wp_grand_riemann_hypothesis_R1_H1_R2.lean` |

Run from the release root containing both `Lean/` and `Comparison/`.
The example uses a standard Lake build and prepared inputs alongside
the release directory. If the library was built elsewhere, pass its
compiled module root to `--lib`. Use a fresh output directory. On POSIX,
replace `lean.exe` with `lean`.

With the standard Lake package layout, the following Python snippet
creates a fresh search path file from the already built packages.
If Mathlib was built in another project, use its package directory
instead. The original OMA statement requires the full Mathlib build.

```python
import os
from pathlib import Path

packages = Path("Lean/.lake/packages")
roots = [p / ".lake/build/lib/lean" for p in sorted(packages.iterdir())]
roots = [p for p in roots if p.is_dir()]
assert any((p / "Mathlib.olean").is_file() for p in roots)
roots.append(Path("../toolchain/lib/lean"))
with Path("../lean-path.txt").open("x", encoding="utf-8") as f:
    f.write(os.pathsep.join(map(str, roots)))
```

Run the check from the same directory.

```text
python -B -X utf8 Comparison/verify.py --lean ../toolchain/bin/lean.exe --oma ../oma --fc ../fc --euler-source Lean/NumberFieldTest.lean --lib Lean/.lake/build/lib/lean --lean-path-file ../lean-path.txt --out ../comparison-run
```

The script checks SHA-256 values for the three source pairs, checks the
premise text, stages the three OMA objects and compiles the comparison in
the output directory. It then invokes Lean separately on the receipt.
The expected result is exit code zero and a `PASS` line after the eight
reports in `../comparison-run/Verification.txt`. Run times and object hashes can
vary by platform. The script runs one Lean process at a time with `-j1`.
On Windows it requires 10 GiB of free system commit and at most one other
Lean process before each invocation.

The OMA originals use ordinary imports. The external comparison therefore
also uses ordinary imports, as required by Lean 4.33.1 for those inputs.
The source file imports only the original reduction and `NumberFieldTest`.
The original OMA statement transitively imports Mathlib in full.

The procedure trusts the installed toolchain and prepared dependency
objects. The recorded source and object hashes identify the inputs to
the run. Dependency builds and kernel replay of those projects are
separate. No repository or network operation is part of this script.

## Source and credit

The H2 declaration is by @kimihiro64. The underlying [local predicates](https://github.com/lefttosolve2/open-math-agents/blob/9aa97e742ec3df52bce6723c93deeb129c167399/statements/wp-grand-riemann-hypothesis.lean#L119-L146)
and [smoothness predicate](https://github.com/lefttosolve2/open-math-agents/blob/9aa97e742ec3df52bce6723c93deeb129c167399/statements/wp-grand-riemann-hypothesis.lean#L209-L216)
are by @deepqntm. The code uses the imported definitions directly.
See [NOTICE](NOTICE) and [LICENSE](LICENSE) for attribution and Apache 2.0 terms.
