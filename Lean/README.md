# Finite Euler sections in Lean

This supplement to Jonathan Radeck's [*Zeros of polynomial approximations to
Euler products and Dirichlet series*](https://github.com/JonRad2001/euler-sections/tree/f2d8659be5e82bb76bac961623e02b8f66bf00ee)
extends the formal scope recorded in Section 22 of preprint v1
(31 December 2026, 20:40 UTC). That account ended at the two-moment
argument and `EulerSections.eventually_fixed_test`. The library now proves
Theorem A and the continuation criterion for disk sections in Section 2,
including their coefficient-error versions.

## Statements

Fix a number field, omit a finite set of finite places, and write
`Qᵥ` for the absolute norm of the prime ideal at each remaining place.
Let `|bᵥ| ≤ 1`. On `Re s > 1` the Euler product is
`∏ᵥ (1 − bᵥ Qᵥ^(−s))⁻¹`. Lean uses `HasProd` to specify its values
without choosing an ordering. For every fixed positive integer `d`, put

    a = 4d + 4                 s(z) = a(1+z)/(1−z)
    Yₙ = 2^⌈n/d⌉               g(z) = 2a(1−|z|²) − |1−z|²
    Eₖ = {z : |z| ≤ 1−1/k and |g(z)| ≥ 1/k}.

The polynomial `Pₙ` is the Taylor section through degree `n` at zero
of the product at `s(z)` restricted to `Qᵥ ≤ Yₙ`. It is defined by
`eulerSection`. All declaration names below are in `EulerSections`.

| Assertion on the half-plane `Re s > 0` | Equivalent condition for each fixed integer `k ≥ 2` | Exact and perturbed theorems |
|---|---|---|
| A holomorphic continuation exists and all its zeros there have real part `1/2` | Eventually no zero lies in `Eₖ` | `theorem_A`, `theorem_A_of_approx` |
| A holomorphic continuation exists | The number of zeros in `Eₖ`, with multiplicity, divided by `n` tends to zero | `continuation_iff_sparse_sections`, `continuation_iff_sparse_sections_of_approx` |

The approximating polynomials `qₙ` may have degree at most `n`. The
hypothesis is a sequence `εₙ → 0` bounding every coefficient of
`qₙ − Pₙ` in modulus through degree `n`. The index from which a test
passes may depend on `k`. The count in `testCount` uses the root
multiset, and its denominator in the continuation criterion is the
row index, even when the degree drops.

## Proof and scope

* `ideal_weights` and `euler_exists` give summability and a holomorphic,
  nonvanishing initial product. `finiteEuler_tail` and
  `taylorSection_approx` control the truncation and the Taylor error.
* `growth_or_frequent_zeros` applies the polynomial obstruction along
  rows approaching the diagonal growth rate. Both eventual absence and
  sublinear counts rule out the positive-proportion alternative.
* `bounded_tests_of_growth` gives the converse bound for continuation
  alone. For zero location, `tests_iff_zeros` transfers zeros between
  the sections and the analytic disk limit. A Möbius map transports
  the disk statements to the half-plane.

These are equivalences. The library does not establish that the tests
pass for all admissible Hecke data, prove H2 or GRH, or formalize the
Gaussian sections or every result of the paper. No finite list of
successful tests decides the eventual conditions. The separate comparison
with an external problem statement is outside this package.

## Build and verification

Run the following commands at this Lake root with Lean 4.33.1, Git and
Python 3.11 or later. The manifest pins Mathlib and its dependencies.

```sh
lake exe cache get
lake build
lake env lean -j1 Receipt.lean
python verify.py --replay
```

A client needs just `import Continuation`. The 16 selected theorems and
their module names are in [Receipt.lean](Receipt.lean).
`import NumberFieldTest` also remains available for Theorem A.

The Python check compiles all 21 library modules serially in a fresh
temporary directory. It checks the package revisions, module order,
import closure, source headers, explicit declarations and axiom reports.
The full audit imports the private helper in `AbsoluteEuler` as well.
Generated auxiliaries are excluded from the count. The receipt is a
subset, checked again with the single public import. Only subsets of
`{propext, Classical.choice, Quot.sound}` are accepted. The output lists
the number of declarations using each exact set of axioms.

For an offline check, supply `--packages DIR` with the pinned dependency
checkouts and compiled objects. `--lean PATH` selects the compiler.
`--build-dir DIR` keeps new objects in an empty directory.
`--built DIR` audits existing objects and skips source compilation.
The optional `--replay` runs Lean's own `leanchecker` on all project
modules using the imported dependency objects. See
[Verification.txt](Verification.txt) for the recorded local checks.

## Credits and source reuse

Jonathan Radeck led the project. OpenAI GPT-6.3 Astra in Codex developed
the arguments, prepared the Lean proofs and assembled the verification
tools and documentation.

The earlier [Radeck library on boundary poles](https://github.com/JonRad2001/hecke-rank-one)
is licensed under Apache 2.0. In `IdealWeights.lean`, the definitions
`Place`, `Away` and `residueSize` adapt material from
`MixedApproximation.lean` and `RankOneReduction.lean`. The proofs of
`ideal_size` and `ideal_weights` are independent. In
`AbsoluteEuler.lean`, the arguments generalize `euler_value` from
`PrimeWeights.lean` and `inverse_diff` and `euler_diff` from
`EulerComparison.lean` to an arbitrary index set with summable weights.
