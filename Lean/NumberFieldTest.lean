module

public import EulerCriterion
public import AbsoluteEuler
public import IdealWeights

/-!
# Finite Euler sections over a number field

The product on the original half-plane is specified by `HasProd`.
First we remove the choice of a holomorphic representative by uniqueness
of the product. We then specialize the criterion to the finite places of
a number field outside any finite set, both for the exact sections and
for approximations with a uniform error tending to zero within each row.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology

namespace EulerSections

variable {ι : Type*}

/-- The Euler product on `Re s > 1` extends holomorphically to `Re s > 0`,
where each zero of the extension has real part `1 / 2`. -/
def CriticalProduct (Q : ι → ℕ) (b : ι → ℂ) : Prop :=
  ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | 0 < s.re} ∧
    (∀ s : ℂ, 0 < s.re → H s = 0 → s.re = 1 / 2) ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun i => (1 - b i * (Q i : ℂ) ^ (-s))⁻¹) (H s))

variable {Q : ι → ℕ} {b : ι → ℂ}

/-- A prescribed product value determines the function on the initial half-plane. -/
theorem criticalProduct_iff_continuation {F : ℂ → ℂ}
    (hp : ∀ s : ℂ, 1 < s.re → HasProd (fun i => (1 - b i * (Q i : ℂ) ^ (-s))⁻¹) (F s)) :
    CriticalProduct Q b ↔
      (∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | 0 < s.re} ∧
        (∀ s : ℂ, 0 < s.re → H s = 0 → s.re = 1 / 2) ∧
        (∀ s : ℂ, 1 < s.re → H s = F s)) :=
  ⟨fun ⟨H, hH, hz, hprod⟩ =>
      ⟨H, hH, hz, fun s hs => (hprod s hs).unique (hp s hs)⟩,
    fun ⟨H, hH, hz, heq⟩ =>
      ⟨H, hH, hz, fun s hs => (heq s hs).symm ▸ hp s hs⟩⟩

/-- The finite tests for arbitrary local data with summable weights. -/
theorem criticalProduct_iff_tests {d : ℕ} (hQ : ∀ i, 1 < Q i) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hw : ∀ r : ℝ, 1 < r → Summable (fun i => (Q i : ℝ) ^ (-r))) (hd : 0 < d) :
    CriticalProduct Q b ↔
      (∀ k : ℕ, 2 ≤ k → ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ 1 - 1 / (k : ℝ) →
        1 / (k : ℝ) ≤ |Moments.g (4 * (d : ℝ) + 4) z| →
          (eulerSection Q b hQ (square_summable hw) d n).eval z ≠ 0) :=
  (euler_exists hQ hb hw).elim fun F hF =>
    (criticalProduct_iff_continuation (F := F) hF.2.1).trans
      (finite_euler_criterion hd hQ hb (square_summable hw) hF.2.1 hF.1)

/-- The same tests for perturbed coefficients of the finite sections. -/
theorem criticalProduct_iff_tests_of_approx {d : ℕ} {q : ℕ → ℂ[X]}
    (hQ : ∀ i, 1 < Q i) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hw : ∀ r : ℝ, 1 < r → Summable (fun i => (Q i : ℝ) ^ (-r))) (hd : 0 < d)
    (hdq : ∀ n : ℕ, (q n).natDegree ≤ n)
    (heq : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n j : ℕ, j ≤ n →
        ‖(q n).coeff j - (eulerSection Q b hQ (square_summable hw) d n).coeff j‖ ≤ ε n) :
    CriticalProduct Q b ↔
      (∀ k : ℕ, 2 ≤ k → ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ 1 - 1 / (k : ℝ) →
        1 / (k : ℝ) ≤ |Moments.g (4 * (d : ℝ) + 4) z| → (q n).eval z ≠ 0) :=
  (euler_exists hQ hb hw).elim fun F hF =>
    (criticalProduct_iff_continuation (F := F) hF.2.1).trans
      (finite_euler_criterion_of_approx hd hQ hb (square_summable hw) hF.2.1 hF.1 hdq heq)

variable {K : Type*} [Field K] [NumberField K]

/-- Theorem A. For any fixed positive cutoff parameter, the Euler product
over the finite places outside `S` has the critical-line property exactly
when each fixed test region eventually contains no zero of the sections. -/
theorem theorem_A (S : Finset (Place K)) (b : Away S → ℂ) (hb : ∀ i, ‖b i‖ ≤ 1)
    {d : ℕ} (hd : 0 < d) :
    CriticalProduct (residueSize S) b ↔
      (∀ k : ℕ, 2 ≤ k → ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ 1 - 1 / (k : ℝ) →
        1 / (k : ℝ) ≤ |Moments.g (4 * (d : ℝ) + 4) z| →
          (eulerSection (residueSize S) b (ideal_size S)
            (square_summable (ideal_weights S)) d n).eval z ≠ 0) :=
  criticalProduct_iff_tests (ideal_size S) hb (ideal_weights S) hd

/-- Theorem A with an error bound tending to zero uniformly over the
coefficients of each polynomial of degree at most its row index. -/
theorem theorem_A_of_approx (S : Finset (Place K)) (b : Away S → ℂ) (hb : ∀ i, ‖b i‖ ≤ 1)
    {d : ℕ} (hd : 0 < d) {q : ℕ → ℂ[X]}
    (hdq : ∀ n : ℕ, (q n).natDegree ≤ n)
    (heq : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n j : ℕ, j ≤ n →
        ‖(q n).coeff j - (eulerSection (residueSize S) b (ideal_size S)
          (square_summable (ideal_weights S)) d n).coeff j‖ ≤ ε n) :
    CriticalProduct (residueSize S) b ↔
      (∀ k : ℕ, 2 ≤ k → ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ 1 - 1 / (k : ℝ) →
        1 / (k : ℝ) ≤ |Moments.g (4 * (d : ℝ) + 4) z| → (q n).eval z ≠ 0) :=
  criticalProduct_iff_tests_of_approx (ideal_size S) hb (ideal_weights S) hd hdq heq

end EulerSections
