module

public import EulerSections.LowMoments
import Mathlib.Tactic.Positivity

/-!
# A finite coefficient test and its limit

The single product `Radial.P` is used both in the Newton identities and
in the Mahler measure estimate. The finite threshold involves only its
coefficients, the size of the family, and the parameters. The asymptotic
form allows a varying index type and does not assume that every family
is nonempty.
-/

@[expose] public section
noncomputable section

open Filter Topology Polynomial

namespace EulerSections
open Radial

variable {a ρ u M K B : ℝ}

/-- Uniform bound on the reciprocal roots, enlarged to include the target radius. -/
def radiusBound (ρ K B : ℝ) : ℝ := max ρ ((K + 1) * B * ρ)

/-- Lower bound for the proportion of zeros separated from the test curve. -/
def density (a ρ M : ℝ) : ℝ := 3 * ρ ^ 2 / (4 * Moments.K a M ^ 2)

/-- A positive fraction of the family gives certified zeros. The last
clause records one such index explicitly. All tests on the inverse points
use the original variable, before the rescaling by `ρ`. -/
def Detected {ι : Type*} [Fintype ι] (a ρ u M : ℝ) (α : ι → ℂ) : Prop :=
  0 < density a ρ M ∧ density a ρ M ≤ Moments.badFraction a ρ u α ∧
  (∀ i ∈ Moments.badSet a ρ u α,
    (P ρ α).eval ((ρ : ℂ) * (α i)⁻¹) = 0 ∧
    ‖(α i)⁻¹‖ ≤ 1 / u ∧ ρ / (2 * M ^ 2) ≤ |Moments.g a (α i)⁻¹|) ∧
  ∃ i, (P ρ α).eval ((ρ : ℂ) * (α i)⁻¹) = 0 ∧
    ‖(α i)⁻¹‖ ≤ 1 / u ∧ ρ / (2 * M ^ 2) ≤ |Moments.g a (α i)⁻¹|

/-- Upper bound for the radial mean using the two logarithms. -/
def radialCost (M : ℝ) (d : ℕ) (p : ℂ[X]) : ℝ :=
  2 * M ^ 2 * (2 * (Real.log (coeffMass p) / d) - Real.log ‖p.coeff d‖ / d)

/-- The finite threshold uses only coefficients of the scaled polynomial. -/
def coefficientError (a ρ u M : ℝ) (d : ℕ) (p : ℂ[X]) : ℝ :=
  4 * |Moments.T a ρ| * |(-(ρ : ℂ) * p.coeff 1).re / (d : ℝ)| +
    2 * |((ρ : ℂ) ^ 2 * (p.coeff 1 ^ 2 - 2 * p.coeff 2)).re / (d : ℝ)| +
    (Moments.radialCoeff a M ρ + Moments.K a M ^ 2 / (ρ ^ 2 - u ^ 2)) *
      radialCost M d p

section Finite

variable {ι : Type*} [Fintype ι] {α : ι → ℂ}

theorem norm_le_radiusBound (hρ : 0 < ρ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hc : ∀ j : ℕ, ‖(P ρ α).coeff j‖ ≤ K * B ^ j) (i : ι) :
    ‖α i‖ ≤ radiusBound ρ K B := by
  have h := Newton.norm_le_of_coeff_bound hρ.ne' hK hB hc i
  rw [abs_of_pos hρ] at h
  exact h.trans (le_max_right _ _)

/-- The coefficient error dominates the full error in the two-moment test. -/
theorem error_le_coefficients (ha : 1 / 2 < a) (hu : 1 < u) (hρ : u < ρ)
    (hM : ρ ≤ M) (h0 : ∀ i, α i ≠ 0) (hα : ∀ i, ‖α i‖ ≤ M) :
    Moments.E a M ρ α + Moments.K a M ^ 2 / (ρ ^ 2 - u ^ 2) * Moments.D ρ α ≤
      coefficientError a ρ u M (Fintype.card ι) (P ρ α) := by
  have hρ₀ := zero_lt_one.trans (hu.trans hρ)
  have hM₀ := hρ₀.trans_le hM
  have hgap := sub_pos.mpr (pow_lt_pow_left₀ hρ (zero_lt_one.trans hu).le (by decide : 2 ≠ 0))
  have hr : Moments.D ρ α ≤ radialCost M (Fintype.card ι) (P ρ α) := by
    rw [radialCost, norm_coeff_card_P hρ₀]
    exact radial_mean_bound (hu.trans hρ) hM h0 hα
  have hb := Moments.B_pos ha
  have hc : 0 ≤ Moments.radialCoeff a M ρ + Moments.K a M ^ 2 / (ρ ^ 2 - u ^ 2) := by
    unfold Moments.radialCoeff
    positivity
  have h₁ : Moments.m1 α = (-(ρ : ℂ) * (P ρ α).coeff 1).re / Fintype.card ι := by
    rw [Moments.m1, Moments.avg, ← Complex.re_sum, Newton.sum_eq hρ₀.ne']
  have h₂ : Moments.m2 α =
      ((ρ : ℂ) ^ 2 * ((P ρ α).coeff 1 ^ 2 - 2 * (P ρ α).coeff 2)).re / Fintype.card ι := by
    rw [Moments.m2, Moments.avg, ← Complex.re_sum, Newton.sum_sq_eq hρ₀.ne']
  rw [Moments.E, h₁, h₂, add_assoc (_ + _), ← add_mul, coefficientError]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hc)

variable [Nonempty ι]

theorem detected_of_small (ha : 1 / 2 < a) (hu : 1 < u) (hρ : u < ρ)
    (hM : ρ ≤ M) (h0 : ∀ i, α i ≠ 0) (hα : ∀ i, ‖α i‖ ≤ M)
    (hs : Moments.E a M ρ α + Moments.K a M ^ 2 / (ρ ^ 2 - u ^ 2) * Moments.D ρ α ≤ ρ ^ 2) :
    Detected a ρ u M α := by
  have hr := zero_lt_one.trans (hu.trans hρ)
  have hm := (hu.trans hρ).le.trans hM
  obtain ⟨hp, hl⟩ := moment_bad_proportion ha hm hu hρ hα hs
  obtain ⟨i, _, _, hi⟩ := moment_bad_root ha hm hu hρ hα hs
  exact ⟨hp, hl, fun j hj => ⟨eval_scaled_inv hr (h0 j), Moments.reciprocal_of_mem hu hα hj⟩,
    i, eval_scaled_inv hr (h0 i), hi⟩

/-- Finite test. A geometric majorant gives an explicit radius bound.
The remaining inequality can be checked directly on the coefficients. -/
theorem finite_product_test (ha : 1 / 2 < a) (hu : 1 < u) (hρ : u < ρ)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (h0 : ∀ i, α i ≠ 0)
    (hc : ∀ j : ℕ, ‖(P ρ α).coeff j‖ ≤ K * B ^ j)
    (hs : coefficientError a ρ u (radiusBound ρ K B) (Fintype.card ι) (P ρ α) ≤ ρ ^ 2) :
    Detected a ρ u (radiusBound ρ K B) α := by
  have hα := norm_le_radiusBound (zero_lt_one.trans (hu.trans hρ)) hK hB hc
  exact detected_of_small ha hu hρ (le_max_left _ _) h0 hα
    ((error_le_coefficients ha hu hρ (le_max_left _ _) h0 hα).trans hs)

end Finite

section Limits

variable {κ : Type*} {l : Filter κ} {I : κ → Type*} [∀ n, Fintype (I n)]
  {α : ∀ n, I n → ℂ}

/-- For growing families the two normalized logarithms and one geometric
majorant suffice. Both moments and radial concentration are consequences. -/
theorem eventually_product_test (ha : 1 / 2 < a) (hu : 1 < u) (hρ : u < ρ)
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hd : Tendsto (fun n => Fintype.card (I n)) l atTop)
    (h0 : ∀ᶠ n in l, ∀ i, α n i ≠ 0)
    (hc : ∀ᶠ n in l, ∀ j : ℕ, ‖(P ρ (α n)).coeff j‖ ≤ K * B ^ j)
    (hm : Tendsto (fun n => Real.log (coeffMass (P ρ (α n))) / Fintype.card (I n)) l (𝓝 0))
    (ht : Tendsto (fun n => Real.log ‖(P ρ (α n)).coeff (Fintype.card (I n))‖ /
      Fintype.card (I n)) l (𝓝 0)) :
    ∀ᶠ n in l, Detected a ρ u (radiusBound ρ K B) (α n) := by
  have hr := zero_lt_one.trans (hu.trans hρ)
  have hα := hc.mono fun _ h => norm_le_radiusBound hr hK hB h
  obtain ⟨h₁, h₂⟩ := Newton.tendsto_moments_of_bounded hr.ne' hd
    (hc.mono fun _ h => h 1) (hc.mono fun _ h => h 2)
  have hD := tendsto_radial_deviation_of_coeff (hu.trans hρ) (le_max_left _ _) h0 hα
    (by simpa only [coeffMass_P] using hm) ht
  have hs := eventually_moment_small a (radiusBound ρ K B) hu hρ h₁ h₂ hD
  filter_upwards [hd.eventually (eventually_gt_atTop 0), h0, hα, hs] with n hn hne hbound hsmall
  have : Nonempty (I n) := Fintype.card_pos_iff.mp hn
  exact detected_of_small ha hu hρ (le_max_left _ _) hne hbound hsmall

end Limits

end EulerSections
