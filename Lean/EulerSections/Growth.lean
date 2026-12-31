module

public import EulerSections.ProductTest
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From coefficient growth to the two logarithmic limits

A majorant with base arbitrarily close to one controls the coefficient
mass. At one fixed base it also bounds all reciprocal roots and the two
Newton sums. The last coefficient is treated by taking a logarithm of
its degree-th root.
-/

@[expose] public section
noncomputable section

open Filter Topology Polynomial

namespace EulerSections
open Radial

variable {κ : Type*} {l : Filter κ}

/-- The constants and the eventual set may both depend on `ε`.
The bound within each row is uniform in the coefficient index. -/
def Subexponential (l : Filter κ) (c : κ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n in l, ∀ j : ℕ, c n j ≤ K * (1 + ε) ^ j

section Mass

variable {ι : Type*} [Fintype ι] {α : ι → ℂ} {ρ K ε : ℝ}

theorem one_le_coeffMass (hρ : 0 < ρ) (α : ι → ℂ) : 1 ≤ coeffMass (P ρ α) :=
  (Finset.one_le_prod fun _ _ => le_max_left _ _).trans (max_prod_le_coeffMass hρ α)

theorem coeffMass_le (hK : 0 < K) (hε : 0 < ε)
    (hc : ∀ j : ℕ, ‖(P ρ α).coeff j‖ ≤ K * (1 + ε) ^ j) :
    coeffMass (P ρ α) ≤ ((Fintype.card ι : ℝ) + 1) * K * (1 + ε) ^ Fintype.card ι := by
  rw [coeffMass_P]
  calc
    _ ≤ ∑ _j ∈ Finset.range (Fintype.card ι + 1), K * (1 + ε) ^ Fintype.card ι := by
      refine Finset.sum_le_sum fun j hj => (hc j).trans ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_add_of_nonneg_right hε.le) (Finset.mem_range_succ_iff.mp hj)) hK.le
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_assoc]

theorem log_coeffMass_le (hρ : 0 < ρ) (hd : 0 < Fintype.card ι)
    (hK : 0 < K) (hε : 0 < ε)
    (hc : ∀ j : ℕ, ‖(P ρ α).coeff j‖ ≤ K * (1 + ε) ^ j) :
    Real.log (coeffMass (P ρ α)) / Fintype.card ι ≤
      Real.log ((Fintype.card ι : ℝ) + 1) / Fintype.card ι +
        Real.log K / Fintype.card ι + ε := by
  have hd' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hd
  have h := Real.log_le_log (zero_lt_one.trans_le (one_le_coeffMass hρ α))
    (coeffMass_le hK hε hc)
  have he : 0 < 1 + ε := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hK.ne',
    Real.log_pow] at h
  refine (div_le_div_of_nonneg_right h hd'.le).trans ?_
  rw [add_div, add_div, mul_div_cancel_left₀ _ hd'.ne']
  exact add_le_add le_rfl ((Real.log_le_sub_one_of_pos he).trans_eq (by ring))

end Mass

section Limits

variable {I : κ → Type*} [∀ n, Fintype (I n)] {α : ∀ n, I n → ℂ} {ρ a u : ℝ}

/-- The degree factor in the mass estimate is harmless after taking logs. -/
theorem tendsto_log_succ_div {d : κ → ℕ} (hd : Tendsto d l atTop) :
    Tendsto (fun n => Real.log ((d n : ℝ) + 1) / d n) l (𝓝 0) := by
  have ht : Tendsto (fun n => (d n : ℝ) + 1) l atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_iff.mpr hd)
  simpa [Function.comp_def] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp ht

theorem tendsto_log_mass (hρ : 0 < ρ)
    (hd : Tendsto (fun n => Fintype.card (I n)) l atTop)
    (hc : Subexponential l (fun n j => ‖(P ρ (α n)).coeff j‖)) :
    Tendsto (fun n => Real.log (coeffMass (P ρ (α n))) / Fintype.card (I n)) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n => ?_, fun b hb => ?_⟩
  · exact hb.trans_le (div_nonneg (Real.log_nonneg (one_le_coeffMass hρ (α n))) (Nat.cast_nonneg _))
  obtain ⟨K, hK, hcoeff⟩ := hc (b / 2) (half_pos hb)
  have ht : Tendsto (fun n => Real.log K / Fintype.card (I n)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_iff.mpr hd)
  have hs := ((tendsto_log_succ_div hd).add ht).eventually_lt_const
    (show (0 : ℝ) + 0 < b / 2 by simpa using half_pos hb)
  filter_upwards [hd.eventually (eventually_gt_atTop 0), hcoeff, hs] with n hn h hn'
  exact (log_coeffMass_le hρ hn hK (half_pos hb) h).trans_lt (by linarith only [hn'])

/-- A root limit is enough for the other logarithm. -/
theorem tendsto_log_of_root {d : κ → ℕ} {f : κ → ℝ}
    (hf : ∀ᶠ n in l, 0 < f n)
    (ht : Tendsto (fun n => (f n) ^ (1 / (d n : ℝ))) l (𝓝 1)) :
    Tendsto (fun n => Real.log (f n) / d n) l (𝓝 0) := by
  have h := ht.log one_ne_zero
  rw [Real.log_one] at h
  refine h.congr' (hf.mono fun n hn => ?_)
  rw [Real.log_rpow hn]
  ring

/-- Subexponential row bounds and the leading root limit imply
the full conclusion for the scaled products. The majorant at base two
is enough to fix the positive constants uniformly in the family. -/
theorem eventually_product_test_of_growth (ha : 1 / 2 < a) (hu : 1 < u) (hρ : u < ρ)
    (hd : Tendsto (fun n => Fintype.card (I n)) l atTop)
    (h0 : ∀ᶠ n in l, ∀ i, α n i ≠ 0)
    (hc : Subexponential l (fun n j => ‖(P ρ (α n)).coeff j‖))
    (ht : Tendsto (fun n => ‖(P ρ (α n)).coeff (Fintype.card (I n))‖ ^
      (1 / (Fintype.card (I n) : ℝ))) l (𝓝 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in l, Detected a ρ u (radiusBound ρ K 2) (α n) := by
  have hr := zero_lt_one.trans (hu.trans hρ)
  have hp : ∀ᶠ n in l, 0 < ‖(P ρ (α n)).coeff (Fintype.card (I n))‖ := by
    filter_upwards [h0] with n hn
    rw [norm_coeff_card_P hr]
    exact Finset.prod_pos fun i _ => div_pos (norm_pos_iff.mpr (hn i)) hr
  obtain ⟨K, hK, hbound⟩ := hc 1 zero_lt_one
  rw [one_add_one_eq_two] at hbound
  exact ⟨K, hK, eventually_product_test ha hu hρ hK.le (by positivity) hd h0 hbound
    (tendsto_log_mass hr hd hc) (tendsto_log_of_root hp ht)⟩

end Limits

end EulerSections
