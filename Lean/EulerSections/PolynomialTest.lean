module

public import EulerSections.Zeros
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A positive proportion of zeros from polynomial coefficients

All hypotheses of the main result `eventually_unscaled_zeros` concern
the original polynomials. In particular neither an enumeration of their
roots nor a bound on their inverse roots needs to be supplied.
-/

@[expose] public section
noncomputable section

open Filter Topology Polynomial
open scoped Classical

namespace EulerSections
open Radial

variable {κ : Type*} {l : Filter κ} {q : κ → ℂ[X]} {a ρ u K B c : ℝ}

/-- Logarithmic version, in terms of normalized coefficient norms. -/
theorem eventually_polynomial_test_log (ha : 1 / 2 < a) (hu : 1 < u) (hρ : u < ρ)
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hd : Tendsto (fun n => (q n).natDegree) l atTop)
    (h0 : ∀ᶠ n in l, (q n).coeff 0 ≠ 0)
    (hc : ∀ᶠ n in l, ∀ j : ℕ, scaledNorm ρ (q n) j ≤ K * B ^ j)
    (hm : Tendsto (fun n => Real.log
      (∑ j ∈ Finset.range ((q n).natDegree + 1), scaledNorm ρ (q n) j) / (q n).natDegree) l (𝓝 0))
    (ht : Tendsto (fun n => Real.log (scaledNorm ρ (q n) (q n).natDegree) / (q n).natDegree)
      l (𝓝 0)) :
    ∀ᶠ n in l, ZerosDetected a ρ u (radiusBound ρ K B) (q n) := by
  have hr := zero_lt_one.trans (hu.trans hρ)
  refine Eventually.mono ?_ fun _ hn => zeros_of_detected hn
  apply eventually_product_test ha hu hρ hK hB
  · simpa only [card_indices] using hd
  · exact h0.mono fun _ hn => inverseRoots_ne_zero hn
  · filter_upwards [h0, hc] with n hn h j
    rw [norm_coeff_inverseRoots hr hn]
    exact h j
  · refine hm.congr' (h0.mono fun n hn => ?_)
    simp only [coeffMass_P, card_indices, norm_coeff_inverseRoots hr hn]
  · refine ht.congr' (h0.mono fun n hn => ?_)
    simp only [card_indices, norm_coeff_inverseRoots hr hn]

/-- Root-limit version for normalized coefficient norms. -/
theorem eventually_polynomial_test (ha : 1 / 2 < a) (hu : 1 < u) (hρ : u < ρ)
    (hd : Tendsto (fun n => (q n).natDegree) l atTop)
    (h0 : ∀ᶠ n in l, (q n).coeff 0 ≠ 0)
    (hc : Subexponential l (fun n => scaledNorm ρ (q n)))
    (ht : Tendsto (fun n => scaledNorm ρ (q n) (q n).natDegree ^
      (1 / ((q n).natDegree : ℝ))) l (𝓝 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in l, ZerosDetected a ρ u (radiusBound ρ K 2) (q n) := by
  have hr := zero_lt_one.trans (hu.trans hρ)
  have he : Subexponential l (fun n j => ‖(P ρ (inverseRoots (q n))).coeff j‖) := by
    intro ε hε
    obtain ⟨L, hL, hb⟩ := hc ε hε
    refine ⟨L, hL, ?_⟩
    filter_upwards [h0, hb] with n hn h j
    rw [norm_coeff_inverseRoots hr hn]
    exact h j
  have hd' : Tendsto (fun n => Fintype.card (q n).roots) l atTop := by
    simpa only [card_indices] using hd
  have ht' : Tendsto (fun n => ‖(P ρ (inverseRoots (q n))).coeff (Fintype.card (q n).roots)‖ ^
      (1 / (Fintype.card (q n).roots : ℝ))) l (𝓝 1) := by
    refine ht.congr' (h0.mono fun n hn => ?_)
    simp only [card_indices, norm_coeff_inverseRoots hr hn]
  obtain ⟨L, hL, h⟩ := eventually_product_test_of_growth ha hu hρ hd'
    (h0.mono fun _ hn => inverseRoots_ne_zero hn) he ht'
  exact ⟨L, hL, h.mono fun _ hn => zeros_of_detected hn⟩

/-- Uniform geometric bounds in the original variable give subexponential
bounds after rescaling. Only a lower bound on the constant terms is needed. -/
theorem subexponential_scaledNorm (hρ : 0 < ρ) (hc : 0 < c)
    (h0 : ∀ᶠ n in l, c ≤ ‖(q n).coeff 0‖)
    (hb : ∀ R : ℝ, ρ < R → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n in l, ∀ j : ℕ, ‖(q n).coeff j‖ ≤ K * R ^ j) :
    Subexponential l (fun n => scaledNorm ρ (q n)) := by
  intro ε hε
  obtain ⟨L, hL, h⟩ := hb (ρ * (1 + ε)) (lt_mul_of_one_lt_right hρ (lt_add_of_pos_right _ hε))
  refine ⟨L / c, div_pos hL hc, ?_⟩
  filter_upwards [h0, h] with n hn he j
  have hp := hc.trans_le hn
  rw [scaledNorm, div_le_iff₀ (by positivity)]
  calc
    _ ≤ L * (ρ * (1 + ε)) ^ j := he j
    _ = L / c * (1 + ε) ^ j * (c * ρ ^ j) := by
      rw [mul_pow, mul_mul_mul_comm (L / c), div_mul_cancel₀ _ hc.ne', mul_comm ((1 + ε) ^ j)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (by positivity))
      (by positivity)

/-- Taking a degree-th root removes the fixed nonzero constant-term limit. -/
theorem tendsto_scaled_root (hρ : 0 < ρ) (hc : 0 < c)
    (hd : Tendsto (fun n => (q n).natDegree) l atTop)
    (h0 : Tendsto (fun n => ‖(q n).coeff 0‖) l (𝓝 c))
    (ht : Tendsto (fun n => ‖(q n).leadingCoeff‖ ^ (1 / ((q n).natDegree : ℝ))) l (𝓝 ρ)) :
    Tendsto (fun n => scaledNorm ρ (q n) (q n).natDegree ^
      (1 / ((q n).natDegree : ℝ))) l (𝓝 1) := by
  have he : Tendsto (fun n => 1 / ((q n).natDegree : ℝ)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_iff.mpr hd)
  have hz := h0.rpow he (Or.inl hc.ne')
  rw [Real.rpow_zero] at hz
  have h := ht.div (hz.mul_const ρ) (by positivity)
  rw [one_mul, div_self hρ.ne'] at h
  refine h.congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
  have hn' : (0 : ℝ) < (q n).natDegree := Nat.cast_pos.mpr hn
  rw [Pi.div_apply, scaledNorm, coeff_natDegree, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hρ.le,
    mul_one_div_cancel hn'.ne', Real.rpow_one]

/-- Main criterion in unscaled variables. Degrees diverge, constant-term
norms converge to a positive number, and the leading coefficient has
degree-th root limit `ρ > 1`. Every geometric majorant with base strictly
larger than `ρ` is allowed its own constant and starting point.
The conclusion counts zeros with multiplicity and also supplies a zero. -/
theorem eventually_unscaled_zeros (ha : 1 / 2 < a) (hu : 1 < u) (hρ : u < ρ)
    (hc : 0 < c) (hd : Tendsto (fun n => (q n).natDegree) l atTop)
    (h0 : Tendsto (fun n => ‖(q n).coeff 0‖) l (𝓝 c))
    (hb : ∀ R : ℝ, ρ < R → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n in l, ∀ j : ℕ, ‖(q n).coeff j‖ ≤ K * R ^ j)
    (ht : Tendsto (fun n => ‖(q n).leadingCoeff‖ ^ (1 / ((q n).natDegree : ℝ))) l (𝓝 ρ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in l, ZerosDetected a ρ u (radiusBound ρ K 2) (q n) := by
  have hr := zero_lt_one.trans (hu.trans hρ)
  have hn := (h0.eventually_const_lt hc).mono fun _ h => norm_pos_iff.mp h
  exact eventually_polynomial_test ha hu hρ hd hn
    (subexponential_scaledNorm hr (half_pos hc) (h0.eventually_const_le (half_lt_self hc)) hb)
    (tendsto_scaled_root hr hc hd h0 ht)

end EulerSections
