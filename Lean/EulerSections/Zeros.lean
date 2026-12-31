module

public import EulerSections.Growth
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Multiset.Fintype
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalization and counting with multiplicity

The index type of a multiset keeps a separate index for each occurrence.
Factoring an arbitrary complex polynomial with nonzero constant term then
gives the same scaled product used in both coefficient estimates.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology
open scoped Classical

namespace EulerSections
open Radial

variable {q : ℂ[X]} {a ρ u K B M : ℝ}

/-- The indices are occurrences in the root multiset, including repeats. -/
def inverseRoots (q : ℂ[X]) (i : q.roots) : ℂ := (i : ℂ)⁻¹

/-- Norm of the coefficient after normalization of the variable and constant term. -/
def scaledNorm (ρ : ℝ) (q : ℂ[X]) (j : ℕ) : ℝ :=
  ‖q.coeff j‖ / (‖q.coeff 0‖ * ρ ^ j)

theorem card_indices (q : ℂ[X]) : Fintype.card q.roots = q.natDegree := by
  rw [Multiset.card_coe, (IsAlgClosed.splits q).natDegree_eq_card_roots]

theorem root_eval (i : q.roots) : q.eval (i : ℂ) = 0 :=
  (mem_roots'.mp (Multiset.coe_mem (x := i))).2

theorem root_ne_zero (h0 : q.coeff 0 ≠ 0) (i : q.roots) : (i : ℂ) ≠ 0 := by
  intro hi
  apply h0
  have h := root_eval i
  rw [hi] at h
  exact (coeff_zero_eq_eval_zero q).trans h

theorem inverseRoots_ne_zero (h0 : q.coeff 0 ≠ 0) (i : q.roots) :
    inverseRoots q i ≠ 0 :=
  inv_ne_zero (root_ne_zero h0 i)

theorem eval_eq_prod (q : ℂ[X]) (z : ℂ) :
    q.eval z = q.leadingCoeff * ∏ i : q.roots, (z - (i : ℂ)) := by
  rw [(IsAlgClosed.splits q).eval_eq_prod_roots]
  exact congrArg (fun m => q.leadingCoeff * Multiset.prod m)
    (Multiset.map_univ q.roots (fun x => z - x)).symm

/-- Factorization in the original variable. The parameter `ρ` scales
the argument of the normalized polynomial, not the roots of `q`. -/
theorem eval_eq_scaled_product (hρ : 0 < ρ) (h0 : q.coeff 0 ≠ 0) (z : ℂ) :
    q.eval z = q.coeff 0 * (P ρ (inverseRoots q)).eval ((ρ : ℂ) * z) := by
  have hr := Complex.ofReal_ne_zero.mpr hρ.ne'
  rw [eval_eq_prod q z, coeff_zero_eq_eval_zero, eval_eq_prod q 0, P, eval_prod,
    mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg (q.leadingCoeff * ·) (Finset.prod_congr rfl fun i _ => ?_)
  rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, ← mul_assoc, div_mul_cancel₀ _ hr,
    inverseRoots, zero_sub, neg_mul, mul_sub, mul_one, ← mul_assoc,
    mul_inv_cancel₀ (root_ne_zero h0 i), one_mul]
  ring

theorem eq_scaled_product (hρ : 0 < ρ) (h0 : q.coeff 0 ≠ 0) :
    q = C (q.coeff 0) * (P ρ (inverseRoots q)).comp (C (ρ : ℂ) * X) := by
  apply Polynomial.funext
  intro z
  rw [eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X]
  exact eval_eq_scaled_product hρ h0 z

/-- Direct polynomial normalization, computed without finding roots. -/
def normalized (ρ : ℝ) (q : ℂ[X]) : ℂ[X] :=
  C (q.coeff 0)⁻¹ * q.comp (C (ρ : ℂ)⁻¹ * X)

theorem normalized_eq_product (hρ : 0 < ρ) (h0 : q.coeff 0 ≠ 0) :
    normalized ρ q = P ρ (inverseRoots q) := by
  apply Polynomial.funext
  intro z
  rw [normalized, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
    eval_eq_scaled_product hρ h0, ← mul_assoc, inv_mul_cancel₀ h0, one_mul,
    ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne'), one_mul]

theorem norm_coeff_inverseRoots (hρ : 0 < ρ) (h0 : q.coeff 0 ≠ 0) (j : ℕ) :
    ‖(P ρ (inverseRoots q)).coeff j‖ = scaledNorm ρ q j := by
  have h := congrArg (fun p : ℂ[X] => ‖p.coeff j‖) (eq_scaled_product hρ h0)
  simp only [coeff_C_mul, comp_C_mul_X_coeff, norm_mul, norm_pow,
    Complex.norm_of_nonneg hρ.le] at h
  have hc := norm_pos_iff.mpr h0
  rw [scaledNorm, eq_div_iff (by positivity), h]
  ring

/-- The actual number of zeros in the specified closed region, with multiplicity. -/
def zeroCount (a ρ u M : ℝ) (q : ℂ[X]) : ℕ :=
  (q.roots.filter fun z => ‖z‖ ≤ 1 / u ∧ ρ / (2 * M ^ 2) ≤ |Moments.g a z|).card

/-- A positive proportion in the region and an explicit existence statement
in the original variable. -/
def ZerosDetected (a ρ u M : ℝ) (q : ℂ[X]) : Prop :=
  0 < density a ρ M ∧ density a ρ M ≤ (zeroCount a ρ u M q : ℝ) / q.natDegree ∧
  ∃ z : ℂ, q.eval z = 0 ∧ ‖z‖ ≤ 1 / u ∧ ρ / (2 * M ^ 2) ≤ |Moments.g a z|

theorem count_occurrences (q : ℂ[X]) (p : ℂ → Prop) [DecidablePred p] :
    (q.roots.filter p).card = (Finset.univ.filter fun i : q.roots => p (i : ℂ)).card := by
  have h := Multiset.filter_map p (fun i : q.roots => (i : ℂ)) Finset.univ.val
  rw [Multiset.map_univ_coe] at h
  rw [h, Multiset.card_map]
  rfl

theorem zeros_of_detected (h : Detected a ρ u M (inverseRoots q)) :
    ZerosDetected a ρ u M q := by
  obtain ⟨hp, hl, hs, i, _, hi⟩ := h
  refine ⟨hp, hl.trans ?_, (i : ℂ), root_eval i, ?_⟩
  · rw [Moments.badFraction, card_indices, zeroCount, count_occurrences]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_mono ?_)) (Nat.cast_nonneg _)
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa only [inverseRoots, inv_inv] using (hs j hj).2
  · simpa only [inverseRoots, inv_inv] using hi

/-- A finite test on the coefficients of an arbitrary complex polynomial
with positive degree. No factorization is part of the input. -/
theorem finite_polynomial_test (ha : 1 / 2 < a) (hu : 1 < u) (hρ : u < ρ)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hd : 0 < q.natDegree) (h0 : q.coeff 0 ≠ 0)
    (hc : ∀ j : ℕ, scaledNorm ρ q j ≤ K * B ^ j)
    (hs : coefficientError a ρ u (radiusBound ρ K B) q.natDegree (normalized ρ q) ≤ ρ ^ 2) :
    ZerosDetected a ρ u (radiusBound ρ K B) q := by
  have hr := zero_lt_one.trans (hu.trans hρ)
  have : Nonempty q.roots := Fintype.card_pos_iff.mp ((card_indices q).symm ▸ hd)
  apply zeros_of_detected
  apply finite_product_test ha hu hρ hK hB (inverseRoots_ne_zero h0)
  · simpa only [norm_coeff_inverseRoots hr h0] using hc
  · rw [card_indices, ← normalized_eq_product hr h0]
    exact hs

end EulerSections
