/-
Copyright (c) 2026 Jonathan Radeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Radeck (AI-assisted)
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Absolute convergence of an Euler product on the right half-plane

This generalizes the arguments of `euler_value` in `PrimeWeights.lean` and
`inverse_diff`, `euler_diff` in `EulerComparison.lean` from the earlier
Radeck project on boundary poles (Apache-2.0). We take the summability of
the weights as input and work with the denominator product directly.
No number field or ordering of the index set is needed.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace EulerSections

variable {ι : Type*} {Q : ι → ℕ} {b : ι → ℂ}

/-- The weight bound at exponent two, in the form used for the quadratic remainder. -/
theorem square_summable (hw : ∀ r : ℝ, 1 < r → Summable (fun i => (Q i : ℝ) ^ (-r))) :
    Summable (fun i => (1 : ℝ) / (Q i : ℝ) ^ 2) := by
  simpa only [one_div, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two] using hw 2 one_lt_two

private theorem euler_term_le (hQ : ∀ i, 1 < Q i) (hb : ∀ i, ‖b i‖ ≤ 1) (i : ι) (s : ℂ) :
    ‖b i * (Q i : ℂ) ^ (-s)‖ ≤ (Q i : ℝ) ^ (-s.re) := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt (hQ i)), Complex.neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hb i)

/-- The deviations of the denominator factors from one are absolutely summable. -/
theorem euler_summable (hQ : ∀ i, 1 < Q i) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hw : ∀ r : ℝ, 1 < r → Summable (fun i => (Q i : ℝ) ^ (-r))) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun i => ‖b i * (Q i : ℂ) ^ (-s)‖) := by
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => euler_term_le hQ hb i s) (hw _ hs)

/-- On the open half-plane of absolute convergence the reciprocal Euler product
defines a holomorphic function that never vanishes. -/
theorem euler_exists (hQ : ∀ i, 1 < Q i) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hw : ∀ r : ℝ, 1 < r → Summable (fun i => (Q i : ℝ) ^ (-r))) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 1 < s.re} ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun i => (1 - b i * (Q i : ℂ) ^ (-s))⁻¹) (F s)) ∧
      ∀ s : ℂ, 1 < s.re → F s ≠ 0 := by
  let f (i : ι) (s : ℂ) := -(b i * (Q i : ℂ) ^ (-s))
  let D (s : ℂ) := ∏' i, (1 + f i s)
  have hsum (s : ℂ) (hs : 1 < s.re) : Summable (fun i => ‖f i s‖) := by
    simpa only [f, norm_neg] using euler_summable hQ hb hw hs
  have hn (s : ℂ) (hs : 1 < s.re) : D s ≠ 0 := by
    refine tprod_one_add_ne_zero_of_summable ?_ (hsum s hs)
    intro i he
    have hlt : ‖b i * (Q i : ℂ) ^ (-s)‖ < 1 :=
      (euler_term_le hQ hb i s).trans_lt
        (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hQ i)
          (neg_lt_zero.mpr (zero_lt_one.trans hs)))
    have heq : b i * (Q i : ℂ) ^ (-s) = 1 := neg_injective (eq_neg_of_add_eq_zero_right he)
    simp [heq] at hlt
  have hd (i : ι) : Differentiable ℂ (f i) := by
    have hne : (Q i : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (hQ i)).ne'
    exact ((differentiable_id.neg.const_cpow (Or.inl hne)).const_mul (b i)).neg
  -- On each smaller half-plane a single summable sequence bounds all the terms.
  have hD (r : ℝ) (hr : 1 < r) : DifferentiableOn ℂ D {s : ℂ | r < s.re} := by
    have ho : IsOpen {s : ℂ | r < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmaj (i : ι) (s : ℂ) (hs : r < s.re) : ‖f i s‖ ≤ (Q i : ℝ) ^ (-r) := by
      simp only [f, norm_neg]
      exact (euler_term_le hQ hb i s).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hQ i).le) (neg_le_neg hs.le))
    have hloc := Summable.hasProdLocallyUniformlyOn_one_add (f := f) ho (hw r hr)
      (Eventually.of_forall hmaj) (fun i => (hd i).continuous.continuousOn)
    have hlim := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hloc
    refine hlim.differentiableOn (Eventually.of_forall fun E => ?_) ho
    exact (Differentiable.fun_finsetProd (f := fun i s => 1 + f i s) (u := E)
      (fun i _ => (hd i).const_add 1)).differentiableOn
  refine ⟨fun s => (D s)⁻¹, ?_, ?_, fun s hs => inv_ne_zero (hn s hs)⟩
  · intro s hs
    obtain ⟨r, hr, hrs⟩ := exists_between (show 1 < s.re from hs)
    have ho : IsOpen {s : ℂ | r < s.re} := isOpen_lt continuous_const Complex.continuous_re
    exact (((hD r hr).differentiableAt (ho.mem_nhds hrs)).inv (hn s hs)).differentiableWithinAt
  intro s hs
  simpa only [D, f, sub_eq_add_neg] using
    (multipliable_one_add_of_summable (hsum s hs)).hasProd.inv₀ (hn s hs)

end EulerSections
