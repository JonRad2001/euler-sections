module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finite Euler products and a uniform tail estimate

Compare a truncation with the product over any larger finite set of indices.
The omitted denominators give the relative error, which passes to the limit
over all finite sets without dividing by the limiting product.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace EulerSections

variable {ι : Type*} {Q : ι → ℕ} {b : ι → ℂ} {d n : ℕ}

/-- The norm cutoff is two to the power of the ceiling of `n / d` for positive `d`. -/
def cutOff (d n : ℕ) : ℕ := 2 ^ ((n + d - 1) / d)

/-- Each retained index contributes at least the inverse square of the cutoff. -/
theorem finite_cut (hQ : ∀ i, 1 < Q i) (hsum : Summable (fun i => (1 : ℝ) / (Q i : ℝ) ^ 2))
    (d n : ℕ) : {i | Q i ≤ cutOff d n}.Finite := by
  have hc : 0 < (cutOff d n : ℝ) := Nat.cast_pos.mpr (pow_pos Nat.zero_lt_two _)
  have he : ∀ᶠ i in cofinite, 1 / (Q i : ℝ) ^ 2 < 1 / (cutOff d n : ℝ) ^ 2 :=
    hsum.tendsto_cofinite_zero.eventually_lt_const (by positivity)
  refine (eventually_cofinite.mp he).subset fun i hi => not_lt_of_ge ?_
  have hi₀ : 0 < (Q i : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (hQ i))
  exact one_div_le_one_div_of_le (pow_pos hi₀ 2)
    (pow_le_pow_left₀ hi₀.le (Nat.cast_le.mpr hi) 2)

/-- The set of indices retained at order `n`. -/
def cutSet (Q : ι → ℕ) (hQ : ∀ i, 1 < Q i)
    (hsum : Summable (fun i => (1 : ℝ) / (Q i : ℝ) ^ 2)) (d n : ℕ) : Finset ι :=
  (finite_cut hQ hsum d n).toFinset

variable {hQ : ∀ i, 1 < Q i} {hsum : Summable (fun i => (1 : ℝ) / (Q i : ℝ) ^ 2)}

@[simp] theorem mem_cutSet {i : ι} : i ∈ cutSet Q hQ hsum d n ↔ Q i ≤ cutOff d n :=
  Set.Finite.mem_toFinset _

/-- The Euler product over all indices up to the norm cutoff. -/
def finiteEuler (Q : ι → ℕ) (b : ι → ℂ) (hQ : ∀ i, 1 < Q i)
    (hsum : Summable (fun i => (1 : ℝ) / (Q i : ℝ) ^ 2)) (d n : ℕ) (s : ℂ) : ℂ :=
  ∏ i ∈ cutSet Q hQ hsum d n, (1 - b i * (Q i : ℂ) ^ (-s))⁻¹

/-- At order zero the cutoff is one and no index is retained. -/
theorem finiteEuler_zero (hd : 0 < d) (s : ℂ) : finiteEuler Q b hQ hsum d 0 s = 1 := by
  have hc : cutOff d 0 = 1 := by
    rw [cutOff, zero_add, Nat.div_eq_of_lt (Nat.sub_lt hd Nat.zero_lt_one), pow_zero]
  have hs : cutSet Q hQ hsum d 0 = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    exact (hQ i).not_ge ((mem_cutSet.mp hi).trans_eq hc)
  rw [finiteEuler, hs, Finset.prod_empty]

namespace EulerTail

variable {q : ℕ} {z s : ℂ}

theorem norm_term_le (hq : 1 < q) (hz : ‖z‖ ≤ 1) (s : ℂ) :
    ‖z * (q : ℂ) ^ (-s)‖ ≤ (q : ℝ) ^ (-s.re) := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt hq), Complex.neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hz

theorem denom_ne_zero (hq : 1 < q) (hz : ‖z‖ ≤ 1) (hs : 1 < s.re) :
    1 - z * (q : ℂ) ^ (-s) ≠ 0 := by
  have hlt : ‖z * (q : ℂ) ^ (-s)‖ < 1 :=
    (norm_term_le hq hz s).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg
      (Nat.one_lt_cast.mpr hq) (neg_neg_of_pos (zero_lt_one.trans hs)))
  refine sub_ne_zero.mpr fun he => ?_
  rw [← he, norm_one] at hlt
  exact lt_irrefl _ hlt

end EulerTail

/-- Every finite Euler product is holomorphic on the half-plane of absolute convergence. -/
theorem finiteEuler_diff (hb : ∀ i, ‖b i‖ ≤ 1) :
    DifferentiableOn ℂ (finiteEuler Q b hQ hsum d n) {s : ℂ | 1 < s.re} := by
  refine DifferentiableOn.fun_finsetProd (u := cutSet Q hQ hsum d n)
    (f := fun i (s : ℂ) => (1 - b i * (Q i : ℂ) ^ (-s))⁻¹) fun i _ => ?_
  have hn : (Q i : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (hQ i)).ne'
  have hf : Differentiable ℂ (fun s : ℂ => 1 - b i * (Q i : ℂ) ^ (-s)) :=
    ((differentiable_id.neg.const_cpow (Or.inl hn)).const_mul (b i)).const_sub 1
  exact hf.differentiableOn.inv fun _ hs => EulerTail.denom_ne_zero (hQ i) (hb i) hs

namespace EulerTail

variable {q : ℕ} {z s : ℂ}

/-- For each omitted index, the extra exponent `2 * d` saves a factor of `4 ^ n`. -/
theorem pow_le_of_cutOff_lt (hd : 0 < d) (hc : cutOff d n < q) :
    (4 : ℝ) ^ n ≤ (q : ℝ) ^ (2 * d) := by
  have hn : n ≤ d * ((n + d - 1) / d) := by
    have hdiv := Nat.mod_add_div (n + d - 1) d
    have hmod := Nat.mod_lt (n + d - 1) hd
    omega
  have h₂ : 2 ^ n ≤ q ^ d := by
    calc
      2 ^ n ≤ 2 ^ (d * ((n + d - 1) / d)) := Nat.pow_le_pow_right Nat.zero_lt_two hn
      _ = cutOff d n ^ d := by rw [Nat.mul_comm d, pow_mul, cutOff]
      _ ≤ q ^ d := Nat.pow_le_pow_left hc.le d
  have h₄ : 4 ^ n ≤ q ^ (2 * d) := by
    calc
      4 ^ n = (2 ^ n) ^ 2 := by
        rw [← pow_mul, Nat.mul_comm n, pow_mul]
        norm_num
      _ ≤ (q ^ d) ^ 2 := Nat.pow_le_pow_left h₂ 2
      _ = q ^ (2 * d) := by rw [← pow_mul, Nat.mul_comm d]
  exact_mod_cast h₄

theorem omitted_term_le (hd : 0 < d) (hq : 1 < q) (hz : ‖z‖ ≤ 1) (hc : cutOff d n < q)
    (hs : 2 * (d : ℝ) + 2 ≤ s.re) :
    ‖z * (q : ℂ) ^ (-s)‖ ≤ 1 / (q : ℝ) ^ 2 * (1 / 4 : ℝ) ^ n := by
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hq)
  have he : ((2 * d + 2 : ℕ) : ℝ) ≤ s.re := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hs
  calc
    ‖z * (q : ℂ) ^ (-s)‖ ≤ (q : ℝ) ^ (-s.re) := norm_term_le hq hz s
    _ ≤ (q : ℝ) ^ (-((2 * d + 2 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq.le) (neg_le_neg he)
    _ = 1 / ((q : ℝ) ^ 2 * (q : ℝ) ^ (2 * d)) := by
      rw [Real.rpow_neg hq₀.le, Real.rpow_natCast, pow_add, mul_comm, one_div]
    _ ≤ 1 / ((q : ℝ) ^ 2 * 4 ^ n) := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_of_cutOff_lt hd hc) (sq_nonneg _))
    _ = 1 / (q : ℝ) ^ 2 * (1 / 4 : ℝ) ^ n := by
      rw [div_pow, one_pow, div_mul_div_comm, one_mul]

/-- A bound for the product of the omitted denominators, uniform in the finite set. -/
theorem norm_prod_sub_one_le (T : Finset ι) (x : ι → ℂ) {B u : ℝ}
    (hB : 0 ≤ B) (hu : u ≤ 1) (ht : ∑ i ∈ T, ‖x i‖ ≤ B * u) :
    ‖(∏ i ∈ T, (1 - x i)) - 1‖ ≤ Real.exp B * B * u := by
  let y := ∑ i ∈ T, ‖x i‖
  have hy : 0 ≤ y := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hyB : y ≤ B := ht.trans (mul_le_of_le_one_right hB hu)
  have hexp : Real.exp y - 1 ≤ Real.exp y * y := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith only [h]
  calc
    ‖(∏ i ∈ T, (1 - x i)) - 1‖ ≤ Real.exp y - 1 := by
      simpa only [sub_eq_add_neg, norm_neg, y] using
        T.norm_prod_one_add_sub_one_le (fun i => -x i)
    _ ≤ Real.exp y * y := hexp
    _ ≤ Real.exp B * (B * u) := mul_le_mul (Real.exp_le_exp.mpr hyB) ht hy (Real.exp_pos B).le
    _ = _ := (mul_assoc _ _ _).symm

/-- Exact cancellation occurs before taking any limit. Only the finite factors
need to be nonzero. -/
theorem finite_comparison [DecidableEq ι] {S T : Finset ι} (h : S ⊆ T)
    (x : ι → ℂ) (hx : ∀ i, 1 - x i ≠ 0) {C u : ℝ}
    (hprod : ‖(∏ i ∈ T \ S, (1 - x i)) - 1‖ ≤ C * u) :
    ‖(∏ i ∈ S, (1 - x i)⁻¹) - ∏ i ∈ T, (1 - x i)⁻¹‖ ≤
      C * ‖∏ i ∈ T, (1 - x i)⁻¹‖ * u := by
  have hn : (∏ i ∈ T \ S, (1 - x i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hx i
  have hc : (∏ i ∈ S, (1 - x i)⁻¹) =
      (∏ i ∈ T, (1 - x i)⁻¹) * ∏ i ∈ T \ S, (1 - x i) := by
    rw [← Finset.prod_sdiff h, Finset.prod_inv_distrib (s := T \ S),
      mul_right_comm, inv_mul_cancel₀ hn, one_mul]
  rw [hc, ← mul_sub_one, norm_mul, mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

end EulerTail

open EulerTail in
/-- Uniform relative error for the finite Euler product on the indicated closed
half-plane. The constant is independent of the order and the complex argument. -/
theorem finiteEuler_tail {F : ℂ → ℂ} (hd : 0 < d) (hQ : ∀ i, 1 < Q i)
    (hb : ∀ i, ‖b i‖ ≤ 1) (hsum : Summable (fun i => (1 : ℝ) / (Q i : ℝ) ^ 2))
    (hp : ∀ s : ℂ, 1 < s.re → HasProd (fun i => (1 - b i * (Q i : ℂ) ^ (-s))⁻¹) (F s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (s : ℂ), 2 * (d : ℝ) + 2 ≤ s.re →
      ‖finiteEuler Q b hQ hsum d n s - F s‖ ≤ C * ‖F s‖ * (1 / 4 : ℝ) ^ n := by
  classical
  let B := (∑' i, (1 : ℝ) / (Q i : ℝ) ^ 2) + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (tsum_nonneg fun _ => by positivity) zero_lt_one
  have hbound (U : Finset ι) : ∑ i ∈ U, (1 : ℝ) / (Q i : ℝ) ^ 2 ≤ B :=
    (hsum.sum_le_tsum U (fun _ _ => by positivity)).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨Real.exp B * B, mul_pos (Real.exp_pos B) hB, fun n s hs => ?_⟩
  let S := cutSet Q hQ hsum d n
  let x (i : ι) := b i * (Q i : ℂ) ^ (-s)
  have hs' : 1 < s.re := by linarith only [hs, Nat.cast_nonneg (α := ℝ) d]
  have hx : ∀ i, 1 - x i ≠ 0 := fun i => denom_ne_zero (hQ i) (hb i) hs'
  have hlim : Tendsto (fun T : Finset ι => ∏ i ∈ T, (1 - x i)⁻¹) atTop (𝓝 (F s)) :=
    hp s hs'
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hlim).norm
    ((tendsto_const_nhds.mul hlim.norm).mul tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop S] with T hT
  refine finite_comparison hT x hx ?_
  refine norm_prod_sub_one_le _ x hB.le (pow_le_one₀ (by norm_num) (by norm_num)) ?_
  calc
    ∑ i ∈ T \ S, ‖x i‖ ≤ ∑ i ∈ T \ S, 1 / (Q i : ℝ) ^ 2 * (1 / 4 : ℝ) ^ n := by
      refine Finset.sum_le_sum fun i hi => omitted_term_le hd (hQ i) (hb i) ?_ hs
      exact lt_of_not_ge fun h => (Finset.mem_sdiff.mp hi).2 (mem_cutSet.mpr h)
    _ = (∑ i ∈ T \ S, 1 / (Q i : ℝ) ^ 2) * (1 / 4 : ℝ) ^ n := (Finset.sum_mul ..).symm
    _ ≤ B * (1 / 4 : ℝ) ^ n := mul_le_mul_of_nonneg_right (hbound _) (by positivity)

end EulerSections
