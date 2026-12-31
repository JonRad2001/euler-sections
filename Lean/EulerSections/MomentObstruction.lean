module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A two-moment obstruction for reciprocal roots

An arbitrary nonempty finite family is indexed with multiplicities. Only
two real moments and a mean absolute deviation of the squared radii enter
the estimate. A positive proportion of the family then yields points in
a smaller closed disk separated from the zero set of the function `g`.

* `moment_obstruction` controls the mean of the squares of `Q`.
* `moment_bad_proportion` and `moment_bad_root` give the finite conclusions
  under a single explicit bound on the error.
* `eventually_moment_bad_proportion` and `eventually_moment_bad_root` apply
  along any filter, including a subsequence of polynomial degrees.

No assumptions about polynomials or analytic continuation are needed here.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace EulerSections
namespace Moments

variable {ι : Type*} [Fintype ι]

/-- Uniform mean over the indices, so equal values are counted separately. -/
def avg (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι

def B (a : ℝ) : ℝ := 2 * a - 1

def T (a ρ : ℝ) : ℝ := B a * ρ ^ 2 - (B a + 2)

def Q (a : ℝ) (x : ℂ) : ℝ := B a * ‖x‖ ^ 2 + 2 * x.re - (2 * a + 1)

def g (a : ℝ) (z : ℂ) : ℝ := 2 * a * (1 - ‖z‖ ^ 2) - ‖1 - z‖ ^ 2

def m1 (α : ι → ℂ) : ℝ := avg fun i => (α i).re

def m2 (α : ι → ℂ) : ℝ := avg fun i => (α i ^ 2).re

def D (ρ : ℝ) (α : ι → ℂ) : ℝ := avg fun i => |‖α i‖ ^ 2 - ρ ^ 2|

/-- Uniform bound for the absolute value of `Q` on the disk of radius `M`. -/
def K (a M : ℝ) : ℝ := B a * M ^ 2 + 2 * M + (2 * a + 1)

/-- The coefficient of the radial deviation in the error estimate. -/
def radialCoeff (a M ρ : ℝ) : ℝ :=
  2 + B a * (2 * |T a ρ| + 4 * M + B a * (M ^ 2 + ρ ^ 2))

def E (a M ρ : ℝ) (α : ι → ℂ) : ℝ :=
  4 * |T a ρ| * |m1 α| + 2 * |m2 α| + radialCoeff a M ρ * D ρ α

/-- Indices for which the reciprocal point passes both quantitative tests. -/
def badSet (a ρ u : ℝ) (α : ι → ℂ) : Finset ι :=
  Finset.univ.filter fun i => u ≤ ‖α i‖ ∧ ρ / 2 ≤ |Q a (α i)|

def badFraction (a ρ u : ℝ) (α : ι → ℂ) : ℝ :=
  ((badSet a ρ u α).card : ℝ) / Fintype.card ι

theorem avg_add (f h : ι → ℝ) :
    avg (fun i => f i + h i) = avg f + avg h := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_mul (k : ℝ) (f : ι → ℝ) :
    avg (fun i => k * f i) = k * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

theorem avg_const [Nonempty ι] (k : ℝ) : avg (fun _ : ι => k) = k := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avg, div_eq_iff hn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem avg_mono {f h : ι → ℝ} (hf : ∀ i, f i ≤ h i) : avg f ≤ avg h :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hf i) (Nat.cast_nonneg _)

theorem abs_avg_le (f : ι → ℝ) : |avg f| ≤ avg (fun i => |f i|) := by
  unfold avg
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card ι)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs f _) (Nat.cast_nonneg _)

theorem avg_indicator (a ρ u : ℝ) (α : ι → ℂ) :
    avg (fun i => if u ≤ ‖α i‖ ∧ ρ / 2 ≤ |Q a (α i)| then 1 else 0) =
      badFraction a ρ u α := by
  rw [avg, Finset.sum_boole, badFraction, badSet]

/-- Error after separating the first two real moments from the squared test. -/
def residual (a ρ : ℝ) (x : ℂ) : ℝ :=
  Q a x ^ 2 - (T a ρ ^ 2 + 2 * ρ ^ 2 + 4 * T a ρ * x.re + 2 * (x ^ 2).re)

theorem residual_identity (a ρ : ℝ) (x : ℂ) :
    residual a ρ x =
      (2 + B a * (2 * T a ρ + 4 * x.re + B a * (‖x‖ ^ 2 - ρ ^ 2))) *
        (‖x‖ ^ 2 - ρ ^ 2) := by
  unfold residual Q T B
  rw [Complex.sq_norm, Complex.normSq_apply, pow_two x, Complex.mul_re]
  ring

variable {a M ρ u : ℝ} {x : ℂ}

theorem B_pos (ha : 1 / 2 < a) : 0 < B a := by
  unfold B
  linarith

theorem K_pos (ha : 1 / 2 < a) (hM : 1 ≤ M) : 0 < K a M := by
  have hb := B_pos ha
  have ha' : 0 < a := by linarith
  have hm : 0 < M := by linarith
  unfold K
  positivity

theorem abs_Q_le (ha : 1 / 2 < a) (hx : ‖x‖ ≤ M) : |Q a x| ≤ K a M := by
  have hb := B_pos ha
  have hr := (Complex.abs_re_le_norm x).trans hx
  have hn := pow_le_pow_left₀ (norm_nonneg x) hx 2
  have hc : 0 < 2 * a + 1 := by linarith
  unfold Q K
  calc
    _ ≤ |B a * ‖x‖ ^ 2 + 2 * x.re| + |2 * a + 1| := abs_sub _ _
    _ ≤ |B a * ‖x‖ ^ 2| + |2 * x.re| + |2 * a + 1| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ = B a * ‖x‖ ^ 2 + 2 * |x.re| + (2 * a + 1) := by
      rw [abs_of_nonneg (mul_nonneg hb.le (sq_nonneg _)), abs_mul, abs_of_pos hc]
      norm_num
    _ ≤ _ := by gcongr

theorem abs_residual_le (ha : 1 / 2 < a) (hx : ‖x‖ ≤ M) (ρ : ℝ) :
    |residual a ρ x| ≤ radialCoeff a M ρ * |‖x‖ ^ 2 - ρ ^ 2| := by
  have hb := B_pos ha
  have hr := (Complex.abs_re_le_norm x).trans hx
  have hn := pow_le_pow_left₀ (norm_nonneg x) hx 2
  have hd : |‖x‖ ^ 2 - ρ ^ 2| ≤ M ^ 2 + ρ ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    exact add_le_add hn le_rfl
  rw [residual_identity, abs_mul, radialCoeff]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · norm_num
  rw [abs_mul, abs_of_pos hb]
  refine mul_le_mul_of_nonneg_left ?_ hb.le
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    gcongr
  · rw [abs_mul, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left hd hb.le

theorem avg_residual_le {α : ι → ℂ} (ha : 1 / 2 < a) (hα : ∀ i, ‖α i‖ ≤ M) (ρ : ℝ) :
    |avg (fun i => residual a ρ (α i))| ≤ radialCoeff a M ρ * D ρ α := by
  refine (abs_avg_le _).trans ?_
  rw [D, ← avg_mul]
  exact avg_mono fun i => abs_residual_le ha (hα i) ρ

theorem avg_identity [Nonempty ι] (a ρ : ℝ) (α : ι → ℂ) :
    avg (fun i => Q a (α i) ^ 2) - (T a ρ ^ 2 + 2 * ρ ^ 2) =
      4 * T a ρ * m1 α + 2 * m2 α + avg (fun i => residual a ρ (α i)) := by
  have heq : (fun i => Q a (α i) ^ 2) = fun i =>
      T a ρ ^ 2 + 2 * ρ ^ 2 + 4 * T a ρ * (α i).re + 2 * (α i ^ 2).re +
        residual a ρ (α i) := by
    funext i
    unfold residual
    ring
  rw [heq, avg_add, avg_add, avg_add, avg_const, avg_mul, avg_mul, m1, m2]
  ring

end Moments

open Moments

/-- The quantitative two-moment estimate. The radius and the upper bound
need no lower bounds for this estimate alone. -/
theorem moment_obstruction {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℂ}
    {a M : ℝ} (ha : 1 / 2 < a) (hα : ∀ i, ‖α i‖ ≤ M) (ρ : ℝ) :
    |avg (fun i => Q a (α i) ^ 2) - (T a ρ ^ 2 + 2 * ρ ^ 2)| ≤
      4 * |T a ρ| * |m1 α| + 2 * |m2 α| +
        (2 + B a * (2 * |T a ρ| + 4 * M + B a * (M ^ 2 + ρ ^ 2))) * D ρ α := by
  rw [avg_identity]
  refine (abs_add_le _ _).trans (add_le_add ?_ (avg_residual_le ha hα ρ))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  norm_num

namespace Moments

variable {a M ρ u : ℝ} {x : ℂ}

/-- Clearing the denominator in the test at a reciprocal point. -/
theorem reciprocal_identity (a : ℝ) (hx : x ≠ 0) : ‖x‖ ^ 2 * g a x⁻¹ = Q a x := by
  have hn : ‖x‖ ^ 2 * ‖x⁻¹‖ ^ 2 = 1 := by
    rw [← mul_pow, ← Complex.norm_mul, mul_inv_cancel₀ hx, Complex.sq_norm, Complex.normSq_one]
  have hs : ‖x‖ ^ 2 * ‖1 - x⁻¹‖ ^ 2 = ‖x - 1‖ ^ 2 := by
    rw [← mul_pow, ← Complex.norm_mul, mul_sub, mul_one, mul_inv_cancel₀ hx]
  have hr : ‖x - 1‖ ^ 2 = ‖x‖ ^ 2 + 1 - 2 * x.re := by
    simp [Complex.sq_norm, Complex.normSq_sub]
  unfold g Q B
  linear_combination -(2 * a) * hn - hs - hr

theorem reciprocal_bounds (hu : 1 < u) (hux : u ≤ ‖x‖) (hx : ‖x‖ ≤ M)
    (hq : ρ / 2 ≤ |Q a x|) :
    ‖x⁻¹‖ ≤ 1 / u ∧ ρ / (2 * M ^ 2) ≤ |g a x⁻¹| := by
  have hu₀ : 0 < u := lt_trans zero_lt_one hu
  have hx₀ := hu₀.trans_le hux
  have hM := hx₀.trans_le hx
  constructor
  · have h1 : ‖(1 : ℂ)‖ = 1 := by rw [Complex.norm_def, Complex.normSq_one, Real.sqrt_one]
    rw [← one_div x, Complex.norm_div, h1]
    exact one_div_le_one_div_of_le hu₀ hux
  · rw [← reciprocal_identity a (norm_pos_iff.mp hx₀), abs_mul,
      abs_of_nonneg (sq_nonneg _)] at hq
    have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx₀.le hx 2) (abs_nonneg (g a x⁻¹))
    rw [div_le_iff₀ (by positivity : 0 < 2 * M ^ 2)]
    linarith only [hq, hm]

/-- Every index in the filtered family yields a disk point separated from the test curve. -/
theorem reciprocal_of_mem {ι : Type*} [Fintype ι] {α : ι → ℂ} {i : ι}
    (hu : 1 < u) (hα : ∀ j, ‖α j‖ ≤ M) (hi : i ∈ badSet a ρ u α) :
    ‖(α i)⁻¹‖ ≤ 1 / u ∧ ρ / (2 * M ^ 2) ≤ |g a (α i)⁻¹| := by
  obtain ⟨_, hx, hq⟩ := Finset.mem_filter.mp hi
  exact reciprocal_bounds hu hx (hα i) hq

/-- The entire contribution from a point inside radius `u` can be charged
to its deviation from the prescribed squared radius. -/
theorem inside_estimate (ha : 1 / 2 < a) (hu : 1 < u) (hρ : u < ρ)
    (hx : ‖x‖ ≤ M) (hin : ‖x‖ < u) :
    Q a x ^ 2 ≤ K a M ^ 2 / (ρ ^ 2 - u ^ 2) * |‖x‖ ^ 2 - ρ ^ 2| := by
  have hgap : 0 < ρ ^ 2 - u ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hρ (by linarith) (by decide))
  have hd : ρ ^ 2 - u ^ 2 ≤ |‖x‖ ^ 2 - ρ ^ 2| := by
    have hn := pow_le_pow_left₀ (norm_nonneg x) hin.le 2
    linarith only [hn, neg_le_abs (‖x‖ ^ 2 - ρ ^ 2)]
  have hk := pow_le_pow_left₀ (abs_nonneg _) (abs_Q_le ha hx) 2
  rw [sq_abs] at hk
  have h := mul_le_mul_of_nonneg_left hd (div_nonneg (sq_nonneg (K a M)) hgap.le)
  rw [div_mul_cancel₀ _ hgap.ne'] at h
  exact hk.trans h

theorem point_upper (ha : 1 / 2 < a) (hu : 1 < u) (hρ : u < ρ) (hx : ‖x‖ ≤ M) :
    Q a x ^ 2 ≤ ρ ^ 2 / 4 + K a M ^ 2 / (ρ ^ 2 - u ^ 2) * |‖x‖ ^ 2 - ρ ^ 2| +
      K a M ^ 2 * (if u ≤ ‖x‖ ∧ ρ / 2 ≤ |Q a x| then 1 else 0) := by
  have hgap : 0 < ρ ^ 2 - u ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hρ (by linarith) (by decide))
  have hn := mul_nonneg (div_nonneg (sq_nonneg (K a M)) hgap.le)
    (abs_nonneg (‖x‖ ^ 2 - ρ ^ 2))
  rcases lt_or_ge ‖x‖ u with hin | hout
  · rw [if_neg (fun h => hin.not_ge h.1), mul_zero]
    linarith only [inside_estimate ha hu hρ hx hin, sq_nonneg ρ]
  rcases lt_or_ge |Q a x| (ρ / 2) with hsmall | hlarge
  · rw [if_neg (fun h => hsmall.not_ge h.2), mul_zero]
    have hq := pow_le_pow_left₀ (abs_nonneg _) hsmall.le 2
    rw [sq_abs] at hq
    linarith only [hq, hn]
  · rw [if_pos ⟨hout, hlarge⟩, mul_one]
    have hq := pow_le_pow_left₀ (abs_nonneg _) (abs_Q_le ha hx) 2
    rw [sq_abs] at hq
    linarith only [hq, hn, sq_nonneg ρ]

theorem avg_upper {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℂ}
    (ha : 1 / 2 < a) (hu : 1 < u) (hρ : u < ρ) (hα : ∀ i, ‖α i‖ ≤ M) :
    avg (fun i => Q a (α i) ^ 2) ≤ ρ ^ 2 / 4 +
      K a M ^ 2 / (ρ ^ 2 - u ^ 2) * D ρ α + K a M ^ 2 * badFraction a ρ u α := by
  have h := avg_mono fun i => point_upper ha hu hρ (hα i)
  rw [avg_add, avg_add, avg_const, avg_mul, avg_mul, avg_indicator] at h
  exact h

end Moments

variable {a M ρ u : ℝ}

section Finite

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℂ}

/-- Trade-off between the error terms and the proportion passing both tests. -/
theorem moment_density_bound (ha : 1 / 2 < a) (hu : 1 < u) (hρ : u < ρ)
    (hα : ∀ i, ‖α i‖ ≤ M) :
    T a ρ ^ 2 + 7 * ρ ^ 2 / 4 ≤ E a M ρ α +
      K a M ^ 2 / (ρ ^ 2 - u ^ 2) * D ρ α + K a M ^ 2 * badFraction a ρ u α := by
  have he : |avg (fun i => Q a (α i) ^ 2) - (T a ρ ^ 2 + 2 * ρ ^ 2)| ≤ E a M ρ α :=
    moment_obstruction ha hα ρ
  linarith only [(abs_le.mp he).1, avg_upper ha hu hρ hα]

/-- An explicit positive fraction of all indices is forced away from the test curve. -/
theorem moment_bad_proportion (ha : 1 / 2 < a) (hM : 1 ≤ M) (hu : 1 < u) (hρ : u < ρ)
    (hα : ∀ i, ‖α i‖ ≤ M)
    (hsmall : E a M ρ α + K a M ^ 2 / (ρ ^ 2 - u ^ 2) * D ρ α ≤ ρ ^ 2) :
    0 < 3 * ρ ^ 2 / (4 * K a M ^ 2) ∧
      3 * ρ ^ 2 / (4 * K a M ^ 2) ≤ badFraction a ρ u α := by
  have hK := K_pos ha hM
  have hρ₀ : 0 < ρ := by linarith
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity : 0 < 4 * K a M ^ 2)]
    linarith only [moment_density_bound ha hu hρ hα, hsmall, sq_nonneg (T a ρ)]

/-- The selected value is nonzero before inversion since its norm is at least `u > 1`. -/
theorem moment_bad_root (ha : 1 / 2 < a) (hM : 1 ≤ M) (hu : 1 < u) (hρ : u < ρ)
    (hα : ∀ i, ‖α i‖ ≤ M)
    (hsmall : E a M ρ α + K a M ^ 2 / (ρ ^ 2 - u ^ 2) * D ρ α ≤ ρ ^ 2) :
    ∃ i, u ≤ ‖α i‖ ∧ ρ / 2 ≤ |Q a (α i)| ∧
      ‖(α i)⁻¹‖ ≤ 1 / u ∧ ρ / (2 * M ^ 2) ≤ |g a (α i)⁻¹| := by
  obtain ⟨hp, hl⟩ := moment_bad_proportion ha hM hu hρ hα hsmall
  have hpos := hp.trans_le hl
  obtain ⟨i, hi⟩ : (badSet a ρ u α).Nonempty := by
    by_contra h
    rw [badFraction, Finset.not_nonempty_iff_eq_empty.mp h] at hpos
    simp at hpos
  have hx := (Finset.mem_filter.mp hi).2
  exact ⟨i, hx.1, hx.2, reciprocal_of_mem hu hα hi⟩

end Finite

section Asymptotic

variable {κ : Type*} {l : Filter κ} {ι : κ → Type*} [∀ n, Fintype (ι n)]
  {α : ∀ n, ι n → ℂ}

/-- The finite error threshold is eventually satisfied along any filter.
Both the index type and the size of the family may vary. -/
theorem eventually_moment_small (a M : ℝ) (hu : 1 < u) (hρ : u < ρ)
    (h₁ : Tendsto (fun n => m1 (α n)) l (𝓝 0))
    (h₂ : Tendsto (fun n => m2 (α n)) l (𝓝 0))
    (hD : Tendsto (fun n => D ρ (α n)) l (𝓝 0)) :
    ∀ᶠ n in l, E a M ρ (α n) + K a M ^ 2 / (ρ ^ 2 - u ^ 2) * D ρ (α n) ≤ ρ ^ 2 := by
  have h₁₂ := (h₁.abs.const_mul (4 * |T a ρ|)).add (h₂.abs.const_mul 2)
  have he := h₁₂.add (hD.const_mul (radialCoeff a M ρ))
  have ht : Tendsto (fun n => E a M ρ (α n) +
      K a M ^ 2 / (ρ ^ 2 - u ^ 2) * D ρ (α n)) l (𝓝 0) := by
    simpa only [E, abs_zero, mul_zero, add_zero] using
      he.add (hD.const_mul (K a M ^ 2 / (ρ ^ 2 - u ^ 2)))
  exact ht.eventually_le_const (sq_pos_of_pos (by linarith))

variable [∀ n, Nonempty (ι n)]

/-- The lower bound is uniform in the size of the family. -/
theorem eventually_moment_bad_proportion (ha : 1 / 2 < a) (hM : 1 ≤ M)
    (hu : 1 < u) (hρ : u < ρ) (hα : ∀ᶠ n in l, ∀ i, ‖α n i‖ ≤ M)
    (h₁ : Tendsto (fun n => m1 (α n)) l (𝓝 0))
    (h₂ : Tendsto (fun n => m2 (α n)) l (𝓝 0))
    (hD : Tendsto (fun n => D ρ (α n)) l (𝓝 0)) :
    ∀ᶠ n in l, 0 < 3 * ρ ^ 2 / (4 * K a M ^ 2) ∧
      3 * ρ ^ 2 / (4 * K a M ^ 2) ≤ badFraction a ρ u (α n) := by
  exact (hα.and (eventually_moment_small a M hu hρ h₁ h₂ hD)).mono fun _ h =>
    moment_bad_proportion ha hM hu hρ h.1 h.2

/-- Eventually a reciprocal root gives a point in the fixed disk of radius
`1/u < 1` where the test function is bounded away from zero. -/
theorem eventually_moment_bad_root (ha : 1 / 2 < a) (hM : 1 ≤ M)
    (hu : 1 < u) (hρ : u < ρ) (hα : ∀ᶠ n in l, ∀ i, ‖α n i‖ ≤ M)
    (h₁ : Tendsto (fun n => m1 (α n)) l (𝓝 0))
    (h₂ : Tendsto (fun n => m2 (α n)) l (𝓝 0))
    (hD : Tendsto (fun n => D ρ (α n)) l (𝓝 0)) :
    ∀ᶠ n in l, ∃ i : ι n, u ≤ ‖α n i‖ ∧ ρ / 2 ≤ |Q a (α n i)| ∧
      ‖(α n i)⁻¹‖ ≤ 1 / u ∧ ρ / (2 * M ^ 2) ≤ |g a (α n i)⁻¹| := by
  exact (hα.and (eventually_moment_small a M hu hρ h₁ h₂ hD)).mono fun _ h =>
    moment_bad_root ha hM hu hρ h.1 h.2

end Asymptotic

end EulerSections
