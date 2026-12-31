module

public import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville

/-!
# Taylor sections on a fixed disk

Cauchy's estimate at radius `1 / 3` turns a function error of size
`C * (1 / 4) ^ n` into a coefficient error of at most `C * (3 / 4) ^ n`
simultaneously for all indices up to `n`.
-/

@[expose] public section
noncomputable section

open Filter Topology Polynomial

namespace EulerSections

/-- The normalized Taylor coefficient at the origin. -/
def tc (f : ℂ → ℂ) (j : ℕ) : ℂ :=
  iteratedDeriv j f 0 / (j.factorial : ℂ)

/-- Taylor truncation through degree `n`, including the constant term. -/
def taylorSection (n : ℕ) (f : ℂ → ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (tc f j)

@[simp] theorem tc_zero (f : ℂ → ℂ) : tc f 0 = f 0 := by
  simp [tc]

theorem natDegree_taylorSection (n : ℕ) (f : ℂ → ℂ) :
    (taylorSection n f).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le (Finset.range (n + 1)) (fun j => monomial j (tc f j))
    fun _ hj => (natDegree_monomial_le _).trans (Finset.mem_range_succ_iff.mp hj)

theorem coeff_taylorSection (n : ℕ) (f : ℂ → ℂ) {j : ℕ} (hj : j ≤ n) :
    (taylorSection n f).coeff j = tc f j := by
  simp [taylorSection, finsetSum_coeff, coeff_monomial, hj]

variable {f g : ℂ → ℂ}

/-- The Taylor series represents the function in a neighborhood of the origin. -/
theorem tc_hasSum (hf : DifferentiableOn ℂ f (Metric.closedBall 0 (1 / 3 : ℝ))) :
    ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun j : ℕ => tc f j * z ^ j) (f z) :=
  Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ)
    (show (0 : ℝ) < 1 / 3 from one_div_pos.mpr zero_lt_three)) fun z hz => by
      simpa only [tc, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_assoc,
        mul_left_comm] using Complex.hasSum_taylorSeries_on_ball
          (hf.mono Metric.ball_subset_closedBall) hz

/-- Cauchy's estimate with the factorial divided out. -/
theorem norm_tc_le (hf : DifferentiableOn ℂ f (Metric.closedBall 0 (1 / 3 : ℝ)))
    {M : ℝ} (hM : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 3 : ℝ), ‖f z‖ ≤ M) (j : ℕ) :
    ‖tc f j‖ ≤ M * 3 ^ j :=
  have hfac : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr j.factorial_pos
  by simpa only [tc, norm_div, Complex.norm_natCast, div_le_iff₀' hfac,
    one_div, inv_pow, div_inv_eq_mul, mul_assoc] using
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
      (one_div_pos.mpr zero_lt_three) (hf.diffContOnCl_ball (Set.Subset.refl _)) hM

/-- Geometric growth of the Taylor coefficients of the limiting germ. -/
theorem tc_bound (hf : DifferentiableOn ℂ f (Metric.closedBall 0 (1 / 3 : ℝ))) :
    ∃ B K : ℝ, 1 < B ∧ 0 < K ∧ ∀ j : ℕ, ‖tc f j‖ ≤ K * B ^ j :=
  let ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (1 / 3 : ℝ)).exists_bound_of_continuousOn
    hf.continuousOn
  ⟨3, max M 1, Nat.one_lt_ofNat, zero_lt_one.trans_le (le_max_right _ _),
    norm_tc_le hf (fun z hz => (hM z (Metric.sphere_subset_closedBall hz)).trans
      (le_max_left _ _))⟩

theorem tc_sub (hf : DifferentiableOn ℂ f (Metric.closedBall 0 (1 / 3 : ℝ)))
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 (1 / 3 : ℝ))) (j : ℕ) :
    tc (f - g) j = tc f j - tc g j :=
  have h0 : Metric.closedBall (0 : ℂ) (1 / 3 : ℝ) ∈ 𝓝 0 :=
    Metric.closedBall_mem_nhds _ (one_div_pos.mpr zero_lt_three)
  (congrArg (fun z : ℂ => z / j.factorial)
    (iteratedDeriv_sub (n := j) (hf.analyticAt h0).contDiffAt (hg.analyticAt h0).contDiffAt)).trans
      (sub_div _ _ _)

/-- The factor from Cauchy's estimate is at most `3 ^ n` throughout the row. -/
theorem norm_coeff_taylorSection_sub_le
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 (1 / 3 : ℝ)))
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 (1 / 3 : ℝ)))
    {C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (herr : ∀ z : ℂ, ‖z‖ ≤ 1 / 3 → ‖g z - f z‖ ≤ C * (1 / 4 : ℝ) ^ n)
    {j : ℕ} (hj : j ≤ n) :
    ‖(taylorSection n g).coeff j - tc f j‖ ≤ C * (3 / 4 : ℝ) ^ n :=
  calc
    _ = ‖tc g j - tc f j‖ := congrArg (fun z => ‖z - tc f j‖) (coeff_taylorSection n g hj)
    _ = ‖tc (g - f) j‖ := congrArg norm (tc_sub hg hf j).symm
    _ ≤ C * (1 / 4 : ℝ) ^ n * 3 ^ j :=
      norm_tc_le (hg.sub hf) (fun z hz => herr z (mem_sphere_zero_iff_norm.mp hz).le) j
    _ ≤ C * (1 / 4 : ℝ) ^ n * 3 ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Nat.one_le_ofNat hj)
        (mul_nonneg hC (pow_nonneg (one_div_pos.mpr zero_lt_four).le n))
    _ = C * (3 / 4 : ℝ) ^ n := by rw [mul_assoc, ← mul_pow, mul_comm (1 / 4 : ℝ), mul_one_div]

/-- Exponentially accurate function approximations give a single error
sequence for the entire triangle of Taylor coefficients. -/
theorem taylorSection_approx {u : ℕ → ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 (1 / 3 : ℝ)))
    (hu : ∀ n : ℕ, DifferentiableOn ℂ (u n) (Metric.closedBall 0 (1 / 3 : ℝ)))
    (herr : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 3 →
      ‖u n z - f z‖ ≤ C * (1 / 4 : ℝ) ^ n) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n j : ℕ, j ≤ n →
      ‖(taylorSection n (u n)).coeff j - tc f j‖ ≤ ε n :=
  let ⟨C, hC, h⟩ := herr
  have hr : (3 / 4 : ℝ) < 1 := by norm_num
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg zero_lt_three.le zero_lt_four.le) hr).const_mul C
  ⟨fun n => C * (3 / 4 : ℝ) ^ n, (mul_zero C) ▸ ht,
    fun n _ hj => norm_coeff_taylorSection_sub_le hf (hu n) hC.le n (h n) hj⟩

end EulerSections
