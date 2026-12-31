module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Polynomial sections of a scalar power series on the unit disk

Subexponential coefficient bounds give a radius of convergence at least one.
An error bound uniform in each row costs at most a geometric factor on
every smaller disk. Conversely, a local expansion of a holomorphic function
on the unit disk agrees with its Cauchy expansion on each smaller disk.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology
open scoped ENNReal NNReal

namespace EulerSections

open FormalMultilinearSeries

variable {q : ℕ → ℂ[X]} {c : ℕ → ℂ} {F : ℂ → ℂ}

/-- The coefficient bound is equivalent to convergence radius at least one.
Neither direction requires convergence on the boundary. -/
theorem sections_radius_iff :
    (∀ R : ℝ, 1 < R → ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ‖c j‖ ≤ K * R ^ j) ↔
      1 ≤ (ofScalars ℂ c).radius := by
  constructor
  · intro hg
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r hr hr' => ?_
    have hp : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
    have h1 := NNReal.coe_lt_one.mpr (ENNReal.coe_lt_one_iff.mp hr')
    obtain ⟨K, _, hK⟩ := hg (r : ℝ)⁻¹ ((one_lt_inv₀ hp).mpr h1)
    refine (ofScalars ℂ c).le_radius_of_bound K fun j => ?_
    rw [ofScalars_norm, ← le_div_iff₀ (pow_pos hp j)]
    simpa only [inv_pow, div_eq_mul_inv] using hK j
  intro h R hR
  have hp := inv_pos.mpr (zero_lt_one.trans hR)
  let r : ℝ≥0 := ⟨R⁻¹, hp.le⟩
  have hr : r < 1 := NNReal.coe_lt_one.mp (inv_lt_one_of_one_lt₀ hR)
  have hb := (ofScalars ℂ c).norm_le_div_pow_of_pos_of_lt_radius
    (show 0 < r from hp) ((ENNReal.coe_lt_one_iff.mpr hr).trans_le h)
  simpa only [ofScalars_norm, show (r : ℝ) = R⁻¹ from rfl, inv_pow, div_inv_eq_mul] using hb

/-- A holomorphic extension of the specified germ has the same expansion
throughout the unit disk, with subexponential coefficient growth. -/
theorem sections_of_germ
    (hF : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) 1))
    (hseries : ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun j : ℕ => c j * z ^ j) (F z)) :
    (∀ R : ℝ, 1 < R → ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ‖c j‖ ≤ K * R ^ j) ∧
      ∀ z : ℂ, ‖z‖ < 1 → F z = ∑' j : ℕ, c j * z ^ j := by
  have hp : HasFPowerSeriesAt F (ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    simpa only [coeff_ofScalars, smul_eq_mul, zero_add, mul_comm] using hseries
  obtain ⟨_, hp⟩ := hp
  have hb (r : ℝ≥0) (hr : 0 < r) (hr' : r < 1) :
      HasFPowerSeriesOnBall F (ofScalars ℂ c) 0 r :=
    hp.exchange_radius ((hF.differentiableOn.mono
      (Metric.closedBall_subset_ball (NNReal.coe_lt_one.mpr hr'))).hasFPowerSeriesOnBall hr)
  refine ⟨sections_radius_iff.mpr ?_, fun z hz => ?_⟩
  · exact ENNReal.le_of_forall_pos_nnreal_lt fun r hr hr' =>
      (hb r hr (ENNReal.coe_lt_one_iff.mp hr')).r_le
  obtain ⟨r, hzr, hr⟩ := exists_between (show ‖z‖₊ < 1 from NNReal.coe_lt_one.mp hz)
  have hm : z ∈ Metric.eball (0 : ℂ) r := mem_eball_zero_iff.mpr (ENNReal.coe_lt_coe.mpr hzr)
  simpa only [zero_add, ofScalars_apply_eq, smul_eq_mul] using
    ((hb r (zero_le.trans_lt hzr) hr).hasSum hm).tsum_eq.symm

/-- The sum is holomorphic throughout the disk and converges absolutely
at each of its points. -/
theorem sections_holomorphic
    (hg : ∀ R : ℝ, 1 < R → ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ‖c j‖ ≤ K * R ^ j) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' j : ℕ, c j * z ^ j) (Metric.ball (0 : ℂ) 1) ∧
      ∀ z : ℂ, ‖z‖ < 1 → Summable (fun j : ℕ => ‖c j * z ^ j‖) := by
  have hr := sections_radius_iff.mp hg
  have hm (z : ℂ) (hz : ‖z‖ < 1) : z ∈ Metric.eball (0 : ℂ) (ofScalars ℂ c).radius :=
    mem_eball_zero_iff.mpr ((ENNReal.coe_lt_one_iff.mpr
      (show ‖z‖₊ < 1 from NNReal.coe_lt_one.mp hz)).trans_le hr)
  constructor
  · have hi : Metric.ball (0 : ℂ) 1 ⊆ Metric.eball 0 (ofScalars ℂ c).radius :=
      fun z hz => hm z (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
    simpa only [← smul_eq_mul, ← ofScalarsSum_eq_tsum] using!
      (ofScalars ℂ c).analyticOnNhd.mono hi
  intro z hz
  simpa only [ofScalars_apply_eq, smul_eq_mul] using (ofScalars ℂ c).summable_norm_apply (hm z hz)

/-- Uniform error on a smaller disk, independent of the degree.
The coefficient of degree n is included even if the row has lower degree. -/
theorem section_row_error {p : ℂ[X]} {n : ℕ} {δ r : ℝ} {z : ℂ}
    (hd : p.natDegree ≤ n) (he : ∀ j : ℕ, j ≤ n → ‖p.coeff j - c j‖ ≤ δ)
    (hz : ‖z‖ ≤ r) (hr : r < 1) :
    dist ((ofScalars ℂ c).partialSum (n+1) z) (p.eval z) ≤ δ * ∑' j : ℕ, r ^ j := by
  have hδ := (norm_nonneg _).trans (he 0 (Nat.zero_le _))
  have hr0 := (norm_nonneg _).trans hz
  rw [dist_comm, dist_eq_norm, eval_eq_sum_range' (Nat.lt_succ_of_le hd), partialSum,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), δ * r ^ j := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [ofScalars_apply_eq, smul_eq_mul, ← sub_mul, norm_mul, norm_pow]
      exact mul_le_mul (he j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
        (pow_le_pow_left₀ (norm_nonneg _) hz j) (pow_nonneg (norm_nonneg _) _) hδ
    _ = δ * ∑ j ∈ Finset.range (n+1), r ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ δ * ∑' j : ℕ, r ^ j := mul_le_mul_of_nonneg_left
      ((summable_geometric_of_lt_one hr0 hr).sum_le_tsum _ (fun j _ => pow_nonneg hr0 j)) hδ

/-- Uniformly vanishing coefficient errors preserve locally uniform convergence
of the polynomial sections on the open unit disk. -/
theorem sections_converge
    (hd : ∀ n : ℕ, (q n).natDegree ≤ n)
    (he : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n j : ℕ, j ≤ n → ‖(q n).coeff j - c j‖ ≤ ε n)
    (hg : ∀ R : ℝ, 1 < R → ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ‖c j‖ ≤ K * R ^ j) :
    TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) => (q n).eval z)
      (fun z : ℂ => ∑' j : ℕ, c j * z ^ j) atTop (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨ε, hε, hb⟩ := he
  have hrad := sections_radius_iff.mp hg
  have hp := (ofScalars ℂ c).hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun δ hδ x hx => ?_
  rw [Metric.mem_ball, dist_zero_right] at hx
  obtain ⟨r, hxr, hr⟩ := exists_between (show ‖x‖₊ < 1 from NNReal.coe_lt_one.mp hx)
  have hx' : x ∈ Metric.ball (0 : ℂ) (r : ℝ) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hxr
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hx'), ?_⟩
  have hu := hp.tendstoUniformlyOn ((ENNReal.coe_lt_one_iff.mpr hr).trans_le hrad)
  have ht := (tendsto_add_atTop_nat 1).eventually
    ((Metric.tendstoUniformlyOn_iff.mp hu) _ (half_pos hδ))
  have he' := hε.mul_const (∑' j : ℕ, (r : ℝ) ^ j)
  rw [zero_mul] at he'
  filter_upwards [ht, he'.eventually_lt_const (half_pos hδ)] with n hn hn'
  intro z hz
  have htail := hn z hz
  simp only [zero_add, FormalMultilinearSeries.sum, ofScalars_apply_eq, smul_eq_mul] at htail
  rw [Metric.mem_ball, dist_zero_right] at hz
  have herr := (section_row_error (hd n) (hb n) hz.le (NNReal.coe_lt_one.mpr hr)).trans_lt hn'
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add htail herr).trans_eq (add_halves δ))

end EulerSections
