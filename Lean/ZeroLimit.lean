module

public import EulerSections.MomentObstruction
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp

/-!
# Zeros of locally uniform limits on the unit disk

An isolated zero of the limit forces a zero of every sufficiently late
polynomial in each prescribed neighborhood. We use the maximum modulus
principle for the reciprocal on a small disk. No multiplicity count is needed.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology

namespace EulerSections
namespace ZeroLimit

/-- On a compact set avoiding the zeros of the limit, all sufficiently late
functions have a common positive lower bound in modulus. -/
theorem compact_lower_bound {U K : Set ℂ} {F : ℂ → ℂ} {p : ℕ → ℂ → ℂ}
    (hF : ContinuousOn F U) (hlim : TendstoLocallyUniformlyOn p F atTop U)
    (hK : IsCompact K) (hsub : K ⊆ U) (hne : ∀ w ∈ K, F w ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, ∀ w ∈ K, b ≤ ‖p n w‖ := by
  have hpos : ∀ w ∈ K, 0 < ‖F w‖ := fun w hw => norm_pos_iff.mpr (hne w hw)
  obtain ⟨b, hb, hlow⟩ := hK.exists_forall_le' (hF.mono hsub).norm hpos
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (hlim.mono hsub)
  have hc := Metric.tendstoUniformlyOn_iff.mp hu (b / 2) (half_pos hb)
  refine ⟨b / 2, half_pos hb, hc.mono ?_⟩
  intro n hn w hw
  have he : b ≤ ‖p n w‖ + b / 2 :=
    (hlow w hw).trans (norm_le_norm_add_const_of_dist_le (hn w hw).le)
  exact (sub_half b).symm.trans_le (sub_le_iff_le_add.mpr he)

/-- A polynomial without zeros on a closed disk inherits a positive boundary
lower bound at the center, by the maximum principle for its reciprocal. -/
theorem center_bound {p : ℂ[X]} {z : ℂ} {r b : ℝ} (hr : 0 < r)
    (hp : ∀ w ∈ Metric.closedBall z r, p.eval w ≠ 0)
    (hb : 0 < b) (hbd : ∀ w ∈ Metric.sphere z r, b ≤ ‖p.eval w‖) :
    b ≤ ‖p.eval z‖ := by
  have hd : DifferentiableOn ℂ (fun w => p.eval w) (closure (Metric.ball z r)) :=
    p.differentiableOn
  have hi : DiffContOnCl ℂ (fun w => (p.eval w)⁻¹) (Metric.ball z r) :=
    (hd.inv (fun w hw => hp w (Metric.closure_ball_subset_closedBall hw))).diffContOnCl
  have hbound (w : ℂ) (hw : w ∈ frontier (Metric.ball z r)) :
      ‖(p.eval w)⁻¹‖ ≤ b⁻¹ :=
    (norm_inv (p.eval w)).trans_le (inv_anti₀ hb (hbd w (Metric.frontier_ball_subset_sphere hw)))
  have hcenter : ‖(p.eval z)⁻¹‖ ≤ b⁻¹ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hi
      hbound (subset_closure (Metric.mem_ball_self hr))
  have hpos : 0 < ‖p.eval z‖ := norm_pos_iff.mpr (hp z (Metric.mem_closedBall_self hr.le))
  exact (inv_le_inv₀ hpos hb).mp ((norm_inv (p.eval z)).symm.trans_le hcenter)

/-- If the analytic limit is nonzero at the origin, each neighborhood of any
of its zeros in the unit disk contains a zero of every sufficiently late polynomial. -/
theorem eventually_has_zero {q : ℕ → ℂ[X]} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) 1)) (h0 : F 0 ≠ 0)
    (hlim : TendstoLocallyUniformlyOn (fun (n : ℕ) (w : ℂ) => (q n).eval w)
      F atTop (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hz0 : F z = 0) {P : ℂ → Prop} (hP : ∀ᶠ w in 𝓝 z, P w) :
    ∀ᶠ n in atTop, ∃ w, P w ∧ (q n).eval w = 0 := by
  have hacc : ¬ (∃ᶠ w in 𝓝[≠] z, F w = 0) := fun h =>
    h0 (hF.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hz h (Metric.mem_ball_self zero_lt_one))
  have hunit : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball (0 : ℂ) 1 := Metric.isOpen_ball.mem_nhds hz
  obtain ⟨r, hr, hloc⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hP.and (hunit.and (eventually_nhdsWithin_iff.mp (not_frequently.mp hacc))))
  have hsub : Metric.sphere z r ⊆ Metric.ball (0 : ℂ) 1 :=
    fun _ hw => (hloc (Metric.sphere_subset_closedBall hw)).2.1
  have hne : ∀ w ∈ Metric.sphere z r, F w ≠ 0 := fun _ hw =>
    (hloc (Metric.sphere_subset_closedBall hw)).2.2 (Metric.ne_of_mem_sphere hw hr.ne')
  obtain ⟨b, hb, hboundary⟩ :=
    compact_lower_bound hF.continuousOn hlim (isCompact_sphere z r) hsub hne
  have ht : Tendsto (fun n => ‖(q n).eval z‖) atTop (𝓝 0) := by
    simpa only [hz0, norm_zero] using (hlim.tendsto_at hz).norm
  refine (hboundary.and (ht.eventually (gt_mem_nhds hb))).mono ?_
  intro n hn
  by_contra h
  have hp : ∀ w ∈ Metric.closedBall z r, (q n).eval w ≠ 0 :=
    fun w hw hw0 => h ⟨w, (hloc hw).1, hw0⟩
  exact hn.2.not_ge (center_bound hr hp hb hn.1)

end ZeroLimit

/-- Eventual nonvanishing on each fixed test set is equivalent to all zeros
of the analytic limit in the open unit disk lying on the test curve.
The range of `a` is part of the shared criterion. This step only uses continuity of `g`. -/
theorem tests_iff_zeros {q : ℕ → ℂ[X]} {a : ℝ} {F : ℂ → ℂ}
    (_ha : 1 / 2 < a) (hF : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) 1))
    (h0 : F 0 ≠ 0)
    (hlim : TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) => (q n).eval z)
      F atTop (Metric.ball (0 : ℂ) 1)) :
    (∀ k : ℕ, 2 ≤ k → ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ 1 - 1 / (k : ℝ) →
      1 / (k : ℝ) ≤ |Moments.g a z| → (q n).eval z ≠ 0) ↔
    (∀ z : ℂ, ‖z‖ < 1 → F z = 0 → Moments.g a z = 0) := by
  have hcont : Continuous fun w : ℂ => |Moments.g a w| := by
    unfold Moments.g
    fun_prop
  constructor
  · intro hpass z hz hz0
    by_contra hg
    have ht := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    obtain ⟨k, hk, hzn, hzg⟩ := ((eventually_ge_atTop (2 : ℕ)).and
      ((ht.eventually (gt_mem_nhds (sub_pos.mpr hz))).and
        (ht.eventually (gt_mem_nhds (abs_pos.mpr hg))))).exists
    have hz' : ‖z‖ < 1 - 1 / (k : ℝ) := lt_sub_comm.mp hzn
    have hn : ∀ᶠ w in 𝓝 z, ‖w‖ ≤ 1 - 1 / (k : ℝ) :=
      (continuous_norm.tendsto z).eventually (ge_mem_nhds hz')
    have hs : ∀ᶠ w in 𝓝 z, 1 / (k : ℝ) ≤ |Moments.g a w| :=
      (hcont.tendsto z).eventually (le_mem_nhds hzg)
    have hroots :=
      ZeroLimit.eventually_has_zero hF h0 hlim (mem_ball_zero_iff.mpr hz) hz0 (hn.and hs)
    obtain ⟨n, hu, w, ⟨hw1, hw2⟩, hw⟩ := ((hpass k hk).and hroots).exists
    exact hu w hw1 hw2 hw
  · intro hzeros k hk
    have hk0 : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hk
    have hpos : 0 < 1 / (k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hk0)
    let K := Metric.closedBall (0 : ℂ) (1 - 1 / (k : ℝ)) ∩
      {z : ℂ | 1 / (k : ℝ) ≤ |Moments.g a z|}
    have hK : IsCompact K :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hcont)
    have hsub : K ⊆ Metric.ball (0 : ℂ) 1 := fun z hz =>
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans_lt (sub_lt_self _ hpos))
    have hne (z : ℂ) (hz : z ∈ K) : F z ≠ 0 := by
      intro hzero
      have hcrit := hzeros z (mem_ball_zero_iff.mp (hsub hz)) hzero
      have hs : 1 / (k : ℝ) ≤ |Moments.g a z| := hz.2
      rw [hcrit, abs_zero] at hs
      exact hpos.not_ge hs
    obtain ⟨b, hb, hb'⟩ := ZeroLimit.compact_lower_bound hF.continuousOn hlim hK hsub hne
    exact hb'.mono fun n hn z hz hg =>
      norm_pos_iff.mp (hb.trans_le (hn z ⟨mem_closedBall_zero_iff.mpr hz, hg⟩))

end EulerSections
