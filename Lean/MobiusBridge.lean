module

public import EulerSections.MomentObstruction
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Transporting a holomorphic germ to the right half-plane

We only assume holomorphy of the initial function on `Re s > 1`.
The inverse change of variables transports agreement near zero to agreement
near the real point `a`. The identity theorem then gives agreement on the
entire initial half-plane.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology

namespace EulerSections
namespace Mobius

def toHalf (a : ℝ) (z : ℂ) : ℂ := (a : ℂ) * (1 + z) / (1 - z)

def toDisk (a : ℝ) (s : ℂ) : ℂ := (s - (a : ℂ)) / (s + (a : ℂ))

variable {a : ℝ} {z s : ℂ}

theorem half_open (b : ℝ) : IsOpen {s : ℂ | b < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem toHalf_zero (a : ℝ) : toHalf a 0 = (a : ℂ) := by simp [toHalf]

theorem toDisk_center (a : ℝ) : toDisk a (a : ℂ) = 0 := by simp [toDisk]

theorem one_sub_ne (hz : ‖z‖ < 1) : 1 - z ≠ 0 :=
  sub_ne_zero.mpr fun h => hz.ne ((congrArg (fun w : ℂ => ‖w‖) h.symm).trans norm_one)

theorem denom_pos (hz : ‖z‖ < 1) : 0 < ‖1 - z‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr (one_sub_ne hz))

theorem add_ne (ha : 0 < a) (hs : 0 < s.re) : s + (a : ℂ) ≠ 0 :=
  fun h => (add_pos hs ha).ne' (congrArg Complex.re h)

theorem toHalf_analytic (a : ℝ) (hz : ‖z‖ < 1) : AnalyticAt ℂ (toHalf a) z :=
  have hi : AnalyticAt ℂ (id : ℂ → ℂ) z := analyticAt_id
  have ho : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z := analyticAt_const
  (analyticAt_const (v := (a : ℂ)) |>.mul (ho.add hi)).div (ho.sub hi) (one_sub_ne hz)

theorem toDisk_analytic (ha : 0 < a) (hs : 0 < s.re) : AnalyticAt ℂ (toDisk a) s :=
  have hi : AnalyticAt ℂ (id : ℂ → ℂ) s := analyticAt_id
  have hc : AnalyticAt ℂ (fun _ : ℂ => (a : ℂ)) s := analyticAt_const
  (hi.sub hc).div (hi.add hc) (add_ne ha hs)

theorem toHalf_re (a : ℝ) (z : ℂ) :
    (toHalf a z).re = a * (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 :=
  calc
    _ = (a * (1 + z.re) * (1 - z.re) + a * z.im * (-z.im)) / ‖1 - z‖ ^ 2 := by
      simp only [toHalf, Complex.div_re, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, zero_add, add_zero, sub_zero, zero_sub, Complex.normSq_eq_norm_sq, ← add_div]
    _ = a * (1 - (z.re * z.re + z.im * z.im)) / ‖1 - z‖ ^ 2 := by ring
    _ = _ := by rw [Complex.sq_norm z, Complex.normSq_apply]

theorem toHalf_pos (ha : 0 < a) (hz : ‖z‖ < 1) : 0 < (toHalf a z).re :=
  (div_pos (mul_pos ha (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg z)).mpr hz)))
    (denom_pos hz)).trans_eq (toHalf_re a z).symm

theorem critical_iff (a : ℝ) (hz : ‖z‖ < 1) :
    (toHalf a z).re = 1 / 2 ↔ Moments.g a z = 0 := by
  rw [toHalf_re, div_eq_div_iff (denom_pos hz).ne' two_ne_zero, one_mul,
    mul_comm _ (2 : ℝ), ← mul_assoc, Moments.g, sub_eq_zero]

theorem toDisk_lt_one (ha : 0 < a) (hs : 0 < s.re) : ‖toDisk a s‖ < 1 :=
  have hp := mul_pos zero_lt_two (mul_pos hs ha)
  have hsq : ‖s - (a : ℂ)‖ ^ 2 < ‖s + (a : ℂ)‖ ^ 2 := by
    simpa only [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_add,
      Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] using
      (sub_lt_self (Complex.normSq s + Complex.normSq (a : ℂ)) hp).trans
        (lt_add_of_pos_right _ hp)
  calc
    _ = ‖s - (a : ℂ)‖ / ‖s + (a : ℂ)‖ := norm_div _ _
    _ < 1 := (div_lt_one₀ (norm_pos_iff.mpr (add_ne ha hs))).mpr
      ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)

theorem toHalf_toDisk (ha : 0 < a) (hs : 0 < s.re) : toHalf a (toDisk a s) = s :=
  have he : toDisk a s * (s + (a : ℂ)) = s - (a : ℂ) := div_mul_cancel₀ _ (add_ne ha hs)
  (div_eq_iff (one_sub_ne (toDisk_lt_one ha hs))).mpr <|
    mul_right_cancel₀ (add_ne ha hs) <| calc
      (a : ℂ) * (1 + toDisk a s) * (s + a) =
          (a : ℂ) * (1 * (s + a) + (s - a)) := by rw [mul_assoc, add_mul, he]
      _ = s * (1 * (s + a) - (s - a)) := by ring
      _ = s * (1 - toDisk a s) * (s + a) := by rw [mul_assoc s, sub_mul, he]

end Mobius

open Mobius

variable {a : ℝ} {F : ℂ → ℂ}

/-- The initial holomorphic function gives an analytic germ at the disk center. -/
theorem analyticAt_mobius_zero (ha : 1 < a)
    (hF : DifferentiableOn ℂ F {s : ℂ | 1 < s.re}) :
    AnalyticAt ℂ (fun z : ℂ => F ((a : ℂ) * (1 + z) / (1 - z))) 0 :=
  (hF.analyticOnNhd (half_open 1) (a : ℂ) ha).comp_of_eq
    (toHalf_analytic a (z := 0) (by simp)) (toHalf_zero a)

/-- On the smaller disk used to estimate the omitted Euler factors, the
real part is at least half the center parameter. -/
theorem mobius_re_ge_half (ha : 0 ≤ a) {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    a / 2 ≤ ((a : ℂ) * (1 + z) / (1 - z)).re :=
  have hz' : ‖z‖ < 1 := hz.trans_lt (by norm_num)
  have hb : ‖1 - z‖ ≤ 1 + ‖z‖ := by simpa only [norm_one] using norm_sub_le (1 : ℂ) z
  have hn := add_nonneg zero_le_one (norm_nonneg z)
  have hsq := (sq_le_sq₀ (norm_nonneg _) hn).mpr hb
  have h : ‖1 - z‖ ^ 2 ≤ 2 * (1 - ‖z‖ ^ 2) := by
    nlinarith only [hsq, mul_nonneg (sub_nonneg.mpr hz) hn]
  calc
    _ ≤ a * (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 :=
      (div_le_div_iff₀ zero_lt_two (denom_pos hz')).mpr
        ((mul_le_mul_of_nonneg_left h ha).trans_eq (by ring))
    _ = _ := (toHalf_re a z).symm

/-- A disk germ with the prescribed zero set condition is equivalent to a
holomorphic continuation with all zeros on the critical line. -/
theorem continuation_iff_disk (ha : 1 < a)
    (hF : DifferentiableOn ℂ F {s : ℂ | 1 < s.re}) :
    (∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | 0 < s.re} ∧
      (∀ s : ℂ, 0 < s.re → H s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 < s.re → H s = F s)) ↔
    (∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) ∧
      (∀ z : ℂ, ‖z‖ < 1 → f z = 0 → Moments.g a z = 0) ∧
      (∀ᶠ z : ℂ in 𝓝 0, f z = F ((a : ℂ) * (1 + z) / (1 - z)))) :=
  have ha₀ := zero_lt_one.trans ha
  have hcenter : (a : ℂ) ∈ {s : ℂ | 1 < s.re} := ha
  ⟨fun ⟨H, hH, hzero, hagree⟩ =>
    have ht : Tendsto (toHalf a) (𝓝 0) (𝓝 (a : ℂ)) := by
      simpa only [toHalf_zero] using (toHalf_analytic a (z := 0) (by simp)).continuousAt.tendsto
    ⟨H ∘ toHalf a,
      fun z hz =>
        have hn := mem_ball_zero_iff.mp hz
        (hH.analyticOnNhd (half_open 0) _ (toHalf_pos ha₀ hn)).comp (toHalf_analytic a hn),
      fun z hz h => (critical_iff a hz).mp (hzero _ (toHalf_pos ha₀ hz) h),
      (ht.eventually ((half_open 1).eventually_mem hcenter)).mono fun _ h => hagree _ h⟩,
   fun ⟨f, hf, hzero, hgerm⟩ =>
    have h₀ : AnalyticOnNhd ℂ (f ∘ toDisk a) {s : ℂ | 0 < s.re} :=
      fun s hs => (hf _ (mem_ball_zero_iff.mpr (toDisk_lt_one ha₀ hs))).comp
        (toDisk_analytic ha₀ hs)
    have h₁ : AnalyticOnNhd ℂ (f ∘ toDisk a) {s : ℂ | 1 < s.re} :=
      fun s hs => h₀ s (zero_lt_one.trans (show 1 < s.re from hs))
    have ht : Tendsto (toDisk a) (𝓝 (a : ℂ)) (𝓝 0) := by
      simpa only [toDisk_center] using
        (toDisk_analytic ha₀ (s := (a : ℂ)) ha₀).continuousAt.tendsto
    have he : (f ∘ toDisk a) =ᶠ[𝓝 (a : ℂ)] F :=
      ((ht.eventually hgerm).and ((half_open 0).eventually_mem
        (show (a : ℂ) ∈ {s : ℂ | 0 < s.re} from ha₀))).mono fun _ hs =>
        hs.1.trans (congrArg F (toHalf_toDisk ha₀ hs.2))
    have hfull := h₁.eqOn_of_preconnected_of_eventuallyEq
      (hF.analyticOnNhd (half_open 1)) (convex_halfSpace_re_gt 1).isPreconnected hcenter he
    ⟨f ∘ toDisk a, h₀.differentiableOn,
      fun s hs h =>
        have hn := toDisk_lt_one ha₀ hs
        (congrArg Complex.re (toHalf_toDisk ha₀ hs)).symm.trans
          ((critical_iff a hn).mpr (hzero _ hn h)),
      fun _ hs => hfull hs⟩⟩

end EulerSections
