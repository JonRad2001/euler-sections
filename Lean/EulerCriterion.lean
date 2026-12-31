module

public import AnalyticTest
public import SectionApprox
public import EulerTail
public import MobiusBridge

/-!
# A finite Euler product criterion for continuation and zero location

The truncation at index `n` uses only the Euler factors up to the norm
cutoff and the first `n + 1` Taylor coefficients of their product in the
disk coordinate. On the closed disk of radius `1 / 3`, the relative Euler
tail bound becomes a uniform absolute bound. Cauchy's estimate then
allows an additional coefficient error tending to zero uniformly per row.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology

namespace EulerSections

variable {ι : Type*}

/-- The Taylor section of the finite Euler product in the disk coordinate,
with center `4 * d + 4` and cutoff `2 ^ ⌈n / d⌉` for positive `d`. -/
def eulerSection (Q : ι → ℕ) (b : ι → ℂ) (hQ : ∀ i, 1 < Q i)
    (hsum : Summable (fun i => (1 : ℝ) / (Q i : ℝ) ^ 2)) (d n : ℕ) : ℂ[X] :=
  taylorSection n (fun z => finiteEuler Q b hQ hsum d n (Mobius.toHalf (4 * (d : ℝ) + 4) z))

variable {Q : ι → ℕ} {b : ι → ℂ} {d : ℕ} {F : ℂ → ℂ}

/-- The whole Cauchy disk lies in the range of the Euler tail estimate. -/
theorem euler_disk_bound (d : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    2 * (d : ℝ) + 2 ≤ (Mobius.toHalf (4 * (d : ℝ) + 4) z).re :=
  calc
    _ = (4 * (d : ℝ) + 4) / 2 := by ring
    _ ≤ _ := mobius_re_ge_half
      (add_nonneg (mul_nonneg zero_lt_four.le (Nat.cast_nonneg d)) zero_lt_four.le) hz

theorem euler_center_bound (d : ℕ) :
    2 * (d : ℝ) + 2 ≤ 4 * (d : ℝ) + 4 :=
  (euler_disk_bound d (z := 0)
    (norm_zero.trans_le (one_div_pos.mpr zero_lt_three).le)).trans_eq
      (congrArg Complex.re (Mobius.toHalf_zero (4 * (d : ℝ) + 4)))

/-- The order-zero truncation is one. If the limiting value vanished,
the relative estimate at this order would give a contradiction. -/
theorem finite_euler_center_ne_zero (hd : 0 < d) (hQ : ∀ i, 1 < Q i)
    (hb : ∀ i, ‖b i‖ ≤ 1) (hsum : Summable (fun i => (1 : ℝ) / (Q i : ℝ) ^ 2))
    (hp : ∀ s : ℂ, 1 < s.re → HasProd (fun i => (1 - b i * (Q i : ℂ) ^ (-s))⁻¹) (F s)) :
    F ((4 * (d : ℝ) + 4 : ℝ) : ℂ) ≠ 0 :=
  fun h => (finiteEuler_tail hd hQ hb hsum hp).elim fun _ hC =>
    zero_lt_one.not_ge (show (1 : ℝ) ≤ 0 by
      simpa only [finiteEuler_zero hd, h, sub_zero, norm_one, norm_zero, mul_zero, zero_mul] using
        hC.2 0 ((4 * (d : ℝ) + 4 : ℝ) : ℂ) (euler_center_bound d))

/-- The same change of variables applies to the full product and each truncation. -/
theorem euler_disk_diff (d : ℕ) (hF : DifferentiableOn ℂ F {s : ℂ | 1 < s.re}) :
    DifferentiableOn ℂ (fun z => F (Mobius.toHalf (4 * (d : ℝ) + 4) z))
      (Metric.closedBall 0 (1 / 3 : ℝ)) :=
  fun z hz =>
    have hn := mem_closedBall_zero_iff.mp hz
    have hr : 1 < 2 * (d : ℝ) + 2 :=
      one_lt_two.trans_le (le_add_of_nonneg_left (mul_nonneg zero_lt_two.le (Nat.cast_nonneg d)))
    have hu : ‖z‖ < 1 := hn.trans_lt ((div_lt_one₀ zero_lt_three).mpr Nat.one_lt_ofNat)
    have hm := Mobius.toHalf_analytic (4 * (d : ℝ) + 4) hu
    ((hF.analyticOnNhd (Mobius.half_open 1) _ (hr.trans_le (euler_disk_bound d hn))).comp
      hm).differentiableAt.differentiableWithinAt

/-- Compactness bounds the full product uniformly, independently of the cutoff. -/
theorem finite_euler_disk_tail (hd : 0 < d) (hQ : ∀ i, 1 < Q i)
    (hb : ∀ i, ‖b i‖ ≤ 1) (hsum : Summable (fun i => (1 : ℝ) / (Q i : ℝ) ^ 2))
    (hp : ∀ s : ℂ, 1 < s.re → HasProd (fun i => (1 - b i * (Q i : ℂ) ^ (-s))⁻¹) (F s))
    (hF : DifferentiableOn ℂ F {s : ℂ | 1 < s.re}) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 3 →
      ‖finiteEuler Q b hQ hsum d n (Mobius.toHalf (4 * (d : ℝ) + 4) z) -
        F (Mobius.toHalf (4 * (d : ℝ) + 4) z)‖ ≤ C * (1 / 4 : ℝ) ^ n :=
  (finiteEuler_tail hd hQ hb hsum hp).elim fun C hC =>
  ((isCompact_closedBall (0 : ℂ) (1 / 3)).exists_bound_of_continuousOn
    (euler_disk_diff d hF).continuousOn).elim fun M hM =>
  ⟨C * max 1 M, mul_pos hC.1 (zero_lt_one.trans_le (le_max_left _ _)),
    fun n z hz =>
      (hC.2 n (Mobius.toHalf (4 * (d : ℝ) + 4) z)
        (euler_disk_bound d hz)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            ((hM z (mem_closedBall_zero_iff.mpr hz)).trans (le_max_right _ _)) hC.1.le)
          (pow_nonneg (one_div_pos.mpr zero_lt_four).le n))⟩

/-- Add an independent perturbation to a uniform row error. -/
theorem section_errors_add {q p : ℕ → ℂ[X]} {c : ℕ → ℂ}
    (hq : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n j : ℕ, j ≤ n → ‖(q n).coeff j - (p n).coeff j‖ ≤ ε n)
    (hp : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ n j : ℕ, j ≤ n → ‖(p n).coeff j - c j‖ ≤ δ n) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ n j : ℕ, j ≤ n → ‖(q n).coeff j - c j‖ ≤ e n :=
  hq.elim fun ε he => hp.elim fun δ hd =>
  ⟨fun n => ε n + δ n, by simpa only [add_zero] using he.1.add hd.1,
    fun n j hj =>
      (norm_sub_le_norm_sub_add_norm_sub ((q n).coeff j) ((p n).coeff j) (c j)).trans
        (add_le_add (he.2 n j hj) (hd.2 n j hj))⟩

/-- The finite Euler criterion is stable under coefficient perturbations
that tend to zero uniformly within each row. -/
theorem finite_euler_criterion_of_approx {q : ℕ → ℂ[X]}
    (hd : 0 < d) (hQ : ∀ i, 1 < Q i)
    (hb : ∀ i, ‖b i‖ ≤ 1) (hsum : Summable (fun i => (1 : ℝ) / (Q i : ℝ) ^ 2))
    (hp : ∀ s : ℂ, 1 < s.re → HasProd (fun i => (1 - b i * (Q i : ℂ) ^ (-s))⁻¹) (F s))
    (hF : DifferentiableOn ℂ F {s : ℂ | 1 < s.re})
    (hdq : ∀ n : ℕ, (q n).natDegree ≤ n)
    (heq : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n j : ℕ, j ≤ n → ‖(q n).coeff j - (eulerSection Q b hQ hsum d n).coeff j‖ ≤ ε n) :
    (∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | 0 < s.re} ∧
      (∀ s : ℂ, 0 < s.re → H s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 < s.re → H s = F s)) ↔
    (∀ k : ℕ, 2 ≤ k → ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ 1 - 1 / (k : ℝ) →
      1 / (k : ℝ) ≤ |Moments.g (4 * (d : ℝ) + 4) z| → (q n).eval z ≠ 0) :=
  let a := 4 * (d : ℝ) + 4
  let f := fun z => F (Mobius.toHalf a z)
  let u := fun n z => finiteEuler Q b hQ hsum d n (Mobius.toHalf a z)
  have ha : 1 < a :=
    (Nat.one_lt_ofNat : (1 : ℝ) < 4).trans_le
      (le_add_of_nonneg_left (mul_nonneg zero_lt_four.le (Nat.cast_nonneg d)))
  have hf : DifferentiableOn ℂ f (Metric.closedBall 0 (1 / 3 : ℝ)) := euler_disk_diff d hF
  have hu : ∀ n : ℕ, DifferentiableOn ℂ (u n) (Metric.closedBall 0 (1 / 3 : ℝ)) :=
    fun n => euler_disk_diff d (finiteEuler_diff (hQ := hQ) (hsum := hsum) (d := d) (n := n) hb)
  have h0 : f 0 ≠ 0 := fun h =>
    finite_euler_center_ne_zero hd hQ hb hsum hp ((congrArg F (Mobius.toHalf_zero a)).symm.trans h)
  have hc : tc f 0 ≠ 0 := fun h => h0 ((tc_zero f).symm.trans h)
  have he := taylorSection_approx hf hu (finite_euler_disk_tail hd hQ hb hsum hp hF)
  continuation_iff_tests ha hF hc hdq
    (section_errors_add (p := eulerSection Q b hQ hsum d) heq he) (tc_bound hf) (tc_hasSum hf)

/-- The Euler product extends to the right half-plane with every zero
on the critical line if and only if each fixed test region eventually
contains no zero of the finite Euler sections. -/
theorem finite_euler_criterion (hd : 0 < d) (hQ : ∀ i, 1 < Q i)
    (hb : ∀ i, ‖b i‖ ≤ 1) (hsum : Summable (fun i => (1 : ℝ) / (Q i : ℝ) ^ 2))
    (hp : ∀ s : ℂ, 1 < s.re → HasProd (fun i => (1 - b i * (Q i : ℂ) ^ (-s))⁻¹) (F s))
    (hF : DifferentiableOn ℂ F {s : ℂ | 1 < s.re}) :
    (∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | 0 < s.re} ∧
      (∀ s : ℂ, 0 < s.re → H s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 < s.re → H s = F s)) ↔
    (∀ k : ℕ, 2 ≤ k → ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ 1 - 1 / (k : ℝ) →
      1 / (k : ℝ) ≤ |Moments.g (4 * (d : ℝ) + 4) z| →
        (eulerSection Q b hQ hsum d n).eval z ≠ 0) :=
  finite_euler_criterion_of_approx (q := eulerSection Q b hQ hsum d) hd hQ hb hsum hp hF
    (fun n => natDegree_taylorSection n _)
    ⟨fun _ => 0, tendsto_const_nhds, fun _ _ _ => by simp⟩

end EulerSections
