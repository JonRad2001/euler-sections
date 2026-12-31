module

public import NumberFieldTest
public import LimsupStep
public import BoundedTests

/-!
# Holomorphic continuation and sparse zeros of finite Euler sections

A germ on the disk extends to the whole unit disk exactly when its
coefficients admit a geometric bound at every base greater than one.
For polynomial approximations with vanishing uniform row errors, this
is equivalent to sublinear zero counts on each fixed test set.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology

namespace EulerSections

open Mobius

/-- Agreement near the disk center suffices by the identity theorem on
the initial half-plane. No condition on the zeros is imposed. -/
theorem continuation_iff_disk_germ {a : ℝ} {F : ℂ → ℂ}
    (ha : 1 < a) (hF : DifferentiableOn ℂ F {s : ℂ | 1 < s.re}) :
    (∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → H s = F s) ↔
    (∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) ∧
      ∀ᶠ z : ℂ in 𝓝 0, f z = F ((a : ℂ) * (1 + z) / (1 - z))) :=
  have ha₀ := zero_lt_one.trans ha
  have hcenter : (a : ℂ) ∈ {s : ℂ | 1 < s.re} := ha
  ⟨fun ⟨H, hH, hagree⟩ =>
    have ht : Tendsto (toHalf a) (𝓝 0) (𝓝 (a : ℂ)) := by
      simpa only [toHalf_zero] using (toHalf_analytic a (z := 0) (by simp)).continuousAt.tendsto
    ⟨H ∘ toHalf a, (hH.analyticOnNhd (half_open 0)).comp
      (fun _ hz => toHalf_analytic a (mem_ball_zero_iff.mp hz))
      (fun _ hz => toHalf_pos ha₀ (mem_ball_zero_iff.mp hz)),
      (ht.eventually ((half_open 1).eventually_mem hcenter)).mono fun _ h => hagree _ h⟩,
   fun ⟨f, hf, hgerm⟩ =>
    have h₀ : AnalyticOnNhd ℂ (f ∘ toDisk a) {s : ℂ | 0 < s.re} :=
      hf.comp (fun _ hs => toDisk_analytic ha₀ hs)
        (fun _ hs => mem_ball_zero_iff.mpr (toDisk_lt_one ha₀ hs))
    have h₁ : AnalyticOnNhd ℂ (f ∘ toDisk a) {s : ℂ | 1 < s.re} :=
      fun s hs => h₀ s (zero_lt_one.trans (show 1 < s.re from hs))
    have ht : Tendsto (toDisk a) (𝓝 (a : ℂ)) (𝓝 0) := by
      simpa only [toDisk_center] using
        (toDisk_analytic ha₀ (s := (a : ℂ)) ha₀).continuousAt.tendsto
    have he : (f ∘ toDisk a) =ᶠ[𝓝 (a : ℂ)] F :=
      ((ht.eventually hgerm).and ((half_open 1).eventually_mem hcenter)).mono fun s hs =>
        hs.1.trans (congrArg F (toHalf_toDisk ha₀ (zero_lt_one.trans (show 1 < s.re from hs.2))))
    have hconv : Convex ℝ {s : ℂ | 1 < s.re} :=
      convex_halfSpace_gt (.mk Complex.add_re Complex.smul_re) _
    have hfull := h₁.eqOn_of_preconnected_of_eventuallyEq
      (hF.analyticOnNhd (half_open 1)) hconv.isPreconnected hcenter he
    ⟨f ∘ toDisk a, h₀.differentiableOn, fun _ hs => hfull hs⟩⟩

/-- The coefficient criterion for continuation uses only the local expansion. -/
theorem continuation_iff_growth {a : ℝ} {F : ℂ → ℂ} {c : ℕ → ℂ}
    (ha : 1 < a) (hF : DifferentiableOn ℂ F {s : ℂ | 1 < s.re})
    (hseries : ∀ᶠ z : ℂ in 𝓝 0,
      HasSum (fun j : ℕ => c j * z ^ j) (F ((a : ℂ) * (1 + z) / (1 - z)))) :
    (∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → H s = F s) ↔
    (∀ R : ℝ, 1 < R → ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ‖c j‖ ≤ K * R ^ j) :=
  (continuation_iff_disk_germ ha hF).trans
    ⟨fun ⟨f, hf, heq⟩ =>
      have hlocal : ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun j : ℕ => c j * z ^ j) (f z) :=
        (hseries.and heq).mono fun _ hz => hz.2.symm ▸ hz.1
      (sections_of_germ hf hlocal).1,
     fun hg => ⟨_, (sections_holomorphic hg).1, hseries.mono fun _ h => h.tsum_eq⟩⟩

/-- Continuation bounds the number of zeros on each test set. In the
reverse direction, a vanishing fraction already forces the growth bound. -/
theorem continuation_iff_sparse {a : ℝ} {F : ℂ → ℂ} {q : ℕ → ℂ[X]} {c : ℕ → ℂ}
    (ha : 1 < a) (hF : DifferentiableOn ℂ F {s : ℂ | 1 < s.re})
    (hc : c 0 ≠ 0) (hd : ∀ n : ℕ, (q n).natDegree ≤ n)
    (he : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n j : ℕ, j ≤ n → ‖(q n).coeff j - c j‖ ≤ ε n)
    (hexp : ∃ B K : ℝ, 1 < B ∧ 0 < K ∧ ∀ j : ℕ, ‖c j‖ ≤ K * B ^ j)
    (hseries : ∀ᶠ z : ℂ in 𝓝 0,
      HasSum (fun j : ℕ => c j * z ^ j) (F ((a : ℂ) * (1 + z) / (1 - z)))) :
    (∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → H s = F s) ↔
    (∀ k : ℕ, 2 ≤ k →
      Tendsto (fun n : ℕ => (testCount a k (q n) : ℝ) / (n : ℝ)) atTop (𝓝 0)) :=
  (continuation_iff_growth ha hF hseries).trans
    ⟨fun hg => sparse_of_bounded_tests (bounded_tests_of_growth a hc hd he hg),
      growth_of_sparse_tests ((half_lt_self zero_lt_one).trans ha) hc hd he hexp⟩

variable {ι : Type*} {Q : ι → ℕ} {b : ι → ℂ}

/-- Uniqueness of the Euler product identifies the initial values. -/
theorem product_continuation_iff {F : ℂ → ℂ}
    (hp : ∀ s : ℂ, 1 < s.re → HasProd (fun i => (1 - b i * (Q i : ℂ) ^ (-s))⁻¹) (F s)) :
    (∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → HasProd (fun i => (1 - b i * (Q i : ℂ) ^ (-s))⁻¹) (H s)) ↔
    (∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → H s = F s) :=
  ⟨fun ⟨H, hH, hprod⟩ => ⟨H, hH, fun s hs => (hprod s hs).unique (hp s hs)⟩,
   fun ⟨H, hH, heq⟩ => ⟨H, hH, fun s hs => (heq s hs).symm ▸ hp s hs⟩⟩

/-- For general Euler factors, add the coefficient error of the given
polynomials to the error from truncating the Euler product. -/
theorem euler_continuation_iff_sparse_of_approx {d : ℕ} {q : ℕ → ℂ[X]}
    (hQ : ∀ i, 1 < Q i) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hw : ∀ r : ℝ, 1 < r → Summable (fun i => (Q i : ℝ) ^ (-r))) (hd : 0 < d)
    (hdq : ∀ n : ℕ, (q n).natDegree ≤ n)
    (heq : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n j : ℕ, j ≤ n →
        ‖(q n).coeff j - (eulerSection Q b hQ (square_summable hw) d n).coeff j‖ ≤ ε n) :
    (∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → HasProd (fun i => (1 - b i * (Q i : ℂ) ^ (-s))⁻¹) (H s)) ↔
    (∀ k : ℕ, 2 ≤ k → Tendsto
      (fun n : ℕ => (testCount (4 * (d : ℝ) + 4) k (q n) : ℝ) / (n : ℝ)) atTop (𝓝 0)) :=
  (euler_exists hQ hb hw).elim fun F hF =>
  let a := 4 * (d : ℝ) + 4
  let f := fun z => F (toHalf a z)
  have hsum := square_summable hw
  have ha : 1 < a :=
    (Nat.one_lt_ofNat : (1 : ℝ) < 4).trans_le
      (le_add_of_nonneg_left (mul_nonneg zero_lt_four.le (Nat.cast_nonneg d)))
  have hc : tc f 0 ≠ 0 := fun h =>
    hF.2.2 (a : ℂ) ha ((congrArg F (toHalf_zero a)).symm.trans ((tc_zero f).symm.trans h))
  have hf := euler_disk_diff d hF.1
  have he := taylorSection_approx (u := fun n z => finiteEuler Q b hQ hsum d n (toHalf a z)) hf
    (fun n => euler_disk_diff d (finiteEuler_diff (hQ := hQ) (hsum := hsum) (d := d) (n := n) hb))
    (finite_euler_disk_tail hd hQ hb hsum hF.2.1 hF.1)
  (product_continuation_iff (F := F) hF.2.1).trans
    (continuation_iff_sparse ha hF.1 hc hdq
      (section_errors_add (p := eulerSection Q b hQ hsum d) heq he) (tc_bound hf) (tc_hasSum hf))

variable {K : Type*} [Field K] [NumberField K]

/-- Over a number field, uniform coefficient errors tending to zero
within the rows preserve the continuation criterion. -/
theorem continuation_iff_sparse_sections_of_approx
    (S : Finset (Place K)) (b : Away S → ℂ) (hb : ∀ i, ‖b i‖ ≤ 1)
    {d : ℕ} (hd : 0 < d) {q : ℕ → ℂ[X]}
    (hdq : ∀ n : ℕ, (q n).natDegree ≤ n)
    (heq : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n j : ℕ, j ≤ n →
        ‖(q n).coeff j - (eulerSection (residueSize S) b (ideal_size S)
          (square_summable (ideal_weights S)) d n).coeff j‖ ≤ ε n) :
    (∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → HasProd (fun i => (1 - b i * (residueSize S i : ℂ) ^ (-s))⁻¹) (H s)) ↔
    (∀ k : ℕ, 2 ≤ k → Tendsto
      (fun n : ℕ => (testCount (4 * (d : ℝ) + 4) k (q n) : ℝ) / (n : ℝ)) atTop (𝓝 0)) :=
  euler_continuation_iff_sparse_of_approx (ideal_size S) hb (ideal_weights S) hd hdq heq

/-- The Euler product outside a finite set extends holomorphically to
the right half-plane exactly when the number of zeros, with multiplicity,
in each fixed test set is sublinear in the section index. -/
theorem continuation_iff_sparse_sections
    (S : Finset (Place K)) (b : Away S → ℂ) (hb : ∀ i, ‖b i‖ ≤ 1) {d : ℕ} (hd : 0 < d) :
    (∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → HasProd (fun i => (1 - b i * (residueSize S i : ℂ) ^ (-s))⁻¹) (H s)) ↔
    (∀ k : ℕ, 2 ≤ k → Tendsto
      (fun n : ℕ => (testCount (4 * (d : ℝ) + 4) k
        (eulerSection (residueSize S) b (ideal_size S)
          (square_summable (ideal_weights S)) d n) : ℝ) / (n : ℝ)) atTop (𝓝 0)) :=
  continuation_iff_sparse_sections_of_approx S b hb hd
    (q := eulerSection (residueSize S) b (ideal_size S) (square_summable (ideal_weights S)) d)
    (fun n => natDegree_taylorSection n _)
    ⟨fun _ => 0, tendsto_const_nhds, fun _ _ _ => by simp⟩

end EulerSections
