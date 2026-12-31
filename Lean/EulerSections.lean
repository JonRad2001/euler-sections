module

public import EulerSections.PolynomialTest
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A single integer test for all sufficiently late polynomials

Choose the integer only after fixing the uniform disk and separation
constants. Repeated roots are counted separately throughout.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology

namespace EulerSections

/-- Count the zeros with multiplicity in a fixed disk away from the test curve. -/
def testCount (a : ℝ) (k : ℕ) (q : ℂ[X]) : ℕ :=
  (q.roots.filter fun z => ‖z‖ ≤ 1 - 1 / (k : ℝ) ∧ 1 / (k : ℝ) ≤ |Moments.g a z|).card

theorem fixed_threshold {u ρ M : ℝ} (hu : 1 < u) (hρ : 0 < ρ) (hM : 0 < M) :
    ∃ k : ℕ, 2 ≤ k ∧ 1 / u ≤ 1 - 1 / (k : ℝ) ∧ 1 / (k : ℝ) ≤ ρ / (2 * M ^ 2) := by
  have hd : 0 < 1 - 1 / u := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hu)).mpr hu)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt
    (lt_min hd (by positivity : 0 < ρ / (2 * M ^ 2)))
  have ht : 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (ht.trans_lt hm)
  exact ⟨m + 2, Nat.le_add_left _ _, by linarith only [h₁], h₂.le⟩

/-- The lower proportion and a witness both survive enlargement to the
region of a single integer test. -/
theorem ZerosDetected.integer_test {a ρ u M : ℝ} {k : ℕ} {q : ℂ[X]}
    (h : ZerosDetected a ρ u M q) (hd : 1 / u ≤ 1 - 1 / (k : ℝ))
    (hs : 1 / (k : ℝ) ≤ ρ / (2 * M ^ 2)) :
    density a ρ M ≤ (testCount a k q : ℝ) / q.natDegree ∧
      ∃ z : ℂ, q.eval z = 0 ∧ ‖z‖ ≤ 1 - 1 / (k : ℝ) ∧ 1 / (k : ℝ) ≤ |Moments.g a z| := by
  obtain ⟨_, hp, z, hz, hz₁, hz₂⟩ := h
  refine ⟨hp.trans ?_, z, hz, hz₁.trans hd, hs.trans hz₂⟩
  rw [zeroCount, testCount, count_occurrences, count_occurrences]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_mono ?_)) (Nat.cast_nonneg _)
  intro i hi
  obtain ⟨hi₀, hi₁, hi₂⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi₀, hi₁.trans hd, hs.trans hi₂⟩

/-- One integer test detects a positive fraction along the entire filter.
The same `k` and `δ` work for all sufficiently late polynomials. -/
theorem eventually_fixed_test {κ : Type*} {l : Filter κ} {q : κ → ℂ[X]} {a ρ c : ℝ}
    (ha : 1 / 2 < a) (hρ : 1 < ρ) (hc : 0 < c)
    (hd : Tendsto (fun n => (q n).natDegree) l atTop)
    (h0 : Tendsto (fun n => ‖(q n).coeff 0‖) l (𝓝 c))
    (hb : ∀ R : ℝ, ρ < R → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n in l, ∀ j : ℕ, ‖(q n).coeff j‖ ≤ K * R ^ j)
    (ht : Tendsto (fun n => ‖(q n).leadingCoeff‖ ^ (1 / ((q n).natDegree : ℝ))) l (𝓝 ρ)) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in l,
      δ ≤ (testCount a k (q n) : ℝ) / (q n).natDegree ∧
      ∃ z : ℂ, (q n).eval z = 0 ∧ ‖z‖ ≤ 1 - 1 / (k : ℝ) ∧
        1 / (k : ℝ) ≤ |Moments.g a z| := by
  obtain ⟨u, hu, hur⟩ := exists_between hρ
  obtain ⟨L, _, h⟩ := eventually_unscaled_zeros ha hu hur hc hd h0 hb ht
  have hr := zero_lt_one.trans hρ
  have hM : 1 < radiusBound ρ L 2 := hρ.trans_le (le_max_left _ _)
  obtain ⟨k, hk, h₁, h₂⟩ := fixed_threshold hu hr (zero_lt_one.trans hM)
  refine ⟨k, hk, density a ρ (radiusBound ρ L 2), ?_, h.mono fun _ hn => hn.integer_test h₁ h₂⟩
  have hp := Moments.K_pos ha hM.le
  unfold density
  positivity

end EulerSections
