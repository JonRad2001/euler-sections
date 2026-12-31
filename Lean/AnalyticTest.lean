module

public import LimsupStep
public import SectionSeries
public import ZeroLimit
public import MobiusBridge

/-!
# Continuation and the fixed polynomial tests

A local expansion of the transformed function and uniform coefficient
errors in each row are the analytic inputs. The polynomials may have
degree strictly below the row index.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology

namespace EulerSections

/-- Continuation to the right half-plane with all zeros on the critical
line is equivalent to eventual nonvanishing on each fixed test set.
The starting index may depend on the test. -/
theorem continuation_iff_tests {a : ℝ} {F : ℂ → ℂ} {q : ℕ → ℂ[X]} {c : ℕ → ℂ}
    (ha : 1 < a) (hF : DifferentiableOn ℂ F {s : ℂ | 1 < s.re})
    (hc : c 0 ≠ 0) (hd : ∀ n : ℕ, (q n).natDegree ≤ n)
    (he : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n j : ℕ, j ≤ n → ‖(q n).coeff j - c j‖ ≤ ε n)
    (hexp : ∃ B K : ℝ, 1 < B ∧ 0 < K ∧ ∀ j : ℕ, ‖c j‖ ≤ K * B ^ j)
    (hseries : ∀ᶠ z : ℂ in 𝓝 0,
      HasSum (fun j : ℕ => c j * z ^ j) (F ((a : ℂ) * (1 + z) / (1 - z)))) :
    (∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | 0 < s.re} ∧
      (∀ s : ℂ, 0 < s.re → H s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 < s.re → H s = F s)) ↔
    (∀ k : ℕ, 2 ≤ k → ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ 1 - 1 / (k : ℝ) →
      1 / (k : ℝ) ≤ |Moments.g a z| → (q n).eval z ≠ 0) := by
  have ha' : 1 / 2 < a := (half_lt_self zero_lt_one).trans ha
  have h0 : (∑' j : ℕ, c j * (0 : ℂ) ^ j) ≠ 0 := by
    rw [tsum_eq_single 0, pow_zero, mul_one]
    · exact hc
    · intro j hj
      rw [zero_pow hj, mul_zero]
  -- Once the series reaches the unit disk, the zero test is exact.
  have htest (hg : ∀ R : ℝ, 1 < R → ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ‖c j‖ ≤ K * R ^ j) :=
    tests_iff_zeros ha' (sections_holomorphic hg).1 h0 (sections_converge hd he hg)
  rw [continuation_iff_disk ha hF]
  constructor
  · rintro ⟨f, hf, hz, hagree⟩
    -- A continuation identifies the disk expansion with the given germ.
    have hlocal : ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun j : ℕ => c j * z ^ j) (f z) := by
      filter_upwards [hseries, hagree] with z hsum heq
      rw [heq]
      exact hsum
    obtain ⟨hg, hsum⟩ := sections_of_germ hf hlocal
    exact (htest hg).mpr fun z hnorm hzero => hz z hnorm ((hsum z hnorm).trans hzero)
  · intro hpass
    -- The polynomial tests force the necessary growth before we use the disk sum.
    have hg := growth_of_fixed_tests ha' hc hd he hexp hpass
    exact ⟨fun z : ℂ => ∑' j : ℕ, c j * z ^ j, (sections_holomorphic hg).1,
      (htest hg).mp hpass, hseries.mono fun _ h => h.tsum_eq⟩

end EulerSections
