module

public import EulerSections
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform root counts from geometric coefficient bounds

For a fixed disk of radius `r < 1`, choose `1 < R < ρ < r⁻¹`. The coefficient
majorant at base `R` gives a geometric sum after rescaling by `ρ`. Each
root in the disk contributes a factor at least `r⁻¹ / ρ` to the Mahler
measure of the normalized polynomial, with repetitions counted separately.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology

namespace EulerSections
namespace BoundedTests

open Radial

/-- A geometric majorant up to the actual degree suffices for a mass bound
independent of that degree. The constant term is bounded away from zero by `b`. -/
theorem mass_le_geometric {q : ℂ[X]} {b K R ρ : ℝ} (hb : 0 < b) (hK : 0 ≤ K)
    (hR : 0 ≤ R) (hRρ : R < ρ) (hzero : b ≤ ‖q.coeff 0‖)
    (hcoeff : ∀ j : ℕ, j ≤ q.natDegree → ‖q.coeff j‖ ≤ K * R ^ j) :
    coeffMass (P ρ (inverseRoots q)) ≤ K / b * (1 - R / ρ)⁻¹ := by
  have hρ := hR.trans_lt hRρ
  have h0 := norm_pos_iff.mp (hb.trans_le hzero)
  rw [coeffMass_P, card_indices]
  calc
    _ ≤ ∑ j ∈ Finset.range (q.natDegree + 1), K / b * (R / ρ) ^ j := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [norm_coeff_inverseRoots hρ h0, scaledNorm, div_pow, div_mul_div_comm]
      exact div_le_div₀ (mul_nonneg hK (pow_nonneg hR _))
        (hcoeff j (Finset.mem_range_succ_iff.mp hj)) (mul_pos hb (pow_pos hρ _))
        (mul_le_mul_of_nonneg_right hzero (pow_nonneg hρ.le _))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have h := div_nonneg hR hρ.le
      exact mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun j _ => pow_nonneg h j)
        (hasSum_geometric_of_lt_one h ((div_lt_one hρ).mpr hRρ))) (div_nonneg hK hb.le)

/-- A finite Jensen bound for any selection of roots in the closed disk of
radius `r`. The selection is a predicate on the original roots. -/
theorem count_le_of_mass {q : ℂ[X]} {r ρ M : ℝ} {p : ℂ → Prop} [DecidablePred p]
    (hρ : 0 < ρ) (hr : ρ < r⁻¹) (h0 : q.coeff 0 ≠ 0)
    (hm : coeffMass (P ρ (inverseRoots q)) ≤ M) (hp : ∀ z, p z → ‖z‖ ≤ r) :
    ((q.roots.filter p).card : ℝ) ≤ Real.log M / Real.log (r⁻¹ / ρ) := by
  let s := Finset.univ.filter fun i : q.roots => p (i : ℂ)
  have hbase : 1 < r⁻¹ / ρ := (one_lt_div hρ).mpr hr
  have hpow : (r⁻¹ / ρ) ^ s.card ≤ M := by
    calc
      _ = ∏ _i ∈ s, r⁻¹ / ρ := (Finset.prod_const _).symm
      _ ≤ ∏ i ∈ s, max 1 (‖inverseRoots q i‖ / ρ) := by
        refine Finset.prod_le_prod (fun _ _ => zero_le_one.trans hbase.le) ?_
        intro i hi
        have hnorm := norm_pos_iff.mpr (root_ne_zero h0 i)
        have hi' := hp (i : ℂ) (Finset.mem_filter.mp hi).2
        refine le_trans (div_le_div_of_nonneg_right ?_ hρ.le) (le_max_right _ _)
        rw [inverseRoots, norm_inv]
        exact inv_anti₀ hnorm hi'
      _ ≤ ∏ i, max 1 (‖inverseRoots q i‖ / ρ) :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ s)
          (fun _ _ => zero_le_one.trans (le_max_left _ _)) (fun _ _ _ => le_max_left _ _)
      _ ≤ M := (max_prod_le_coeffMass hρ (inverseRoots q)).trans hm
  have hlog := Real.log_le_log (pow_pos (zero_lt_one.trans hbase) _) hpow
  rw [Real.log_pow] at hlog
  rw [count_occurrences]
  exact (le_div_iff₀ (Real.log_pos hbase)).mpr hlog

end BoundedTests

/-- Under geometric bounds at every base above one, each fixed test set
has bounded root counts for all sufficiently late rows. -/
theorem bounded_tests_of_growth {q : ℕ → ℂ[X]} {c : ℕ → ℂ} (a : ℝ)
    (hc : c 0 ≠ 0) (hd : ∀ n : ℕ, (q n).natDegree ≤ n)
    (he : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n j : ℕ, j ≤ n → ‖(q n).coeff j - c j‖ ≤ ε n)
    (hg : ∀ R : ℝ, 1 < R → ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ‖c j‖ ≤ K * R ^ j) :
    ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, ∀ᶠ n in atTop, (testCount a k (q n) : ℝ) ≤ C := by
  intro k hk
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k from hk)
  have hk0 := zero_lt_one.trans hk'
  let r := 1 - 1 / (k : ℝ)
  have hr : 0 < r := sub_pos.mpr ((div_lt_one hk0).mpr hk')
  have hu : 1 < r⁻¹ := (one_lt_inv₀ hr).mpr (sub_lt_self _ (one_div_pos.mpr hk0))
  obtain ⟨ρ, hρ1, hρr⟩ := exists_between hu
  obtain ⟨R, hR1, hRρ⟩ := exists_between hρ1
  obtain ⟨K, hK, hcoeff⟩ := hg R hR1
  obtain ⟨ε, hε, herror⟩ := he
  have hb := half_pos (norm_pos_iff.mpr hc)
  refine ⟨Real.log ((K + 1) / (‖c 0‖ / 2) * (1 - R / ρ)⁻¹) / Real.log (r⁻¹ / ρ), ?_⟩
  filter_upwards [hε.eventually_le_const zero_lt_one, hε.eventually_le_const hb] with n hn hn0
  have herr (j : ℕ) (hj : j ≤ n) : dist ((q n).coeff j) (c j) ≤ ε n := by
    rw [dist_eq_norm]
    exact herror n j hj
  have hzero : ‖c 0‖ / 2 ≤ ‖(q n).coeff 0‖ := by
    have hh : ‖c 0‖ ≤ ‖(q n).coeff 0‖ + ‖c 0‖ / 2 :=
      norm_le_norm_add_const_of_dist_le (by
        rw [dist_comm]
        exact (herr 0 (Nat.zero_le n)).trans hn0)
    exact (sub_half _).symm.trans_le (sub_le_iff_le_add.mpr hh)
  have hrow (j : ℕ) (hj : j ≤ (q n).natDegree) : ‖(q n).coeff j‖ ≤ (K + 1) * R ^ j := by
    calc
      _ ≤ ‖c j‖ + 1 := norm_le_norm_add_const_of_dist_le ((herr j (hj.trans (hd n))).trans hn)
      _ ≤ K * R ^ j + R ^ j := add_le_add (hcoeff j) (one_le_pow₀ hR1.le)
      _ = _ := by rw [add_mul, one_mul]
  have hm := BoundedTests.mass_le_geometric hb (add_nonneg hK.le zero_le_one)
    (zero_lt_one.trans hR1).le hRρ hzero hrow
  unfold testCount
  exact BoundedTests.count_le_of_mass (zero_lt_one.trans hρ1) hρr
    (norm_pos_iff.mp (hb.trans_le hzero)) hm (fun _ hz => hz.1)

/-- An eventual bound for each test implies a vanishing fraction of the row index. -/
theorem sparse_of_bounded_tests {a : ℝ} {q : ℕ → ℂ[X]}
    (hb : ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, ∀ᶠ n in atTop, (testCount a k (q n) : ℝ) ≤ C) :
    ∀ k : ℕ, 2 ≤ k →
      Tendsto (fun n : ℕ => (testCount a k (q n) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  intro k hk
  obtain ⟨C, hC⟩ := hb k hk
  refine tendsto_const_nhds.squeeze' (tendsto_const_div_atTop_nhds_zero_nat C)
    (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  exact hC.mono fun _ hn => div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)

end EulerSections
