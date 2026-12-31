module

public import EulerSections
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Coefficient growth from fixed tests and sparse zero counts

We take the n-th root of the norm of the coefficient at index n in row n.
This coefficient can vanish when the degree drops. If the limsup of the
roots exceeds one, the diagonal entries are eventually leading coefficients
along a filter on which a single fixed test detects zeros.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology

namespace EulerSections

namespace Diagonal

variable {q : ℕ → ℂ[X]} {c : ℕ → ℂ} {D : ℝ}

/-- The value at zero is irrelevant. Only positive indices enter the power identity. -/
def rate (q : ℕ → ℂ[X]) (n : ℕ) : ℝ :=
  ‖(q n).coeff n‖ ^ (1 / (n : ℝ))

theorem rate_nonneg (q : ℕ → ℂ[X]) (n : ℕ) : 0 ≤ rate q n :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem rate_pow (q : ℕ → ℂ[X]) {n : ℕ} (hn : 0 < n) :
    rate q n ^ n = ‖(q n).coeff n‖ := by
  rw [rate, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hn.ne']

/-- A uniformly bounded error can be absorbed into the geometric majorant. -/
theorem absorb_error {x y : ℂ} {j : ℕ} {R K : ℝ} (hR : 1 ≤ R) (hD : 0 ≤ D)
    (he : ‖x - y‖ ≤ D) (hy : ‖y‖ ≤ K * R ^ j) : ‖x‖ ≤ (K + D) * R ^ j :=
  calc
    ‖x‖ ≤ ‖y‖ + ‖x - y‖ := norm_le_norm_add_norm_sub' x y
    _ ≤ K * R ^ j + D * R ^ j :=
      add_le_add hy (he.trans (le_mul_of_one_le_right hD (one_le_pow₀ hR)))
    _ = _ := (add_mul K D _).symm

/-- The initial exponential bound gives a finite upper bound for the diagonal roots. -/
theorem rate_bounded {B K : ℝ} (hB : 1 < B) (hK : 0 < K)
    (hc : ∀ j : ℕ, ‖c j‖ ≤ K * B ^ j) (hD : 1 ≤ D)
    (he : ∀ n : ℕ, ‖(q n).coeff n - c n‖ ≤ D) :
    IsBoundedUnder (· ≤ ·) atTop (rate q) := by
  have hBD : 1 ≤ K + D := hD.trans (le_add_of_nonneg_left hK.le)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB.le
  refine isBoundedUnder_of_eventually_le (a := (K + D) * B) ?_
  refine (eventually_gt_atTop 0).mono fun n hn => ?_
  have hKpow : K + D ≤ (K + D) ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ hBD (show 1 ≤ n from hn)
  refine le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg (zero_le_one.trans hBD) hB₀) ?_
  rw [rate_pow q hn, mul_pow]
  exact (absorb_error hB.le (zero_le_one.trans hD) (he n) (hc n)).trans
    (mul_le_mul_of_nonneg_right hKpow (pow_nonneg hB₀ n))

/-- Above the limsup, divide by the geometric weight to include the finite initial segment. -/
theorem coeff_bound (hD : 0 ≤ D) (he : ∀ n : ℕ, ‖(q n).coeff n - c n‖ ≤ D)
    (hb : IsBoundedUnder (· ≤ ·) atTop (rate q))
    {R : ℝ} (hR : 1 < R) (hr : limsup (rate q) atTop < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ‖c j‖ ≤ K * R ^ j := by
  have hR₀ := zero_lt_one.trans hR
  have hdiv : IsBoundedUnder (· ≤ ·) atTop (fun j : ℕ => ‖c j‖ / R ^ j) := by
    refine isBoundedUnder_of_eventually_le (a := 1 + D) ?_
    filter_upwards [eventually_gt_atTop 0, eventually_lt_of_limsup_lt hr hb] with j hj hjR
    have hd : ‖(q j).coeff j‖ ≤ 1 * R ^ j := by
      rw [one_mul, ← rate_pow q hj]
      exact pow_le_pow_left₀ (rate_nonneg q j) hjR.le j
    have he' : ‖c j - (q j).coeff j‖ ≤ D := (norm_sub_rev _ _).le.trans (he j)
    exact (div_le_iff₀ (pow_pos hR₀ j)).mpr (absorb_error hR.le hD he' hd)
  obtain ⟨K, hK⟩ := hdiv.bddAbove_range
  refine ⟨max 1 K, zero_lt_one.trans_le (le_max_left _ _), fun j => ?_⟩
  exact (div_le_iff₀ (pow_pos hR₀ j)).mp
    ((hK (Set.mem_range_self j)).trans (le_max_right _ _))

/-- The same base works uniformly for every row and every coefficient index. -/
theorem row_bound (hd : ∀ n : ℕ, (q n).natDegree ≤ n) (hD : 0 ≤ D)
    (he : ∀ n j : ℕ, j ≤ n → ‖(q n).coeff j - c j‖ ≤ D)
    {R K : ℝ} (hR : 1 < R) (hK : 0 < K) (hc : ∀ j : ℕ, ‖c j‖ ≤ K * R ^ j) :
    ∀ n j : ℕ, ‖(q n).coeff j‖ ≤ (K + D) * R ^ j := by
  intro n j
  rcases le_or_gt j n with hj | hj
  · exact absorb_error hR.le hD (he n j hj) (hc j)
  rw [coeff_eq_zero_of_natDegree_lt ((hd n).trans_lt hj), norm_zero]
  exact mul_nonneg (add_nonneg hK.le hD) (pow_nonneg (zero_le_one.trans hR.le) j)

/-- Positive diagonal roots force full degree at positive indices. -/
theorem degree_eq (hd : ∀ n : ℕ, (q n).natDegree ≤ n)
    {n : ℕ} (hn : 0 < n) (hr : 0 < rate q n) : (q n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (hd n)
    (norm_pos_iff.mp ((pow_pos hr n).trans_eq (rate_pow q hn)))

end Diagonal

section Growth

variable {q : ℕ → ℂ[X]} {c : ℕ → ℂ} {a : ℝ}
    (ha : 1 / 2 < a) (hc : c 0 ≠ 0) (hd : ∀ n : ℕ, (q n).natDegree ≤ n)
    (he : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n j : ℕ, j ≤ n → ‖(q n).coeff j - c j‖ ≤ ε n)
    (hexp : ∃ B K : ℝ, 1 < B ∧ 0 < K ∧ ∀ j : ℕ, ‖c j‖ ≤ K * B ^ j)

include ha hc hd he hexp

open Diagonal in
/-- Either the limiting coefficients have a geometric majorant at every base greater
than one, or a single test region detects a positive fraction of the zeros infinitely
often. On the same rows the degree equals the row index and a witness is available. -/
theorem growth_or_frequent_zeros :
    (∀ R : ℝ, 1 < R → ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ‖c j‖ ≤ K * R ^ j) ∨
      ∃ k : ℕ, 2 ≤ k ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n in atTop,
        (q n).natDegree = n ∧ δ ≤ (testCount a k (q n) : ℝ) / (n : ℝ) ∧
        ∃ z : ℂ, (q n).eval z = 0 ∧ ‖z‖ ≤ 1 - 1 / (k : ℝ) ∧
          1 / (k : ℝ) ≤ |Moments.g a z| := by
  obtain ⟨ε, hε, he⟩ := he
  obtain ⟨B, K, hB, hK, hexp⟩ := hexp
  obtain ⟨E, hE⟩ := hε.bddAbove_range
  let D := max 1 E
  have hD : 1 ≤ D := le_max_left _ _
  have hD₀ := zero_le_one.trans hD
  have herr : ∀ n j : ℕ, j ≤ n → ‖(q n).coeff j - c j‖ ≤ D :=
    fun n j hj => (he n j hj).trans ((hE (Set.mem_range_self n)).trans (le_max_right _ _))
  have hdiag := fun n => herr n n le_rfl
  have hb := rate_bounded hB hK hexp hD hdiag
  let ρ := limsup (rate q) atTop
  rcases le_or_gt ρ 1 with hρ | hgt
  · exact Or.inl fun R hR => coeff_bound hD₀ hdiag hb hR (hρ.trans_lt hR)
  -- Restrict to indices approaching the limsup. The cluster point gives a nontrivial filter.
  let l : Filter ℕ := Filter.comap (rate q) (𝓝 ρ) ⊓ atTop
  have hl : l ≤ atTop := inf_le_right
  have : l.NeBot := neBot_inf_comap_iff_map'.mpr
    (MapClusterPt.limsup (isCoboundedUnder_le_of_le atTop (rate_nonneg q)) hb)
  have ht : Tendsto (rate q) l (𝓝 ρ) := tendsto_iff_comap.mpr inf_le_left
  have hdeg : ∀ᶠ n in l, (q n).natDegree = n := by
    filter_upwards [(eventually_gt_atTop 0).filter_mono hl,
      ht.eventually_const_lt (zero_lt_one.trans hgt)] with n hn hr
    exact degree_eq hd hn hr
  have hd' : Tendsto (fun n => (q n).natDegree) l atTop :=
    (tendsto_id'.mpr hl).congr' (hdeg.mono fun _ hn => hn.symm)
  have ht' : Tendsto (fun n => ‖(q n).leadingCoeff‖ ^ (1 / ((q n).natDegree : ℝ)))
      l (𝓝 ρ) := by
    refine ht.congr' (hdeg.mono fun n hn => ?_)
    simp only [rate, leadingCoeff, hn]
  have h0 : Tendsto (fun n => ‖(q n).coeff 0‖) atTop (𝓝 ‖c 0‖) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_norm_norm_le _ _).trans (he n 0 (Nat.zero_le n))) hε)
  have hrows : ∀ R : ℝ, ρ < R → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n in l, ∀ j : ℕ, ‖(q n).coeff j‖ ≤ M * R ^ j := by
    intro R hr
    have hR := hgt.trans hr
    obtain ⟨M, hM, hm⟩ := coeff_bound hD₀ hdiag hb hR hr
    exact ⟨M + D, add_pos_of_pos_of_nonneg hM hD₀,
      Eventually.of_forall (row_bound hd hD₀ herr hR hM hm)⟩
  obtain ⟨k, hk, δ, hδ, hbad⟩ := eventually_fixed_test ha hgt (norm_pos_iff.mpr hc)
    hd' (h0.mono_left hl) hrows ht'
  have hfreq := (hdeg.and hbad).frequently.filter_mono hl
  refine Or.inr ⟨k, hk, δ, hδ, hfreq.mono fun n hn => ?_⟩
  obtain ⟨hdegree, hcount, hzero⟩ := hn
  exact ⟨hdegree, by simpa only [hdegree] using hcount, hzero⟩

/-- Vanishing proportions in every fixed test region suffice for coefficient growth. -/
theorem growth_of_sparse_tests
    (hsparse : ∀ k : ℕ, 2 ≤ k →
      Tendsto (fun n : ℕ => (testCount a k (q n) : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ R : ℝ, 1 < R → ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ‖c j‖ ≤ K * R ^ j := by
  refine (growth_or_frequent_zeros ha hc hd he hexp).resolve_right ?_
  rintro ⟨k, hk, δ, hδ, hfreq⟩
  have hsmall := (hsparse k hk).eventually_lt_const hδ
  obtain ⟨n, ⟨_, hcount, _⟩, hlt⟩ := (hfreq.and_eventually hsmall).exists
  exact hlt.not_ge hcount

/-- Eventual absence of zeros also rules out the second alternative by its witness. -/
theorem growth_of_fixed_tests
    (hpass : ∀ k : ℕ, 2 ≤ k → ∀ᶠ n in atTop, ∀ z : ℂ,
      ‖z‖ ≤ 1 - 1 / (k : ℝ) → 1 / (k : ℝ) ≤ |Moments.g a z| → (q n).eval z ≠ 0) :
    ∀ R : ℝ, 1 < R → ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ‖c j‖ ≤ K * R ^ j := by
  refine (growth_or_frequent_zeros ha hc hd he hexp).resolve_right ?_
  rintro ⟨k, hk, _, _, hfreq⟩
  obtain ⟨n, ⟨_, _, z, hz, hz₁, hz₂⟩, hp⟩ := (hfreq.and_eventually (hpass k hk)).exists
  exact hp z hz₁ hz₂ hz

end Growth

end EulerSections
