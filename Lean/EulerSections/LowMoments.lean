module

public import EulerSections.RadialBound
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Data.Complex.BigOperators
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Ring

/-!
# Low moments of a normalized product of linear factors

Newton's first two identities hold for every finite family, with
multiplicities and without a degree restriction. Eventual bounds on the
two low coefficients suffice for the normalized moments to vanish.
A common geometric majorant also bounds all reciprocal roots.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology

namespace EulerSections.Newton

variable {ι : Type*}

open Radial

/-- Multiplication by one linear factor shifts the coefficients by one. -/
theorem coeff_step (p : ℂ[X]) (u : ℂ) (j : ℕ) :
    ((1 - C u * X) * p).coeff (j+1) = p.coeff (j+1) - u * p.coeff j := by
  rw [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul]

/-- The three invariants after adjoining a factor, without any division. -/
theorem insert_factor {p : ℂ[X]} {s t : ℂ} (u : ℂ)
    (h : p.coeff 0 = 1 ∧ s = -p.coeff 1 ∧ t = p.coeff 1 ^ 2 - 2 * p.coeff 2) :
    let q : ℂ[X] := (1 - C u * X) * p
    q.coeff 0 = 1 ∧ u + s = -q.coeff 1 ∧
      u^2 + t = q.coeff 1 ^ 2 - 2 * q.coeff 2 :=
  let q : ℂ[X] := (1 - C u * X) * p
  have h₀ : q.coeff 0 = 1 := by
    rw [show q = (1 - C u * X) * p from rfl, sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul,
      coeff_X_mul_zero, mul_zero, sub_zero, h.1]
  have h₁ : q.coeff 1 = p.coeff 1 - u := by
    simpa only [h.1, mul_one] using coeff_step p u 0
  have h₂ : q.coeff 2 = p.coeff 2 - u * p.coeff 1 := coeff_step p u 1
  ⟨h₀,
    calc
      u + s = u + -p.coeff 1 := congrArg (u + ·) h.2.1
      _ = -(p.coeff 1 - u) := by ring
      _ = -q.coeff 1 := congrArg Neg.neg h₁.symm,
    calc
      u^2 + t = u^2 + (p.coeff 1 ^ 2 - 2 * p.coeff 2) := congrArg (u^2 + ·) h.2.2
      _ = (p.coeff 1 - u)^2 - 2 * (p.coeff 2 - u * p.coeff 1) := by ring
      _ = q.coeff 1 ^ 2 - 2 * q.coeff 2 := by rw [h₁, h₂]⟩

open scoped Classical in
theorem newton_finset (β : ι → ℂ) (s : Finset ι) :
    let p : ℂ[X] := ∏ i ∈ s, (1 - C (β i) * X)
    p.coeff 0 = 1 ∧ (∑ i ∈ s, β i) = -p.coeff 1 ∧
      (∑ i ∈ s, β i ^ 2) = p.coeff 1 ^ 2 - 2 * p.coeff 2 :=
  Finset.induction_on s (by simp [coeff_one]) fun i u hi ih =>
    by simpa only [Finset.prod_insert hi, Finset.sum_insert hi] using insert_factor (β i) ih

section Finite

variable [Fintype ι] {ρ : ℝ}

/-- The two Newton identities after rescaling. No lower bound on
the cardinality is needed, including for the second identity. -/
theorem newton_identities (hρ : ρ ≠ 0) (α : ι → ℂ) :
    (∑ i, α i) = -(ρ : ℂ) * (P ρ α).coeff 1 ∧
    (∑ i, α i ^ 2) = (ρ : ℂ)^2 * ((P ρ α).coeff 1 ^ 2 - 2 * (P ρ α).coeff 2) :=
  have hr := Complex.ofReal_ne_zero.mpr hρ
  let ⟨_, h₁, h₂⟩ := newton_finset (fun i => α i / (ρ : ℂ)) Finset.univ
  have hs : (∑ i, α i) / (ρ : ℂ) = -(P ρ α).coeff 1 :=
    (Finset.sum_div _ _ _).trans h₁
  have ht : (∑ i, α i ^ 2) / (ρ : ℂ)^2 =
      (P ρ α).coeff 1 ^ 2 - 2 * (P ρ α).coeff 2 := by
    simpa only [P, Finset.sum_div, div_pow] using h₂
  ⟨((div_eq_iff hr).mp hs).trans (by ring),
    ((div_eq_iff (pow_ne_zero 2 hr)).mp ht).trans (mul_comm _ _)⟩

theorem sum_eq (hρ : ρ ≠ 0) (α : ι → ℂ) :
    (∑ i, α i) = -(ρ : ℂ) * (P ρ α).coeff 1 :=
  (newton_identities hρ α).1

theorem sum_sq_eq (hρ : ρ ≠ 0) (α : ι → ℂ) :
    (∑ i, α i ^ 2) = (ρ : ℂ)^2 * ((P ρ α).coeff 1 ^ 2 - 2 * (P ρ α).coeff 2) :=
  (newton_identities hρ α).2

end Finite

section Asymptotic

variable {κ : Type*} {l : Filter κ} {I : κ → Type*} [∀ n, Fintype (I n)]
  {α : ∀ n, I n → ℂ} {ρ : ℝ}

/-- The real part of an eventually bounded sum vanishes after normalization. -/
theorem tendsto_avg_re {M : ℝ} (β : ∀ n, I n → ℂ)
    (hcard : Tendsto (fun n => Fintype.card (I n)) l atTop)
    (hb : ∀ᶠ n in l, ‖∑ i, β n i‖ ≤ M) :
    Tendsto (fun n => Moments.avg (fun i => (β n i).re)) l (𝓝 0) :=
  have h : ∀ᶠ n in l, |∑ i, (β n i).re| ≤ M := hb.mono fun n hn =>
    (congrArg abs (Complex.re_sum Finset.univ (β n)).symm).le.trans
      ((Complex.abs_re_le_norm _).trans hn)
  have hc : Tendsto (fun n => (Fintype.card (I n) : ℝ)) l atTop :=
    tendsto_natCast_atTop_iff.mpr hcard
  tendsto_bdd_div_atTop_nhds_zero (h.mono fun _ hn => (abs_le.mp hn).1)
    (h.mono fun _ hn => (abs_le.mp hn).2) hc

/-- Eventual bounds on the first two coefficients suffice. -/
theorem tendsto_moments_of_bounded {A B : ℝ} (hρ : ρ ≠ 0)
    (hcard : Tendsto (fun n => Fintype.card (I n)) l atTop)
    (h₁ : ∀ᶠ n in l, ‖(P ρ (α n)).coeff 1‖ ≤ A)
    (h₂ : ∀ᶠ n in l, ‖(P ρ (α n)).coeff 2‖ ≤ B) :
    Tendsto (fun n => Moments.m1 (α n)) l (𝓝 0) ∧
    Tendsto (fun n => Moments.m2 (α n)) l (𝓝 0) :=
  have hs : ∀ᶠ n in l, ‖∑ i, α n i‖ ≤ ‖-(ρ : ℂ)‖ * A :=
    h₁.mono fun n hn =>
      ((congrArg norm (sum_eq hρ (α n))).trans (Complex.norm_mul _ _)).le.trans
        (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  have ht : ∀ᶠ n in l, ‖∑ i, α n i ^ 2‖ ≤ ‖(ρ : ℂ)^2‖ * (A^2 + ‖(2 : ℂ)‖ * B) :=
    (h₁.and h₂).mono fun n hn =>
      have hsq : ‖(P ρ (α n)).coeff 1 ^ 2‖ ≤ A^2 :=
        (Complex.norm_pow _ 2).le.trans (pow_le_pow_left₀ (norm_nonneg _) hn.1 2)
      have hd : ‖2 * (P ρ (α n)).coeff 2‖ ≤ ‖(2 : ℂ)‖ * B :=
        (Complex.norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left hn.2 (norm_nonneg _))
      ((congrArg norm (sum_sq_eq hρ (α n))).trans (Complex.norm_mul _ _)).le.trans
        (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hsq hd)) (norm_nonneg _))
  ⟨tendsto_avg_re α hcard hs, tendsto_avg_re (fun n i => α n i ^ 2) hcard ht⟩

/-- Coefficientwise convergence is only needed in degrees one and two. -/
theorem tendsto_moments {c₁ c₂ : ℂ} (hρ : ρ ≠ 0)
    (hcard : Tendsto (fun n => Fintype.card (I n)) l atTop)
    (h₁ : Tendsto (fun n => (P ρ (α n)).coeff 1) l (𝓝 c₁))
    (h₂ : Tendsto (fun n => (P ρ (α n)).coeff 2) l (𝓝 c₂)) :
    Tendsto (fun n => Moments.m1 (α n)) l (𝓝 0) ∧
    Tendsto (fun n => Moments.m2 (α n)) l (𝓝 0) :=
  tendsto_moments_of_bounded hρ hcard
    (h₁.norm.eventually_le_const (lt_add_one _)) (h₂.norm.eventually_le_const (lt_add_one _))

end Asymptotic

section Bounds

variable {K B : ℝ}

/-- A finite geometric estimate, independent of the degree. -/
theorem geometric_tail {x : ℝ} (hx : 0 ≤ x) (h : (K + 1) * x < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, K * x^(j+1)) < 1 :=
  Nat.rec (motive := fun k => (∑ j ∈ Finset.range k, K * x^(j+1)) < 1)
    (by simp)
    (fun k ih => calc
      (∑ j ∈ Finset.range (k+1), K * x^(j+1)) =
          (∑ j ∈ Finset.range k, K * x^(j+1)) * x + K * x := by
        simp only [Finset.sum_range_succ', Finset.sum_mul, pow_succ, pow_zero, one_mul, mul_assoc]
      _ ≤ 1 * x + K * x := add_le_add (mul_le_mul_of_nonneg_right ih.le hx) le_rfl
      _ = (K + 1) * x := by ring
      _ < 1 := h) n

/-- A polynomial with constant term one and a geometric coefficient
majorant has no root in the region (K + 1) B ‖z‖ < 1. -/
theorem root_lower_bound {p : ℂ[X]} {z : ℂ} (h₀ : p.coeff 0 = 1) (hB : 0 ≤ B)
    (hc : ∀ j : ℕ, ‖p.coeff j‖ ≤ K * B^j) (hz : p.eval z = 0) :
    1 ≤ (K + 1) * (B * ‖z‖) :=
  let f (j : ℕ) := p.coeff (j+1) * z^(j+1)
  have he : p.eval z = (∑ j ∈ Finset.range p.natDegree, f j) + 1 := by
    rw [eval_eq_sum_range, Finset.sum_range_succ', h₀, pow_zero, mul_one]
  have hs : (∑ j ∈ Finset.range p.natDegree, f j) = -1 :=
    eq_neg_of_add_eq_zero_left (he.symm.trans hz)
  have hn : ‖(-1 : ℂ)‖ = 1 := by
    rw [norm_neg, Complex.norm_def, Complex.normSq_one, Real.sqrt_one]
  have hterm (j : ℕ) : ‖f j‖ ≤ K * (B * ‖z‖)^(j+1) :=
    calc
      ‖f j‖ = ‖p.coeff (j+1)‖ * ‖z‖^(j+1) := by
        simp only [f, Complex.norm_mul, Complex.norm_pow]
      _ ≤ K * B^(j+1) * ‖z‖^(j+1) :=
        mul_le_mul_of_nonneg_right (hc _) (pow_nonneg (norm_nonneg _) _)
      _ = K * (B * ‖z‖)^(j+1) := by rw [mul_pow, mul_assoc]
  have hsum : 1 ≤ ∑ j ∈ Finset.range p.natDegree, K * (B * ‖z‖)^(j+1) :=
    calc
      1 = ‖∑ j ∈ Finset.range p.natDegree, f j‖ := ((congrArg norm hs).trans hn).symm
      _ ≤ ∑ j ∈ Finset.range p.natDegree, ‖f j‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun j _ => hterm j
  le_of_not_gt fun h => hsum.not_gt (geometric_tail (mul_nonneg hB (norm_nonneg z)) h _)

variable [Fintype ι] {ρ : ℝ} {α : ι → ℂ}

/-- A nonzero member of the family supplies a root of the product. -/
theorem eval_reciprocal (hρ : ρ ≠ 0) {i : ι} (hi : α i ≠ 0) :
    (P ρ α).eval ((ρ : ℂ) / α i) = 0 :=
  have h : (α i / (ρ : ℂ)) * ((ρ : ℂ) / α i) = 1 :=
    (div_mul_div_cancel₀ (Complex.ofReal_ne_zero.mpr hρ)).trans (div_self hi)
  (eval_prod Finset.univ (fun j => 1 - C (α j / (ρ : ℂ)) * X) _).trans
    (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, h, sub_self]))

/-- An explicit bound, uniform in the degree and including zero entries. -/
theorem norm_le_of_coeff_bound (hρ : ρ ≠ 0) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hc : ∀ j : ℕ, ‖(P ρ α).coeff j‖ ≤ K * B^j) (i : ι) :
    ‖α i‖ ≤ (K + 1) * B * |ρ| :=
  if hi : α i = 0 then
    (show ‖α i‖ = 0 from norm_eq_zero.mpr hi).le.trans
      (mul_nonneg (mul_nonneg (add_nonneg hK zero_le_one) hB) (abs_nonneg _))
  else
    have hz := root_lower_bound (coeff_zero_P ρ α) hB hc (eval_reciprocal hρ hi)
    have he : (K + 1) * (B * ‖(ρ : ℂ) / α i‖) = (K + 1) * B * |ρ| / ‖α i‖ := by
      rw [Complex.norm_div, Complex.norm_real, Real.norm_eq_abs, ← mul_div_assoc,
        ← mul_div_assoc, mul_assoc (K + 1) B]
    (one_mul ‖α i‖).symm.le.trans ((le_div_iff₀ (norm_pos_iff.mpr hi)).mp (hz.trans_eq he))

end Bounds

section Families

variable {κ : Type*} {l : Filter κ} {I : κ → Type*} [∀ n, Fintype (I n)]
  {α : ∀ n, I n → ℂ} {ρ K B : ℝ}

/-- The coefficient majorant alone yields a uniform bound for the family
and both limiting moments. The maximum supplies the lower bound on M
needed in the moment obstruction. -/
theorem moments_of_coeff_bound (hρ : ρ ≠ 0) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hcard : Tendsto (fun n => Fintype.card (I n)) l atTop)
    (hc : ∀ᶠ n in l, ∀ j : ℕ, ‖(P ρ (α n)).coeff j‖ ≤ K * B^j) :
    ∃ M : ℝ, 1 ≤ M ∧ (∀ᶠ n in l, ∀ i, ‖α n i‖ ≤ M) ∧
      Tendsto (fun n => Moments.m1 (α n)) l (𝓝 0) ∧
      Tendsto (fun n => Moments.m2 (α n)) l (𝓝 0) :=
  ⟨max 1 ((K + 1) * B * |ρ|), le_max_left _ _,
    hc.mono fun _ hn i => (norm_le_of_coeff_bound hρ hK hB hn i).trans (le_max_right _ _),
    tendsto_moments_of_bounded hρ hcard (hc.mono fun _ hn => hn 1)
      (hc.mono fun _ hn => hn 2)⟩

end Families

end EulerSections.Newton
