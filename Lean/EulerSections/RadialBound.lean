module

public import EulerSections.MomentObstruction
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial concentration for reciprocal roots

For a family of complex numbers `α` indexed with multiplicity, rescale the
variable by the reciprocal radius `1/ρ` and normalize the constant term to 1.
The Mahler measure controls the positive parts of the logarithms of the
scaled norms. Their sum without absolute values comes from the coefficient
at the degree equal to the size of the family.

* `radial_bound` estimates the total absolute deviation of the squared radii.
* `tendsto_radial_deviation` gives the corresponding limit of uniform means.
* `eventually_radial_bad_root` and `eventually_radial_bad_proportion` combine
  this limit with the first two real moments.

The convergence hypotheses are inputs to these results.
-/

@[expose] public section
noncomputable section

open Filter Topology Polynomial

namespace EulerSections
namespace Radial

variable {ι : Type*} [Fintype ι]

/-- Normalized polynomial in the rescaled variable. -/
def P (ρ : ℝ) (α : ι → ℂ) : ℂ[X] := ∏ i, (1 - C (α i / (ρ : ℂ)) * X)

/-- Sum of the norms of the coefficients, evaluated over the finite support. -/
def coeffMass (p : ℂ[X]) : ℝ := p.sum fun _ c => ‖c‖

theorem coeff_zero_P (ρ : ℝ) (α : ι → ℂ) : (P ρ α).coeff 0 = 1 := by
  simp [P, coeff_zero_prod]

theorem factor_natDegree_le (b : ℂ) : (1 - C b * X).natDegree ≤ 1 := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · simp
  · simpa only [pow_one] using natDegree_C_mul_X_pow_le b 1

theorem natDegree_P_le (ρ : ℝ) (α : ι → ℂ) : (P ρ α).natDegree ≤ Fintype.card ι := by
  unfold P
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, (1 : ℕ) := Finset.sum_le_sum fun i _ => factor_natDegree_le _
    _ = _ := by simp

/-- An explicit range for the coefficient sum, also valid if some factors are constant. -/
theorem coeffMass_P (ρ : ℝ) (α : ι → ℂ) :
    coeffMass (P ρ α) = ∑ j ∈ Finset.range (Fintype.card ι + 1), ‖(P ρ α).coeff j‖ :=
  (P ρ α).sum_over_range' (f := fun _ c => ‖c‖) (fun _ => norm_zero)
    _ (Nat.lt_succ_of_le (natDegree_P_le ρ α))

/-- The product of scaled norms can be read from a single coefficient. -/
theorem norm_coeff_card_P {ρ : ℝ} (hρ : 0 < ρ) (α : ι → ℂ) :
    ‖(P ρ α).coeff (Fintype.card ι)‖ = ∏ i, (‖α i‖ / ρ) := by
  have h := coeff_prod_of_natDegree_le Finset.univ
    (fun i => 1 - C (α i / (ρ : ℂ)) * X) 1 (fun _ _ => factor_natDegree_le _)
  rw [Finset.card_univ, mul_one] at h
  rw [P, h, Complex.norm_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [coeff_sub, coeff_one, if_neg (by decide : (1 : ℕ) ≠ 0), zero_sub, norm_neg,
    coeff_C_mul_X, if_pos rfl, Complex.norm_div, Complex.norm_of_nonneg hρ.le]

/-- In the rescaled variable, each nonzero reciprocal root gives a zero at
`ρ * (α i)⁻¹`. -/
theorem eval_scaled_inv {ρ : ℝ} {α : ι → ℂ} {i : ι} (hρ : 0 < ρ) (hi : α i ≠ 0) :
    (P ρ α).eval ((ρ : ℂ) * (α i)⁻¹) = 0 := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  rw [P, Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, ← mul_assoc, div_mul_cancel₀ _ hρ',
    mul_inv_cancel₀ hi, sub_self]

/-- The factor form of Jensen's identity, including the constant case. -/
theorem mahler_factor (b : ℂ) :
    (1 - C b * X).mahlerMeasure = max 1 ‖b‖ := by
  by_cases hb : b = 0
  · simp [hb]
  have h : 1 - C b * X = C (-b) * X + C (1 : ℂ) := by
    rw [map_neg, map_one]
    ring
  rw [h, mahlerMeasure_C_mul_X_add_C (neg_ne_zero.mpr hb), norm_neg, norm_one, max_comm]

theorem mahler_P {ρ : ℝ} (hρ : 0 < ρ) (α : ι → ℂ) :
    (P ρ α).mahlerMeasure = ∏ i, max 1 (‖α i‖ / ρ) := by
  classical
  unfold P
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mahlerMeasure_mul, ih, mahler_factor,
      Complex.norm_div, Complex.norm_of_nonneg hρ.le]

theorem max_prod_le_coeffMass {ρ : ℝ} (hρ : 0 < ρ) (α : ι → ℂ) :
    ∏ i, max 1 (‖α i‖ / ρ) ≤ coeffMass (P ρ α) := by
  rw [← mahler_P hρ]
  exact mahlerMeasure_le_sum_norm_coeff _

/-- A one-sided bound. The inequality for the logarithm linearizes the
difference of radii, while the discarded term is the square of that difference. -/
theorem sq_sub_le {x y M : ℝ} (hx : 0 < x) (hy : 0 < y) (hxM : x ≤ M) :
    x ^ 2 - y ^ 2 ≤ 2 * M ^ 2 * |Real.log (x / y)| := by
  have h := (Real.one_sub_inv_le_log_of_pos (div_pos hx hy)).trans (le_abs_self _)
  rw [inv_div] at h
  have h₁ := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hx.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ hx.le
  calc
    _ ≤ 2 * x ^ 2 * |Real.log (x / y)| := by linarith only [h₂, sq_nonneg (x - y)]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxM 2) (by norm_num)) (abs_nonneg _)

theorem abs_sq_sub_le {x y M : ℝ} (hx : 0 < x) (hy : 0 < y) (hxM : x ≤ M) (hyM : y ≤ M) :
    |x ^ 2 - y ^ 2| ≤ 2 * M ^ 2 * |Real.log (x / y)| := by
  refine abs_le.mpr ⟨?_, sq_sub_le hx hy hxM⟩
  have h := sq_sub_le hy hx hyM
  rw [← inv_div x y, Real.log_inv, abs_neg] at h
  linarith only [h]

theorem abs_log_eq {x : ℝ} (hx : 0 < x) :
    |Real.log x| = 2 * Real.log (max 1 x) - Real.log x := by
  rcases le_total 1 x with h | h
  · rw [max_eq_right h, abs_of_nonneg (Real.log_nonneg h)]
    ring
  · rw [max_eq_left h, Real.log_one, abs_of_nonpos (Real.log_nonpos hx.le h)]
    ring

theorem sum_abs_log_eq {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    ∑ i, |Real.log (r i)| =
      2 * Real.log (∏ i, max 1 (r i)) - Real.log (∏ i, r i) := by
  have hmax : ∀ i, 0 < max 1 (r i) := fun i => (hr i).trans_le (le_max_right _ _)
  rw [Real.log_prod (fun i _ => (hmax i).ne'), Real.log_prod (fun i _ => (hr i).ne'),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => abs_log_eq (hr i)

/-- Control both signs of the logarithm using the Mahler measure and the
product of the scaled norms. -/
theorem sum_abs_log_le {α : ι → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h0 : ∀ i, α i ≠ 0) :
    ∑ i, |Real.log (‖α i‖ / ρ)| ≤
      2 * Real.log (coeffMass (P ρ α)) - Real.log (∏ i, (‖α i‖ / ρ)) := by
  have hr : ∀ i, 0 < ‖α i‖ / ρ := fun i => div_pos (norm_pos_iff.mpr (h0 i)) hρ
  have hp : 0 < ∏ i, max 1 (‖α i‖ / ρ) :=
    Finset.prod_pos fun i _ => (hr i).trans_le (le_max_right _ _)
  rw [sum_abs_log_eq hr]
  have hl := Real.log_le_log hp (max_prod_le_coeffMass hρ α)
  exact sub_le_sub (mul_le_mul_of_nonneg_left hl (by norm_num)) le_rfl

end Radial

open Radial

variable {ρ M : ℝ}

section Finite

variable {ι : Type*} [Fintype ι] {α : ι → ℂ}

/-- Finite radial deviation bound for a family indexed with multiplicities. -/
theorem radial_bound (hρ : 1 < ρ) (hM : ρ ≤ M) (h0 : ∀ i, α i ≠ 0)
    (hα : ∀ i, ‖α i‖ ≤ M) :
    ∑ i, |‖α i‖ ^ 2 - ρ ^ 2| ≤
      2 * M ^ 2 * (2 * Real.log (coeffMass (P ρ α)) - Real.log (∏ i, (‖α i‖ / ρ))) := by
  have hρ₀ := zero_lt_one.trans hρ
  calc
    _ ≤ ∑ i, 2 * M ^ 2 * |Real.log (‖α i‖ / ρ)| :=
      Finset.sum_le_sum fun i _ => abs_sq_sub_le (norm_pos_iff.mpr (h0 i)) hρ₀ (hα i) hM
    _ = 2 * M ^ 2 * ∑ i, |Real.log (‖α i‖ / ρ)| := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_abs_log_le hρ₀ h0) (by positivity)

/-- The normalized estimate uses the same deviation as the two-moment test. -/
theorem radial_mean_bound (hρ : 1 < ρ) (hM : ρ ≤ M) (h0 : ∀ i, α i ≠ 0)
    (hα : ∀ i, ‖α i‖ ≤ M) :
    Moments.D ρ α ≤ 2 * M ^ 2 * (2 * (Real.log (coeffMass (P ρ α)) / Fintype.card ι) -
      Real.log (∏ i, (‖α i‖ / ρ)) / Fintype.card ι) := by
  unfold Moments.D Moments.avg
  refine (div_le_div_of_nonneg_right (radial_bound hρ hM h0 hα)
    (Nat.cast_nonneg (Fintype.card ι))).trans_eq ?_
  ring

end Finite

section Limits

variable {κ : Type*} {l : Filter κ} {ι : κ → Type*} [∀ n, Fintype (ι n)]
  {α : ∀ n, ι n → ℂ}

/-- For varying families, sublinear logarithmic growth of the coefficient
mass and of the norm product forces mean radial deviation to tend to zero. -/
theorem tendsto_radial_deviation (hρ : 1 < ρ) (hM : ρ ≤ M)
    (h0 : ∀ᶠ n in l, ∀ i, α n i ≠ 0) (hα : ∀ᶠ n in l, ∀ i, ‖α n i‖ ≤ M)
    (hc : Tendsto (fun n => Real.log (coeffMass (P ρ (α n))) / Fintype.card (ι n)) l (𝓝 0))
    (hp : Tendsto (fun n => Real.log (∏ i, (‖α n i‖ / ρ)) / Fintype.card (ι n)) l (𝓝 0)) :
    Tendsto (fun n => Moments.D ρ (α n)) l (𝓝 0) := by
  have ht : Tendsto (fun n => 2 * M ^ 2 *
      (2 * (Real.log (coeffMass (P ρ (α n))) / Fintype.card (ι n)) -
        Real.log (∏ i, (‖α n i‖ / ρ)) / Fintype.card (ι n))) l (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using ((hc.const_mul 2).sub hp).const_mul (2 * M ^ 2)
  refine tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun n => ?_) ?_
  · unfold Moments.D Moments.avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  · exact (h0.and hα).mono fun _ h => radial_mean_bound hρ hM h.1 h.2

/-- An equivalent sufficient condition stated entirely in terms of coefficients. -/
theorem tendsto_radial_deviation_of_coeff (hρ : 1 < ρ) (hM : ρ ≤ M)
    (h0 : ∀ᶠ n in l, ∀ i, α n i ≠ 0) (hα : ∀ᶠ n in l, ∀ i, ‖α n i‖ ≤ M)
    (hc : Tendsto (fun n => Real.log
      (∑ j ∈ Finset.range (Fintype.card (ι n) + 1), ‖(P ρ (α n)).coeff j‖) /
        Fintype.card (ι n)) l (𝓝 0))
    (htop : Tendsto (fun n => Real.log ‖(P ρ (α n)).coeff (Fintype.card (ι n))‖ /
      Fintype.card (ι n)) l (𝓝 0)) :
    Tendsto (fun n => Moments.D ρ (α n)) l (𝓝 0) := by
  apply tendsto_radial_deviation hρ hM h0 hα
  · simpa only [coeffMass_P] using hc
  · simpa only [norm_coeff_card_P (zero_lt_one.trans hρ)] using htop

variable [∀ n, Nonempty (ι n)] {a u : ℝ}

/-- The two logarithmic estimates and the first two moments give a uniform
positive lower bound on the proportion of indices passing the obstruction test. -/
theorem eventually_radial_bad_proportion (ha : 1 / 2 < a) (hu : 1 < u) (hρ : u < ρ)
    (hM : ρ ≤ M)
    (h0 : ∀ᶠ n in l, ∀ i, α n i ≠ 0) (hα : ∀ᶠ n in l, ∀ i, ‖α n i‖ ≤ M)
    (hc : Tendsto (fun n => Real.log (coeffMass (P ρ (α n))) / Fintype.card (ι n)) l (𝓝 0))
    (hp : Tendsto (fun n => Real.log (∏ i, (‖α n i‖ / ρ)) / Fintype.card (ι n)) l (𝓝 0))
    (h₁ : Tendsto (fun n => Moments.m1 (α n)) l (𝓝 0))
    (h₂ : Tendsto (fun n => Moments.m2 (α n)) l (𝓝 0)) :
    ∀ᶠ n in l, 0 < 3 * ρ ^ 2 / (4 * Moments.K a M ^ 2) ∧
      3 * ρ ^ 2 / (4 * Moments.K a M ^ 2) ≤ Moments.badFraction a ρ u (α n) :=
  eventually_moment_bad_proportion ha ((hu.trans hρ).le.trans hM) hu hρ hα h₁ h₂
    (tendsto_radial_deviation (hu.trans hρ) hM h0 hα hc hp)

/-- Eventually one inverse lies in the fixed disk of radius `1/u` and the
test function there stays quantitatively away from zero. -/
theorem eventually_radial_bad_root (ha : 1 / 2 < a) (hu : 1 < u) (hρ : u < ρ)
    (hM : ρ ≤ M)
    (h0 : ∀ᶠ n in l, ∀ i, α n i ≠ 0) (hα : ∀ᶠ n in l, ∀ i, ‖α n i‖ ≤ M)
    (hc : Tendsto (fun n => Real.log (coeffMass (P ρ (α n))) / Fintype.card (ι n)) l (𝓝 0))
    (hp : Tendsto (fun n => Real.log (∏ i, (‖α n i‖ / ρ)) / Fintype.card (ι n)) l (𝓝 0))
    (h₁ : Tendsto (fun n => Moments.m1 (α n)) l (𝓝 0))
    (h₂ : Tendsto (fun n => Moments.m2 (α n)) l (𝓝 0)) :
    ∀ᶠ n in l, ∃ i : ι n, u ≤ ‖α n i‖ ∧ ρ / 2 ≤ |Moments.Q a (α n i)| ∧
      ‖(α n i)⁻¹‖ ≤ 1 / u ∧ ρ / (2 * M ^ 2) ≤ |Moments.g a (α n i)⁻¹| :=
  eventually_moment_bad_root ha ((hu.trans hρ).le.trans hM) hu hρ hα h₁ h₂
    (tendsto_radial_deviation (hu.trans hρ) hM h0 hα hc hp)

end Limits

end EulerSections
