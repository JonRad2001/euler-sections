module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Analysis.PSeries
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Absolute convergence of prime ideal weights

Jonathan Radeck (AI-assisted). We bound the number of primes above
each rational prime by the ramification and inertia degree formula
and compare directly with the real p-series.

The definitions `Place`, `Away` and `residueSize` are adapted from
`MixedApproximation.lean` and `RankOneReduction.lean` in
https://github.com/JonRad2001/hecke-rank-one (Apache-2.0).
Both proofs here are independent.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain NumberField

namespace EulerSections

/-- Finite places of a number field, represented by nonzero prime ideals. -/
abbrev Place (K : Type*) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

variable {K : Type*} [Field K] [NumberField K]

/-- The places retained after omitting a finite set. -/
abbrev Away (S : Finset (Place K)) := {v // v ∉ S}

/-- Size of the residue field at a retained place. -/
def residueSize (S : Finset (Place K)) (v : Away S) : ℕ := v.val.asIdeal.absNorm

/-- A nonzero prime ideal has norm greater than one. -/
theorem ideal_size (S : Finset (Place K)) : ∀ i : Away S, 1 < residueSize S i :=
  fun i => Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨Ideal.absNorm_eq_zero_iff.not.mpr i.val.ne_bot,
      Ideal.absNorm_eq_one_iff.not.mpr i.val.isPrime.ne_top⟩

/-- The absolute norm weights of the retained prime ideals are summable
for every real exponent strictly greater than one. -/
theorem ideal_weights (S : Finset (Place K)) :
    ∀ r : ℝ, 1 < r → Summable (fun i : Away S => (residueSize S i : ℝ) ^ (-r)) := by
  intro r hr
  let w (p : HeightOneSpectrum ℤ) := (p.asIdeal.absNorm : ℝ) ^ (-r)
  have hw (p : HeightOneSpectrum ℤ) : 0 ≤ w p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hinj : Function.Injective (fun p : HeightOneSpectrum ℤ => p.asIdeal.absNorm) :=
    fun p q h => HeightOneSpectrum.asIdeal_injective (by
      simpa only [Int.ideal_span_absNorm_eq_self] using
        congrArg (fun n : ℕ => Ideal.span {(n : ℤ)}) h)
  have hs : Summable w := (Real.summable_nat_rpow.mpr (neg_lt_neg hr)).comp_injective hinj
  -- Each prime above p contributes at least one to the degree formula.
  have hcard (p : HeightOneSpectrum ℤ) :
      Fintype.card (p.asIdeal.primesOver (𝓞 K)) ≤ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (𝓞 K),
      ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun q _ =>
      Nat.mul_pos (q.val.ramificationIdx_pos ℤ) (q.val.inertiaDeg_pos ℤ)
  let T := Σ p : HeightOneSpectrum ℤ, p.asIdeal.primesOver (𝓞 K)
  have hall : Summable (fun q : T => w q.1) := by
    refine (summable_sigma_of_nonneg (fun q => hw q.1)).mpr ⟨fun _ => Summable.of_finite, ?_⟩
    refine Summable.of_nonneg_of_le (fun p => tsum_nonneg fun _ => hw p)
      (fun p => ?_) (hs.mul_left (Module.finrank ℤ (𝓞 K) : ℝ))
    simpa only [tsum_const, Nat.card_eq_fintype_card, nsmul_eq_mul] using
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard p)) (hw p)
  -- A retained prime lies over its contraction to the integers.
  let lift (i : Away S) : T := ⟨i.val.under ℤ, i.val.asIdeal, i.val.isPrime, ⟨rfl⟩⟩
  have hlift : Function.Injective lift := fun _ _ h =>
    Subtype.ext (HeightOneSpectrum.asIdeal_injective (congrArg (fun q : T => q.2.val) h))
  -- The rational prime divides the residue size, and the exponent is negative.
  have hle (i : Away S) : (residueSize S i : ℝ) ^ (-r) ≤ w (lift i).1 :=
    Real.rpow_le_rpow_of_nonpos
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
        (Ideal.absNorm_eq_zero_iff.not.mpr (i.val.under ℤ).ne_bot)))
      (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.zero_lt_of_lt (ideal_size S i))
        (Int.absNorm_under_dvd_absNorm i.val.asIdeal)))
      (neg_nonpos.mpr (zero_le_one.trans hr.le))
  exact Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hle
    (hall.comp_injective hlift)

end EulerSections
