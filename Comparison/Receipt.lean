import H2Sections

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Jonathan Radeck. AI-assisted formalization.
The H2 statement is by @kimihiro64, using the predicates by @deepqntm.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
https://github.com/lefttosolve2/open-math-agents/blob/9aa97e742ec3df52bce6723c93deeb129c167399/reductions/wp-grand-riemann-hypothesis.R1.H1.R2.lean#L38-L58
-/

/-!
# Independent type checks for the two statements of Theorem C

The first comparison uses the full original expression. The second keeps
the same hypotheses and expands the test curve, coordinate map, finite
product and residue norms. We also check the cutoff and positive threshold.
-/

noncomputable section

open OMA.S_wp_grand_riemann_hypothesis
open NumberField IsDedekindDomain Filter
open EulerSections

namespace H2SectionsCheck

theorem originalStatement :
    OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.H2 = (
  forall (K : Type) [Field K] [NumberField K] (chi : GLA K 1 -> Complex),
    Continuous chi -> IsSmooth chi ->
    (forall x y, chi (x * y) = chi x * chi y) ->
    (forall x, Norm.norm (chi x) = 1) ->
    (forall g : Matrix.GeneralLinearGroup (Fin 1) K,
      chi (Matrix.GeneralLinearGroup.map (algebraMap K (Adeles K)) g) = 1) ->
    forall (S : Finset (HeightOneSpectrum (RingOfIntegers K)))
      (b : HeightOneSpectrum (RingOfIntegers K) -> Complex),
      (forall v, Not (Membership.mem S v) ->
        (forall u, IsInMaximalCompactAt v u -> chi u = 1) /\
        (forall R : Finset (GLA K 1), IsHeckeCosetReps v 1 R -> R.sum chi = b v)) ->
      (forall v, Not (Membership.mem S v) -> Norm.norm (b v) = 1) ->
      Not (Exists fun t : Real => forall v, Not (Membership.mem S v) ->
        b v = (Ideal.absNorm v.asIdeal : Complex) ^ ((t : Complex) * Complex.I)) ->
      Exists fun H : Complex -> Complex =>
        DifferentiableOn Complex H {z | 0 < z.re} /\
        (forall z : Complex, 0 < z.re -> H z = 0 -> z.re = 1 / 2) /\
        forall z : Complex, 1 < z.re ->
          HasProd (fun v : {v // Not (Membership.mem S v)} =>
            Inv.inv (1 - b v.val * (Ideal.absNorm v.val.asIdeal : Complex) ^ (-z))) (H z)) := rfl

theorem polynomialStatement (d : ℕ) :
    OMAH2Sections d = (
  forall (K : Type) [Field K] [NumberField K] (chi : GLA K 1 -> Complex),
    Continuous chi -> IsSmooth chi ->
    (forall x y, chi (x * y) = chi x * chi y) ->
    (forall x, Norm.norm (chi x) = 1) ->
    (forall g : Matrix.GeneralLinearGroup (Fin 1) K,
      chi (Matrix.GeneralLinearGroup.map (algebraMap K (Adeles K)) g) = 1) ->
    forall (S : Finset (HeightOneSpectrum (RingOfIntegers K)))
      (b : HeightOneSpectrum (RingOfIntegers K) -> Complex),
      (forall v, Not (Membership.mem S v) ->
        (forall u, IsInMaximalCompactAt v u -> chi u = 1) /\
        (forall R : Finset (GLA K 1), IsHeckeCosetReps v 1 R -> R.sum chi = b v)) ->
      (forall v, Not (Membership.mem S v) -> Norm.norm (b v) = 1) ->
      Not (Exists fun t : Real => forall v, Not (Membership.mem S v) ->
        b v = (Ideal.absNorm v.asIdeal : Complex) ^ ((t : Complex) * Complex.I)) ->
      ∀ k : ℕ, 2 ≤ k → ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ 1 - 1 / (k : ℝ) →
        1 / (k : ℝ) ≤ |2 * (4 * (d : ℝ) + 4) * (1 - ‖z‖ ^ 2) - ‖1 - z‖ ^ 2| →
          (taylorSection n (fun w : ℂ =>
            ∏ v ∈ cutSet (residueSize S) (ideal_size S) (square_summable (ideal_weights S)) d n,
              (1 - b v.val * (Ideal.absNorm v.val.asIdeal : ℂ) ^
                (-(((4 * (d : ℝ) + 4 : ℝ) : ℂ) * (1 + w) / (1 - w))))⁻¹)).eval z ≠ 0) := rfl

theorem cutoff {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (RingOfIntegers K))) (d n : ℕ)
    (v : {v // Not (Membership.mem S v)}) :
    v ∈ cutSet (residueSize S) (ideal_size S) (square_summable (ideal_weights S)) d n ↔
      Ideal.absNorm v.val.asIdeal ≤ 2 ^ ((n + d - 1) / d) :=
  mem_cutSet

/-- The eventual quantifier gives a positive threshold even though Lean indexes from zero. -/
theorem positiveThreshold (P : ℕ → Prop) :
    (∀ᶠ n : ℕ in atTop, P n) ↔ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → P n :=
  ⟨fun h => (eventually_atTop.mp h).elim fun N hN =>
     ⟨max 1 N, le_max_left _ _, fun n hn => hN n ((le_max_right _ _).trans hn)⟩,
   fun ⟨N, _, hN⟩ => eventually_atTop.mpr ⟨N, hN⟩⟩

end H2SectionsCheck

#check EulerSections.oma_h2_iff
#print axioms OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.H2
#print axioms EulerSections.theorem_A
#print axioms EulerSections.OMAH2Sections
#print axioms EulerSections.oma_h2_iff
#print axioms H2SectionsCheck.originalStatement
#print axioms H2SectionsCheck.polynomialStatement
#print axioms H2SectionsCheck.cutoff
#print axioms H2SectionsCheck.positiveThreshold
