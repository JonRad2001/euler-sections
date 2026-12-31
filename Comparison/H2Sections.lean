import OMAReductions.R_wp_grand_riemann_hypothesis_R1_H1_R2
import NumberFieldTest

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Jonathan Radeck. AI-assisted formalization.
The H2 statement is by @kimihiro64, using the predicates by @deepqntm.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
https://github.com/lefttosolve2/open-math-agents/blob/9aa97e742ec3df52bce6723c93deeb129c167399/reductions/wp-grand-riemann-hypothesis.R1.H1.R2.lean#L38-L58
-/

/-!
# The polynomial test for the original rank-one H2

The premises below are copied from H2. Only the conclusion is replaced.
The local coefficients are restricted to the same subtype of places as
in the original unordered product.
-/

noncomputable section

open OMA.S_wp_grand_riemann_hypothesis
open NumberField IsDedekindDomain Filter

namespace EulerSections

/-- Eventual exclusion of zeros on each fixed test set for every admissible tuple. -/
def OMAH2Sections (d : ℕ) : Prop :=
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
        1 / (k : ℝ) ≤ |Moments.g (4 * (d : ℝ) + 4) z| →
          (eulerSection (residueSize S) (fun v => b v.val) (ideal_size S)
            (square_summable (ideal_weights S)) d n).eval z ≠ 0

/-- Theorem C. Fix the cutoff parameter before quantifying over the number fields.
The unit norm premise supplies the bound required by Theorem A in both directions. -/
theorem oma_h2_iff (d : ℕ) (hd : 0 < d) :
    OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.H2 ↔ OMAH2Sections d :=
  ⟨fun h K _ _ χ hc hs hm hu hp S b hl hb hr =>
    (theorem_A (K := K) S (fun v => b v.val) (fun v => (hb v.val v.property).le) hd).mp
      (h K χ hc hs hm hu hp S b hl hb hr),
   fun h K _ _ χ hc hs hm hu hp S b hl hb hr =>
    (theorem_A (K := K) S (fun v => b v.val) (fun v => (hb v.val v.property).le) hd).mpr
      (h K χ hc hs hm hu hp S b hl hb hr)⟩

end EulerSections
