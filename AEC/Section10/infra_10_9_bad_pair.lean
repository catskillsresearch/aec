module

public import AEC.Section10.ResultsSupport

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: AEC/Section10/text.md:130
- step: There is a sufficiently large cardinal $ λ > λ_{0} $ such that there is no proper strong inclusion $ A <_{K} B $ of pointed models of size λ with P (A) = P (B).
- excerpt: There is a sufficiently large cardinal $ λ > λ_{0} $ such that there is no proper strong inclusion $ A <_{K} B $ of pointed models of size λ with P (A) = P (B).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_9_bad_pair (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ls K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        ¬ Function.Surjective f →
        ∃ (N M : PointedModel K D) (e : N.M.carrier ≃[K.τ] M.M.carrier),
          K.Strong e.toEmbedding ∧ e.toEmbedding.comp N.copy = M.copy ∧
          #{x | InPointSet D N.M N.copy x} ≤ lam ∧
          lam < #{x | InPointSet D M.M M.copy x} := by
  /- Proof notes for a later attempt:
     * The paper first anchors tp(a/A) by a bounded named descriptor (Lemma 10.8);
       the current proof has no such descriptor available until
       `infra_10_8_prescription` is completed.
     * The finite marked iterations require Theorem 9.3, and the coherent
       identifications of their faces require Theorem 9.8. The formal
       constructions are still blocked at `infra_9_3_succ` and
       `infra_9_8_above`.
     * The main construction must build a compatible system indexed by finite
       subsets, show each vertex has only the root's P-points, and take its
       directed colimit. Distinct axis marks force size μ while preservation
       and reflection of P keep the point set bounded by λ.
     * The comparison model of size μ with more than λ points comes from
       iterating free realizations; pointed categoricity over the named M₀
       diagram then contradicts the colimit's small point set.
     * These are missing construction/coherence steps, not a counterexample
       to Theorem 10.9 under its paper hypotheses.
  -/
  sorry

end
end AEC
