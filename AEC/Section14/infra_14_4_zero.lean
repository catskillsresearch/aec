module

public import AEC.Section14.ResultsSupport

/-!
- result: Corollary 14.4 (Pointed categoricity on a tail)
- source: AEC/Section14/text.md:107
- step: On zero axes the only active piece is a basis of the whole point geometry.
- size: Its size is the model cardinality by Corollary 10.10 ("for every pointed model M with ‖M‖ > λ, |P(M)| = rk(P(M)) = ‖M‖"), so the statement carries the threshold λ.
- excerpt: Proof. On zero axes the only active piece is a basis of the whole point geometry. Its size is the model cardinality by Corollary 10.10. Apply Theorem 14.3 with the one-element cardinal assignment κ. The boundary is empty.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_4_zero (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) :
    ∃ lam : Cardinal.{u}, ∀ M : PointedModel K D, lam < Model.card M.M →
    ∃ (X : GeometricSystem K 0 ({∅} : Set (Finset (Fin 0)))) (PX : X.IsPointed D),
      X.vertex Finset.univ = M.M ∧
      HEq (PX.copy Finset.univ) M.copy ∧
      ∀ (hs : (∅ : Finset (Fin 0)) ∈ ({∅} : Set (Finset (Fin 0)))),
        X.pieceRank ∅ hs = Model.card M.M := by
  sorry

end
end AEC
