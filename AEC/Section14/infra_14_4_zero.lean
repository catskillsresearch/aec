module

public import AEC.Section14.ResultsSupport

/-!
On zero axes the only active piece is a basis of the whole point geometry. Its size is the model cardinality by Corollary 10.10.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_4_zero (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (M : PointedModel K D) :
    ∃ (X : GeometricSystem K 0 ({∅} : Set (Finset (Fin 0)))) (PX : X.IsPointed D),
      X.vertex Finset.univ = M.M ∧
      HEq (PX.copy Finset.univ) M.copy ∧
      ∀ (hs : (∅ : Finset (Fin 0)) ∈ ({∅} : Set (Finset (Fin 0)))),
        X.pieceRank ∅ hs = Model.card M.M := by
  sorry

end
end AEC
