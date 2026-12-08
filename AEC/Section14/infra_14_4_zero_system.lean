module

public import AEC.Section14.ResultsSupport

/-!
# Hole tip `infra_14_4_zero_system`

Corollary 14.4 (aec.tex 5352): "On zero axes the only active piece is a basis of the whole point
geometry." A pointed model with a basis `Q` of its point geometry is a pointed geometric system
on zero axes whose one vertex is the model and whose one piece is `Q`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_4_zero_system (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (M : PointedModel K D) (Q : Set M.M.carrier)
    (hQ : ∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F)
    (hspan : {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q) :
    ∃ (X : GeometricSystem K 0 ({∅} : Set (Finset (Fin 0)))) (PX : X.IsPointed D),
      X.vertex Finset.univ = M.M ∧
      HEq (PX.copy Finset.univ) M.copy ∧
      ∀ (hs : (∅ : Finset (Fin 0)) ∈ ({∅} : Set (Finset (Fin 0)))),
        X.pieceRank ∅ hs = #Q := by
  sorry

end
end AEC
