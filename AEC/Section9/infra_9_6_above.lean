module

public import AEC.Section9.ResultsSupport

/-!
If J and K are Cₙ-objects at the same level and h : ∂J → ∂K is a boundary map, there are arrows K → K*, J → K* in Cₙ such that the second restricts to the composite of h with the first on every proper projection.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_6_above (K : AbstractElementaryClass.{u}) (n : ℕ) (C : CubeScheme K n)
    (hC : C.IsMarked) :
    ∃ θ : Cardinal.{u}, ∀ μ (hμ : μ ∈ C.W.eligible), θ ≤ μ →
      ∀ (J Kf : C.W.Object μ hμ)
        (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)),
        ∃ (Star : C.W.Object μ hμ)
          (toJ : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ J) (C.W.asSystem _ Star))
          (toK : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ Kf) (C.W.asSystem _ Star)),
          C.W.permitted (X := J) (Y := Star) toJ ∧ C.W.permitted (X := Kf) (Y := Star) toK ∧
          ∀ (s : Set (Fin n)) (hs : IsProper s) (x : ((C.faces _ J).obj s).carrier),
            toJ.onVertex ⟨s⟩ x = toK.onVertex ⟨s⟩ (h.onFace hs x) := by
  sorry

end
end AEC
