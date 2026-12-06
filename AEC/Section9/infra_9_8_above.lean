module

public import AEC.Section9.ResultsSupport

/-!
For each finite n, at further sufficiently closed levels every boundary isomorphism h : ∂J ≃ ∂K between Cₙ-objects at the same level extends to an isomorphism J ≃ K onto the given target. All the prescribed marks and bounded named data are preserved.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_8_above (K : AbstractElementaryClass.{u}) (n : ℕ) (C : CubeScheme K n)
    (hC : C.IsMarked) :
    ∃ θ : Cardinal.{u}, ∀ μ (hμ : μ ∈ C.W.eligible), θ ≤ μ →
      ∀ (J Kf : C.W.Object μ hμ)
        (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)), IsBoundaryIso h →
        ∃ e : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ J) (C.W.asSystem _ Kf),
          C.W.IsStructIso (X := J) (Y := Kf) e ∧
          ∀ (s : Set (Fin n)) (hs : IsProper s) (x : ((C.faces _ J).obj s).carrier),
            e.onVertex ⟨s⟩ x = h.onFace hs x := by
  sorry

end
end AEC
