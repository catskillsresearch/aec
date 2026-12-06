module

public import AEC.Section9.ResultsSupport

/-!
# Hole tip `infra_9_7_remaining`

Single open tip: this module ends with the hole theorem.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_9_7_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_9_7_remaining (K : AbstractElementaryClass.{u}) (n : ℕ) (C : CubeScheme K n)
    (hC : C.IsMarked) :
    ∃ T, ∃ hT : Tail C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J : C.W.Object μ (Tail.mem hT hμ)) {α : Type u}
        (z : α → Occurrence K (cubeShape.{u} n) (C.W.asSystem _ J)) (σ : Cardinal.{u}),
        #α < μ → aleph0 ≤ σ → σ < μ →
        ∃ (β : Type u) (a : β → BoundaryElt (C.faces _ J)), #β < μ ∧
          ∀ (h : BoundaryMap K (C.faces _ J) (C.faces _ J)), IsBoundaryIso h →
            (∀ i, h.onFace (a i).1.2 (a i).2 = (a i).2) →
            ∀ {ι : Type u} (t : ι → BoundaryElt (C.faces _ J)), #ι ≤ σ →
              C.W.DiagramEq (X := J) (Y := J)
                (Sum.elim z (fun k => C.boundaryOcc J (t k).1.1 (t k).2))
                (Sum.elim z (fun k => C.boundaryOcc J (t k).1.1 (h.onFace (t k).1.2 (t k).2))) := by
  sorry

end
end AEC
