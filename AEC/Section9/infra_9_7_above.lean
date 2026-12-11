module

public import AEC.Section9.ResultsSupport

/-!
- result: Proposition 9.1 (Type correspondence under projection)
- source: AEC/Section9/text.md:22
- step: To verify this explicitly, fix a sufficiently large bounded cardinal $ χ = χ^{|v|+ℵ_{0}}, $ larger than the label and testing bounds.
- excerpt: To verify this explicitly, fix a sufficiently large bounded cardinal $ χ = χ^{|v|+ℵ_{0}}, $ larger than the label and testing bounds. A profile records the labels of v, its ordered supports, and their comparisons with the chosen representations of the projected parameters under consideration. There are at most χ profiles over at most χ parameters.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_7_above (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ) (C : CubeScheme K n)
    (hC : C.IsMarked) {B : SingleModelData K} {r : StationaryPrescription K _ B.scheme}
    {p : StationaryPrescription K _ C.W} (hIter : CubeScheme.IteratedIncrement B.scheme r n C p) :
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
