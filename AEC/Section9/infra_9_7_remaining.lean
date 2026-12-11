module

public import AEC.Section9.infra_9_7_above

/-!
# Hole tip `infra_9_7_remaining`

Lemma 9.7 on the tail of eligible levels above its threshold.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_7_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ) (C : CubeScheme K n)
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
  exact infra_9_7_above K n C hC hIter

end
end AEC
