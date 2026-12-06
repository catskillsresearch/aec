module

public import AEC.Section9.infra_9_6_above

/-!
# Hole tip `infra_9_6_remaining`

Theorem 9.6 on the tail of eligible levels above its threshold.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_6_remaining (K : AbstractElementaryClass.{u}) (n : ℕ) (C : CubeScheme K n)
    (hC : C.IsMarked) :
    ∃ T, ∃ hT : Tail C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J Kf : C.W.Object μ (Tail.mem hT hμ))
        (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)),
        ∃ (Star : C.W.Object μ (Tail.mem hT hμ))
          (toJ : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ J) (C.W.asSystem _ Star))
          (toK : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ Kf) (C.W.asSystem _ Star)),
          C.W.permitted (X := J) (Y := Star) toJ ∧ C.W.permitted (X := Kf) (Y := Star) toK ∧
          ∀ (s : Set (Fin n)) (hs : IsProper s) (x : ((C.faces _ J).obj s).carrier),
            toJ.onVertex ⟨s⟩ x = toK.onVertex ⟨s⟩ (h.onFace hs x) := by
  obtain ⟨θ, hθ⟩ := infra_9_6_above K n C hC
  let T : Set Cardinal.{u} := {μ | μ ∈ C.W.eligible ∧ θ ≤ μ}
  have hT : Tail C.W.eligible T := Tail.of_threshold C.W.eligible_unbounded θ
  refine ⟨T, hT, ?_⟩
  intro μ hμ J Kf h
  exact hθ μ hμ.1 hμ.2 J Kf h

end
end AEC
