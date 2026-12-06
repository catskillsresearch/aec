module

public import AEC.Section9.infra_9_8_above

/-!
# Hole tip `infra_9_8_remaining`

Theorem 9.8 on the tail of eligible levels above its threshold.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_8_remaining (K : AbstractElementaryClass.{u}) (n : ℕ) (C : CubeScheme K n)
    (hC : C.IsMarked) :
    ∃ T, ∃ hT : Tail C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J Kf : C.W.Object μ (Tail.mem hT hμ))
        (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)), IsBoundaryIso h →
        ∃ e : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ J) (C.W.asSystem _ Kf),
          C.W.IsStructIso (X := J) (Y := Kf) e ∧
          ∀ (s : Set (Fin n)) (hs : IsProper s) (x : ((C.faces _ J).obj s).carrier),
            e.onVertex ⟨s⟩ x = h.onFace hs x := by
  obtain ⟨θ, hθ⟩ := infra_9_8_above K n C hC
  let T : Set Cardinal.{u} := {μ | μ ∈ C.W.eligible ∧ θ ≤ μ}
  have hT : Tail C.W.eligible T := Tail.of_threshold C.W.eligible_unbounded θ
  refine ⟨T, hT, ?_⟩
  intro μ hμ J Kf h hIso
  exact hθ μ hμ.1 hμ.2 J Kf h hIso

end
end AEC
