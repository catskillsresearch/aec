module

public import AEC.Section9.infra_9_2_above

/-!
# Hole tip `infra_9_2_remaining`

Corollary 9.2 on the tail of eligible levels above its threshold.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_2_remaining {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
    (C : WorkingScheme K S) (D : WorkingScheme K S')
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D)
    (P : SchemeProjection C D) (hP : P.Comparison) :
    ∃ T, ∃ hT : Tail C.eligible T,
      ∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (Z : D.Object μ (P.levels (Tail.mem hT hμ)))
        (f : SystemArrow K S' (D.asSystem _ (P.obj X)) (D.asSystem _ Z)),
        D.permitted (X := P.obj X) (Y := Z) f →
        ∃ (Xs : C.Object μ (Tail.mem hT hμ))
          (g : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Xs))
          (hg : C.permitted (X := X) (Y := Xs) g)
          (h : SystemArrow K S' (D.asSystem _ Z) (D.asSystem _ (P.obj Xs))),
          D.permitted (X := Z) (Y := P.obj Xs) h ∧
          ∀ v, (h.onVertex v).comp (f.onVertex v) = (P.arr X Xs g hg).onVertex v := by
  obtain ⟨θ, hθ⟩ := infra_9_2_above C D hC hD P hP
  let T : Set Cardinal.{u} := {μ | μ ∈ C.eligible ∧ θ ≤ μ}
  have hT : Tail C.eligible T := Tail.of_threshold C.eligible_unbounded θ
  refine ⟨T, hT, ?_⟩
  intro μ hμ X Z f hf
  exact hθ μ hμ.1 hμ.2 X Z f hf

end
end AEC
