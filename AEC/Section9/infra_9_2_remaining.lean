module

public import AEC.Section9.ResultsSupport

/-!
# Hole tip `infra_9_2_remaining`

Single open tip: this module ends with the hole theorem.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_9_2_assemble`: tip-only `sorry` upstream of assemble. -/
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
  sorry

end
end AEC
