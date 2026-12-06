module

public import AEC.Section9.ResultsSupport

/-!
Under the hypotheses of Proposition 9.1, let X and Z be at the same eligible level, and let PX → Z be an arrow. There are a C-extension X → X* and a D-arrow Z → PX* whose composite on PX is the projection of X → X*.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_2_above {K : AbstractElementaryClass.{u}} {S S' : SystemShape.{u}}
    (C : WorkingScheme K S) (D : WorkingScheme K S')
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D)
    (P : SchemeProjection C D) (hP : P.Comparison) :
    ∃ θ : Cardinal.{u}, ∀ μ (hμ : μ ∈ C.eligible), θ ≤ μ →
      ∀ (X : C.Object μ hμ)
        (Z : D.Object μ (P.levels hμ))
        (f : SystemArrow K S' (D.asSystem _ (P.obj X)) (D.asSystem _ Z)),
        D.permitted (X := P.obj X) (Y := Z) f →
        ∃ (Xs : C.Object μ hμ)
          (g : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Xs))
          (hg : C.permitted (X := X) (Y := Xs) g)
          (h : SystemArrow K S' (D.asSystem _ Z) (D.asSystem _ (P.obj Xs))),
          D.permitted (X := Z) (Y := P.obj Xs) h ∧
          ∀ v, (h.onVertex v).comp (f.onVertex v) = (P.arr X Xs g hg).onVertex v := by
  sorry

end
end AEC
