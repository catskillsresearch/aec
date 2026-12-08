module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: a level-ν object has a permitted arrow into a level-λ object (λ > ν)
- excerpt: aec.tex 3010 "Choose a much larger eligible λ > ν and lift the type to a level-λ base by a presentation arrow."
- note: piece of `infra_79s_lift`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- An object at level `ν` has a permitted arrow into an object at any larger level of the tail. -/
theorem infra_79s_lift_base {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν < l →
      ∀ (X : W.Object ν hν),
        ∃ (B : W.Object l hl) (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B)),
          W.permitted (X := X) (Y := B) ι := by
  sorry

end
end AEC
