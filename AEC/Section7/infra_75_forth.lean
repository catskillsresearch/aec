module

public import AEC.Section7.Infra75Match

/-!
For the second assertion, perform the same construction alternately on the two sides, at each step including the next list in the chosen exhaustion on the side to be covered. Both objects have isolation for the enlarged bounded list.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_75_forth {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) (_hord : IsOrdinaryScheme W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T, ForthStep W T (EligibleSubclass.trans hE hR) := by
  sorry

end
end AEC
