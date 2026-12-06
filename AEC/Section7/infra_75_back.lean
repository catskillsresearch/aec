module

public import AEC.Section7.Infra75Match

/-!
# Hole tip `infra_75_back`

One back step of Proposition 7.5(2): a matched bounded list extends by the next bounded
list from the second all-dominated object.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_75_back {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) (_hord : IsOrdinaryScheme W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T, BackStep W T (EligibleSubclass.trans hE hR) := by
  sorry

end
end AEC
