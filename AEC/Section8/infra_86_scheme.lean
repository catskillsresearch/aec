module

public import AEC.Section8.ResultsSupport

/-!
# Hole tip `infra_86_scheme`

The doubled working scheme of Theorem 8.6, with objects at every level of an eligible
subclass.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_86_scheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (_hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (P : StationaryPrescription K S W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ W' : WorkingScheme K S.doubled,
      IsWorkingPackage W' ∧ EligibleSubclass R W'.eligible ∧ Section8Arrows W' ∧
      ∀ μ (hμ : μ ∈ W'.eligible), Nonempty (W'.Object μ hμ) := by
  sorry

end
end AEC
