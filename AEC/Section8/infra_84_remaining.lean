module

public import AEC.Section8.ResultsSupport

/-!
# Hole tip `infra_84_remaining`

Single open tip: this module ends with the hole theorem.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_84_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_84_remaining {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W) (hiso : P.CommutesWithIso) :
    Lemma84Conclusion W P := by
  sorry

end
end AEC
