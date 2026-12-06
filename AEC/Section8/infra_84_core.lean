module

public import AEC.Section8.ResultsSupport

/-!
# Hole tip `infra_84_core`

The testing bound of Lemma 8.4, at every eligible level above a threshold.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_84_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso) :
    Lemma84Conclusion W P := by
  sorry

end
end AEC
