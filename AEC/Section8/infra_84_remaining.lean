module

public import AEC.Section8.infra_84_core

/-!
# Hole tip `infra_84_remaining`

Lemma 8.4 is the testing bound at the closed levels supplied by its core.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_84_remaining {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) :
    Lemma84Conclusion W P :=
  infra_84_core W P hpack harr hiso

end
end AEC
