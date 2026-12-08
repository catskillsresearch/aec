module

public import AEC.Section8.infra_83_from_values

/-!
# Hole tip `infra_83_remaining`

Lemma 8.3: evaluate the doubled template, then read the marked-pair presentation off
those values.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_83_remaining {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) :
    Lemma83Conclusion W P := by
  obtain ⟨F, T, hT, val, hcard⟩ :=
    infra_83_evaluate_on_H_general W P hpack harr hiso
  exact infra_83_from_values W P hpack harr hiso F T hT val hcard

end
end AEC
