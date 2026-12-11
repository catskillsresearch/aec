module

public import AEC.Section8.infra_85_core

/-!
# Hole tip `infra_85_remaining`

Lemma 8.5 on the tail of eligible levels above its threshold.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_85_remaining {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hord : IsOrdinaryScheme W) (hElig : EligibleSubclass W.eligible W.eligible) :
    Lemma85Conclusion W P := by
  obtain ⟨T, hT, h⟩ := infra_85_core W P hpack harr hfix hiso hTA hord hElig
  refine ⟨T, hT, ?_⟩
  intro μ hμ index _ _ M hlevel le hcomp hcard
  obtain ⟨U, hU, incl, hcocone, hfactor⟩ := h μ hμ index M hlevel le hcomp hcard
  exact ⟨U, hU, incl, hcocone, fun Z hZ hμZ toZ hto => hfactor Z (hT.1 hZ) hμZ toZ hto⟩

end
end AEC
