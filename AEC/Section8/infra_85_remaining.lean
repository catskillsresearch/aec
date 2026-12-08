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

theorem infra_85_remaining {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) :
    Lemma85Conclusion W P := by
  obtain ⟨θ, hθ⟩ := infra_85_core W P hpack harr hiso
  let T : Set Cardinal.{u} := {μ | μ ∈ W.eligible ∧ θ ≤ μ}
  have hT : Tail W.eligible T := by
    refine ⟨fun _ h => h.1, ?_⟩
    intro κ
    obtain ⟨μ, hle, hmem⟩ := W.eligible_unbounded (κ ⊔ θ)
    exact ⟨μ, le_sup_left.trans hle, hmem, le_sup_right.trans hle⟩
  refine ⟨T, hT, ?_⟩
  intro μ hμ index _ _ M hlevel le hcomp hcard
  obtain ⟨U, hU, incl, hcocone, hfactor⟩ := hθ μ hμ.1 hμ.2 index M hlevel le hcomp hcard
  refine ⟨U, hU, incl, hcocone, ?_⟩
  intro Z hZ hμZ toZ hto
  have hZe : Z.μ ∈ W.eligible ∧ θ ≤ Z.μ := hZ
  exact hfactor Z hZe.1 hZe.2 hμZ toZ hto

end
end AEC
