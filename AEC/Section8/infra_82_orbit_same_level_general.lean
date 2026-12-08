module

public import AEC.Section8.infra_82_orbit_same_level_above

/-!
# Hole tip `infra_82_orbit_same_level_general`

Same-level orbit preservation on the eligible subclass above its threshold.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_orbit_same_level_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N), M.μ ∈ T → M.μ = N.μ →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          (PairOrbitEq M M (Equiv.refl _) t₁ t₂ →
            PairOrbitEq N N (Equiv.refl _) (fun i => f.onY.mapOcc (t₁ i))
              (fun i => f.onY.mapOcc (t₂ i))) := by
  exact infra_82_orbit_same_level_above W P _hpack _harr _hiso hTA R hR

end
end AEC
