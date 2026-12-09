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

/-- Same-level arrows preserve bounded pair orbits (Lemma 8.2, aec.tex 3323, 3327).
REPAIR OF STUB DECOMPOSITION (Dec 8): takes the Section 8 standing assumptions `hord`, `hElig`
(aec.tex 3301), needed by the pair isomorphism test of the image step. -/
theorem infra_82_orbit_same_level_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hord : IsOrdinaryScheme W) (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N), M.μ ∈ T → M.μ = N.μ →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          (PairOrbitEq M M (Equiv.refl _) t₁ t₂ →
            PairOrbitEq N N (Equiv.refl _) (fun i => f.onY.mapOcc (t₁ i))
              (fun i => f.onY.mapOcc (t₂ i))) := by
  exact infra_82_orbit_same_level_above W P _hpack _harr _hiso hTA hord hElig R hR

end
end AEC
