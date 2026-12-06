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
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N), M.μ ∈ T → M.μ = N.μ →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          (PairOrbitEq M M (Equiv.refl _) t₁ t₂ →
            PairOrbitEq N N (Equiv.refl _) (fun i => f.onY.mapOcc (t₁ i))
              (fun i => f.onY.mapOcc (t₂ i))) := by
  obtain ⟨θ, hθ⟩ :=
    infra_82_orbit_same_level_above W P _hpack _harr _hiso R hR
  have hE : EligibleSubclass R (eligibleTail R θ) :=
    ⟨fun μ hμ => hμ.1, fun κ => EligibleSubclass.unbounded_tail hR.2.1 θ κ,
      EligibleSubclass.countablySupClosed_tail hR.2.2 θ⟩
  refine ⟨eligibleTail R θ, hE, ?_⟩
  intro M N f hμ hlevel ι t₁ t₂ hι horb
  exact hθ M N f hμ.1 hμ.2 hlevel t₁ t₂ hι horb

end
end AEC
