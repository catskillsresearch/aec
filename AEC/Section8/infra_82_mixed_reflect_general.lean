module

public import AEC.Section8.infra_82_mixed_reflect_above

/-!
# Hole tip `infra_82_mixed_reflect_general`

Mixed-level orbit reflection on the eligible subclass above its threshold.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_reflect_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ σ : M₁.bIdx ≃ M₂.bIdx,
          (PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
              (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i)) →
            PairOrbitEq M₁ M₂ σ t₁ t₂) := by
  obtain ⟨θ, hθ⟩ :=
    infra_82_mixed_reflect_above W P _hpack _harr _hiso R hR
  have hE : EligibleSubclass R (eligibleTail R θ) :=
    ⟨fun μ hμ => hμ.1, fun κ => EligibleSubclass.unbounded_tail hR.2.1 θ κ,
      EligibleSubclass.countablySupClosed_tail hR.2.2 θ⟩
  refine ⟨eligibleTail R θ, hE, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hM hMeq hN hNeq hlt ι t₁ t₂ hι σ horb
  exact hθ M₁ M₂ N₁ N₂ f₁ f₂ hM.1 hM.2 hMeq hN.1 hN.2 hNeq hlt t₁ t₂ hι σ horb

end
end AEC
