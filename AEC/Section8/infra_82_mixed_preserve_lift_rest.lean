module

public import AEC.Section8.Lemma82StepsSupport

/-!
Tied freeness of a joint that has either a nonempty mark or a nonempty extra list,
along mixed-level marked arrows.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_preserve_lift_rest {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ R → θ ≤ M₁.μ → M₁.μ = M₂.μ → N₁.μ ∈ R → θ ≤ N₁.μ → N₁.μ = N₂.μ →
        M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          (Nonempty ι ∨ Nonempty M₁.bIdx) →
          ∀ (σ : M₁.bIdx ≃ M₂.bIdx) (α : MarkedArrow K S W P M₁ M₂),
            α.markMap = σ → (∀ i, α.onY.mapOcc (t₁ i) = t₂ i) →
            AEC.General.IsTiedFreeMixed f₁.onX
              (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
              (asTuple N₁.incl N₁.incl_arrow
                (seqJoint N₁.b (fun i => f₁.onY.mapOcc (t₁ i))))
              (Equiv.sumCongr f₁.markMap (Equiv.refl ι)) ∧
            AEC.General.IsTiedFreeMixed f₂.onX
              (asTuple M₂.incl M₂.incl_arrow (seqJoint M₂.b t₂))
              (asTuple N₂.incl N₂.incl_arrow
                (seqJoint N₂.b (fun i => f₂.onY.mapOcc (t₂ i))))
              (Equiv.sumCongr f₂.markMap (Equiv.refl ι)) := by
  sorry

end
end AEC
