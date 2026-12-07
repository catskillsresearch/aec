module

public import AEC.Section8.Lemma82StepsSupport

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: AEC/Section8/text.md:36
- step: To check that the small isomorphism transports the types, test a parameter tuple of the size required by the uniform testing bound.
- excerpt: To check that the small isomorphism transports the types, test a parameter tuple of the size required by the uniform testing bound. Match that test upstairs over both approximation lists. Each list computes the free extension of its small type there, and the large pair isomorphism identifies the answers. Transport back to the small bases.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_reflect_types {K : AbstractElementaryClass.{u}}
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
          ∀ σ : M₁.bIdx ≃ M₂.bIdx,
            PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
              (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i)) →
            ∀ (e : SystemArrow K S (W.asSystem M₁.hμ M₁.X) (W.asSystem M₂.hμ M₂.X)),
              W.permitted (X := M₁.X) (Y := M₂.X) e →
              (∀ v, Function.Bijective (e.onVertex v)) →
              PairOrbitEq M₁ M₂ σ t₁ t₂ := by
  sorry

end
end AEC
