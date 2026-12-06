module

public import AEC.Section8.Lemma82StepsSupport

/-!
# Hole tip `infra_82_mixed_preserve_test`

English (Lemma 8.2 proof): "The pair isomorphism test applies at the large level."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_preserve_test {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (N₁ N₂ : MarkedPair K S W P),
        N₁.μ ∈ R → θ ≤ N₁.μ → N₁.μ = N₂.μ →
        ∀ (e : SystemArrow K S (W.asSystem N₁.hμ N₁.X) (W.asSystem N₂.hμ N₂.X))
          (he : W.permitted (X := N₁.X) (Y := N₂.X) e),
          (∀ v, Function.Bijective (e.onVertex v)) →
          ∀ (σ : N₁.bIdx ≃ N₂.bIdx) {ι : Type u}
            (s₁ : ι → Occurrence K S (W.asSystem N₁.hμ N₁.Y))
            (s₂ : ι → Occurrence K S (W.asSystem N₂.hμ N₂.Y)),
            #ι < N₁.μ →
            (∀ i (x : Occurrence K S (W.asSystem N₁.hμ N₁.X)),
              s₁ i = N₁.incl.mapOcc x → s₂ i = N₂.incl.mapOcc (e.mapOcc x)) →
            SameGaloisType
              (asTuple N₁.incl N₁.incl_arrow (Sum.elim s₁ N₁.b))
              (markedJointOver N₁ N₂ e he σ s₂)
              (Equiv.refl (ι ⊕ N₁.bIdx)) (Equiv.refl (ι ⊕ N₁.bIdx)) →
            PairOrbitEq N₁ N₂ σ s₁ s₂ := by
  sorry

end
end AEC
