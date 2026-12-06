module

public import AEC.Section8.Lemma82StepsSupport

/-!
# Hole tip `infra_82_mixed_preserve_match`

English (Lemma 8.2 proof): "Matched small approximation lists can be matched in
the two large bases by underlying homogeneity."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_preserve_match {K : AbstractElementaryClass.{u}}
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
          ∀ (σ : M₁.bIdx ≃ M₂.bIdx) (α : MarkedArrow K S W P M₁ M₂),
            α.markMap = σ → (∀ i, α.onY.mapOcc (t₁ i) = t₂ i) →
            ∀ {γ : Type u}
              (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
              IsIsolatingFragment
                (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
                (Equiv.refl (M₁.bIdx ⊕ ι)) Z →
              ∃ e : SystemArrow K S (W.asSystem N₁.hμ N₁.X) (W.asSystem N₂.hμ N₂.X),
                W.permitted (X := N₁.X) (Y := N₂.X) e ∧
                (∀ v, Function.Bijective (e.onVertex v)) ∧
                ∀ j, e.mapOcc (f₁.onX.mapOcc (Z j)) =
                  f₂.onX.mapOcc (α.onX.mapOcc (Z j)) := by
  sorry

end
end AEC
