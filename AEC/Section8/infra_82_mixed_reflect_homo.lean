module

public import AEC.Section8.Lemma82StepsSupport

/-!
Small-level homogeneity extends this match to an isomorphism of the small bases.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_reflect_homo {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M₁ M₂ : MarkedPair K S W P),
        M₁.μ ∈ R → θ ≤ M₁.μ → M₁.μ = M₂.μ →
        ∀ {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X))
          (Wcopy : γ → Occurrence K S (W.asSystem M₂.hμ M₂.X)),
          #γ < M₁.μ →
          ∃ e : SystemArrow K S (W.asSystem M₁.hμ M₁.X) (W.asSystem M₂.hμ M₂.X),
            W.permitted (X := M₁.X) (Y := M₂.X) e ∧
            (∀ v, Function.Bijective (e.onVertex v)) ∧
            ∀ j, e.mapOcc (Z j) = Wcopy j := by
  sorry

end
end AEC
