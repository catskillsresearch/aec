module

public import AEC.Section8.Lemma82StepsSupport

/-!
Inside the second small base, realize a copy of this list over the second small approximation list and the required base entries. This is a bounded realization problem: the diagram of the second list is unchanged under its mixed embedding, and mixed saturation in the underlying scheme realizes the joint diagram.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_reflect_realize {K : AbstractElementaryClass.{u}}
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
          ∀ (β : MarkedArrow K S W P N₁ N₂) {γ : Type u}
            (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
            W.DiagramEq (X := N₁.X) (Y := N₂.X)
              (fun j => f₁.onX.mapOcc (Z j))
              (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) →
            ∃ Wcopy : γ → Occurrence K S (W.asSystem M₂.hμ M₂.X),
              W.DiagramEq (X := M₂.X) (Y := N₂.X) Wcopy
                (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) := by
  sorry

end
end AEC
