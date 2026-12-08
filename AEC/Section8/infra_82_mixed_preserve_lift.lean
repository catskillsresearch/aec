module

public import AEC.Section8.infra_82_mixed_preserve_lift_empty
public import AEC.Section8.infra_82_mixed_preserve_lift_rest

/-!
# Hole tip `infra_82_mixed_preserve_lift`

English (Lemma 8.2 proof): "Their joint types with the marks lift freely by the
mixed-level form of Lemma 7.2."

An empty mark joint with an empty list is the diagram of the parameters. Any
nonempty mark or nonempty list is a separate tip.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_preserve_lift {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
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
  obtain ⟨θ, hrest⟩ :=
    infra_82_mixed_preserve_lift_rest W P hpack harr hiso hTA R hR
  refine ⟨θ, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hMR hθ hMeq hNR hθN hNeq hlt ι t₁ t₂ hι σ α hασ hαt
  by_cases hιE : IsEmpty ι
  · by_cases hB : IsEmpty M₁.bIdx
    · have hle : M₁.μ ≤ N₁.μ := le_of_lt hlt
      have hM2 : M₂.μ ≤ N₂.μ := hMeq ▸ hNeq ▸ hle
      have hB2 : IsEmpty M₂.bIdx := ⟨fun a => hB.elim (σ.symm a)⟩
      exact ⟨
        infra_82_mixed_preserve_lift_empty W P hpack harr hiso R hR
          M₁ N₁ f₁ hMR hNR hle t₁ hB hιE,
        infra_82_mixed_preserve_lift_empty W P hpack harr hiso R hR
          M₂ N₂ f₂ (hMeq ▸ hMR) (hNeq ▸ hNR) hM2 t₂ hB2 (hιE)⟩
    · exact hrest M₁ M₂ N₁ N₂ f₁ f₂ hMR hθ hMeq hNR hθN hNeq hlt t₁ t₂ hι
        (Or.inr (not_isEmpty_iff.mp hB)) σ α hασ hαt
  · exact hrest M₁ M₂ N₁ N₂ f₁ f₂ hMR hθ hMeq hNR hθN hNeq hlt t₁ t₂ hι
      (Or.inl (not_isEmpty_iff.mp hιE)) σ α hασ hαt

end
end AEC
