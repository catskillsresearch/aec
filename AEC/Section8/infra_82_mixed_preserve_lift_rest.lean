module

public import AEC.Section8.infra_82_mixed_mark
public import AEC.Section8.infra_82_mixed_preserve_lift_mark
public import AEC.Section8.infra_82_mixed_preserve_lift_list

/-!
Tied freeness of a joint that has either a nonempty mark or a nonempty extra list,
along mixed-level marked arrows. An empty list is the mark. A nonempty list is a
separate tip.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_preserve_lift_rest {K : AbstractElementaryClass.{u}}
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
  obtain ⟨θMark, hMark⟩ := infra_82_mixed_mark W P hpack harr hiso hTA R hR
  obtain ⟨θList, hList⟩ :=
    infra_82_mixed_preserve_lift_list W P hpack harr hiso R hR
  refine ⟨max θMark θList, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hMR hθ hMeq hNR hθN hNeq hlt ι t₁ t₂ hι hpos σ α hασ hαt
  by_cases hιE : IsEmpty ι
  · have hB : Nonempty M₁.bIdx := by
      cases hpos with
      | inl hιN => exact hιN.elim fun a => hιE.elim a
      | inr hB => exact hB
    have hFree1 := hMark M₁ N₁ f₁ hMR (le_trans (le_max_left _ _) hθ) hNR hlt
    have hM2 : M₂.μ ∈ R := hMeq ▸ hMR
    have hN2 : N₂.μ ∈ R := hNeq ▸ hNR
    have hlt2 : M₂.μ < N₂.μ := hMeq ▸ hNeq ▸ hlt
    have hθ2 : θMark ≤ M₂.μ := hMeq ▸ le_trans (le_max_left _ _) hθ
    have hFree2 := hMark M₂ N₂ f₂ hM2 hθ2 hN2 hlt2
    exact ⟨
      infra_82_mixed_preserve_lift_mark W P hpack harr hiso R hR M₁ N₁ f₁ hMR hFree1
        t₁ hι hιE,
      infra_82_mixed_preserve_lift_mark W P hpack harr hiso R hR M₂ N₂ f₂ hM2 hFree2
        t₂ (hMeq ▸ hι) ⟨fun a => hιE.elim a⟩⟩
  · exact hList M₁ M₂ N₁ N₂ f₁ f₂ hMR (le_trans (le_max_right _ _) hθ) hMeq hNR
      (le_trans (le_max_right _ _) hθN) hNeq hlt t₁ t₂ hι (not_isEmpty_iff.mp hιE)
      σ α hασ hαt

end
end AEC
