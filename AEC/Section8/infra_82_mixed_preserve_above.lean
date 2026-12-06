module

public import AEC.Section8.infra_82_mixed_preserve_lift
public import AEC.Section8.infra_82_mixed_preserve_match
public import AEC.Section8.infra_82_mixed_preserve_compute
public import AEC.Section8.infra_82_mixed_preserve_test

/-!
# Hole tip `infra_82_mixed_preserve_above`

Mixed-level orbit preservation above one threshold inside an eligible subclass.
The four sentences of the English proof are `infra_82_mixed_preserve_lift`,
`infra_82_mixed_preserve_match`, `infra_82_mixed_preserve_compute`, and
`infra_82_mixed_preserve_test`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_preserve_above {K : AbstractElementaryClass.{u}}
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
          (PairOrbitEq M₁ M₂ σ t₁ t₂ →
            PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
              (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i))) := by
  obtain ⟨θL, hL⟩ := infra_82_mixed_preserve_lift W P _hpack _harr _hiso R hR
  obtain ⟨θM, hM⟩ := infra_82_mixed_preserve_match W P _hpack _harr _hiso R hR
  obtain ⟨θC, hC⟩ := infra_82_mixed_preserve_compute W P _hpack _harr _hiso R hR
  obtain ⟨θT, hT⟩ := infra_82_mixed_preserve_test W P _hpack _harr _hiso R hR
  refine ⟨max θL (max θM (max θC θT)), ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hMR hθ hMeq hNR hθN hNeq hlt ι t₁ t₂ hι σ horb
  have hθL : θL ≤ M₁.μ := le_trans (le_max_left _ _) hθ
  have hθM : θM ≤ M₁.μ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hθ
  have hθC : θC ≤ M₁.μ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hθ
  have hθT : θT ≤ N₁.μ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hθN
  have hθLN : θL ≤ N₁.μ := le_trans (le_max_left _ _) hθN
  obtain ⟨α, hασ, -, -, hαt⟩ := horb
  obtain ⟨γ, Z, hZ⟩ :=
    IsIsolatingFragment.of_relativelyIsolated (M₁.dominated ι t₁ hι)
  obtain ⟨hFree1, hFree2⟩ :=
    hL M₁ M₂ N₁ N₂ f₁ f₂ hMR hθL hMeq hNR hθLN hNeq hlt t₁ t₂ hι σ α hασ hαt
  obtain ⟨e, he, hbij, hmatch⟩ :=
    hM M₁ M₂ N₁ N₂ f₁ f₂ hMR hθM hMeq hNR
      (le_trans hθM (le_of_lt hlt)) hNeq hlt t₁ t₂ hι σ α hασ hαt Z hZ
  obtain ⟨hType, hbase⟩ :=
    hC M₁ M₂ N₁ N₂ f₁ f₂ hMR hθC hMeq hNR
      (le_trans hθC (le_of_lt hlt)) hNeq hlt t₁ t₂ hι σ α hασ hαt hFree1 hFree2 Z hZ e he
      hbij hmatch
  have hιN : #ι < N₁.μ := hι.trans hlt
  exact hT N₁ N₂ hNR hθT hNeq e he hbij
    (f₁.markMap.symm.trans (σ.trans f₂.markMap))
    (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i)) hιN hbase hType

end
end AEC
