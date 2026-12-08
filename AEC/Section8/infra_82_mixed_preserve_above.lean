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
`infra_82_mixed_preserve_test`. The test holds on a subclass; the other three
contribute a threshold, and the tail of the test subclass above that threshold
carries all four.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_preserve_above {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ σ : M₁.bIdx ≃ M₂.bIdx,
          (PairOrbitEq M₁ M₂ σ t₁ t₂ →
            PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
              (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i))) := by
  obtain ⟨θL, hL⟩ := infra_82_mixed_preserve_lift W P hpack harr hiso hTA R hR
  obtain ⟨θM, hM⟩ := infra_82_mixed_preserve_match W P hpack harr hiso R hR
  obtain ⟨θC, hC⟩ := infra_82_mixed_preserve_compute W P hpack harr hiso R hR
  obtain ⟨T, hE, hTest⟩ :=
    infra_82_mixed_preserve_test W P hpack harr hiso hord hElig R hR
  let θ : Cardinal.{u} := max θL (max θM θC)
  have hTail : EligibleSubclass R (eligibleTail T θ) := EligibleSubclass.tail hE θ
  refine ⟨eligibleTail T θ, hTail, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hMμ hMeq hNμ hNeq hlt ι t₁ t₂ hι σ horb
  have hMR : M₁.μ ∈ R := hTail.1 hMμ
  have hNR : N₁.μ ∈ R := hTail.1 hNμ
  have hθM : θ ≤ M₁.μ := hMμ.2
  have hθN : θ ≤ N₁.μ := hNμ.2
  have hθL : θL ≤ M₁.μ := (le_max_left _ _).trans hθM
  have hθMm : θM ≤ M₁.μ := (le_max_left _ _).trans ((le_max_right _ _).trans hθM)
  have hθC : θC ≤ M₁.μ := (le_max_right _ _).trans ((le_max_right _ _).trans hθM)
  have hθLN : θL ≤ N₁.μ := (le_max_left _ _).trans hθN
  obtain ⟨α, hασ, -, -, hαt⟩ := horb
  obtain ⟨γ, Z, hZ⟩ :=
    IsIsolatingFragment.of_relativelyIsolated (M₁.dominated ι t₁ hι)
  obtain ⟨hFree1, hFree2⟩ :=
    hL M₁ M₂ N₁ N₂ f₁ f₂ hMR hθL hMeq hNR hθLN hNeq hlt t₁ t₂ hι σ α hασ hαt
  obtain ⟨e, he, hbij, hmatch⟩ :=
    hM M₁ M₂ N₁ N₂ f₁ f₂ hMR hθMm hMeq hNR (hθMm.trans (le_of_lt hlt)) hNeq hlt
      t₁ t₂ hι σ α hασ hαt Z hZ
  obtain ⟨hType, hbase⟩ :=
    hC M₁ M₂ N₁ N₂ f₁ f₂ hMR hθC hMeq hNR (hθC.trans (le_of_lt hlt)) hNeq hlt
      t₁ t₂ hι σ α hασ hαt hFree1 hFree2 Z hZ e he hbij hmatch
  have hιN : #ι < N₁.μ := hι.trans hlt
  have hNT : N₁.μ ∈ T := hNμ.1
  exact hTest N₁ N₂ hNT hNeq e he hbij
    (f₁.markMap.symm.trans (σ.trans f₂.markMap))
    (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i)) hιN hbase hType

end
end AEC
