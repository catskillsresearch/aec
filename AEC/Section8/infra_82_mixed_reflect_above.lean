module

public import AEC.Section8.infra_82_mixed_reflect_transport
public import AEC.Section8.infra_82_mixed_reflect_realize
public import AEC.Section8.infra_82_mixed_reflect_homo
public import AEC.Section8.infra_82_mixed_reflect_types

/-!
For reflection, let a large pair isomorphism match the two images. It transports the first small approximation list into the second large base. Inside the second small base, realize a copy of this list over the second small approximation list and the required base entries. This is a bounded realization problem: the diagram of the second list is unchanged under its mixed embedding, and mixed saturation in the underlying scheme realizes the joint diagram. Small-level homogeneity extends this match to an isomorphism of the small bases.

To check that the small isomorphism transports the types, test a parameter tuple of the size required by the uniform testing bound. Match that test upstairs over both approximation lists. Each list computes the free extension of its small type there, and the large pair isomorphism identifies the answers. Transport back to the small bases. The answers agree on all tests up to the bound, and Theorem 6.6 identifies the whole types. Apply the small pair isomorphism test. All lists used have bounds in the input arities; closure puts them below the small level.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_reflect_above {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ R → θ ≤ M₁.μ → M₁.μ = M₂.μ → N₁.μ ∈ R → θ ≤ N₁.μ → N₁.μ = N₂.μ →
        M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ σ : M₁.bIdx ≃ M₂.bIdx,
          (PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
              (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i)) →
            PairOrbitEq M₁ M₂ σ t₁ t₂) := by
  obtain ⟨θTr, hTr⟩ := infra_82_mixed_reflect_transport W P _hpack _harr _hiso R hR
  obtain ⟨θRe, hRe⟩ := infra_82_mixed_reflect_realize W P _hpack _harr _hiso R hR
  obtain ⟨θHo, hHo⟩ := infra_82_mixed_reflect_homo W P _hpack _harr _hiso R hR
  obtain ⟨θTy, hTy⟩ := infra_82_mixed_reflect_types W P _hpack _harr _hiso R hR
  refine ⟨max θTr (max θRe (max θHo θTy)), ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hMR hθ hMeq hNR hθN hNeq hlt ι t₁ t₂ hι σ horb
  have hθTr : θTr ≤ M₁.μ := le_trans (le_max_left _ _) hθ
  have hθRe : θRe ≤ M₁.μ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hθ
  have hθHo : θHo ≤ M₁.μ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hθ
  have hθTy : θTy ≤ M₁.μ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hθ
  have hθTrN : θTr ≤ N₁.μ := le_trans (le_max_left _ _) hθN
  have hθReN : θRe ≤ N₁.μ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hθN
  have hθTyN : θTy ≤ N₁.μ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hθN
  obtain ⟨β, hβσ, hX, hY, hβt⟩ := horb
  obtain ⟨γ, Z, hZ⟩ :=
    IsIsolatingFragment.of_relativelyIsolated (M₁.dominated ι t₁ hι)
  have hMove := hTr M₁ M₂ N₁ N₂ f₁ f₂ hMR hθTr hMeq hNR hθTrN hNeq hlt t₁ hι β Z hZ
  have hγ : #γ < M₁.μ := hZ.1
  obtain ⟨Wcopy, hCopy⟩ :=
    hRe M₁ M₂ N₁ N₂ f₁ f₂ hMR hθRe hMeq hNR hθReN hNeq hlt t₁ t₂ hι β Z hγ hMove
  have hγN : #γ < N₁.μ := hγ.trans hlt
  have hPres := W.diagram_preserved M₁.X N₁.X f₁.onX f₁.onX_arrow Z hγ hγN
  have hBack := W.diagram_symm M₂.X N₂.X Wcopy
    (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) hCopy
  have hMid := W.diagram_trans M₁.X N₁.X N₂.X Z
    (fun j => f₁.onX.mapOcc (Z j))
    (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) hPres hMove
  have hDiag := W.diagram_trans M₁.X N₂.X M₂.X Z
    (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) Wcopy hMid hBack
  obtain ⟨e, he, hbij, hmatch⟩ := hHo M₁ M₂ hMR hθHo hMeq Z Wcopy hγ hDiag
  exact hTy M₁ M₂ N₁ N₂ f₁ f₂ hMR hθTy hMeq hNR hθTyN hNeq hlt t₁ t₂ hι σ
    ⟨β, hβσ, hX, hY, hβt⟩ e he hbij

end
end AEC
