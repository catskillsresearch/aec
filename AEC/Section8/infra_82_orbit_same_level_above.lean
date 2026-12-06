module

public import AEC.Section8.infra_82_orbit_same_level_mark
public import AEC.Section8.infra_82_orbit_same_level_joint
public import AEC.Section8.infra_82_orbit_same_level_lists
public import AEC.Section8.infra_82_orbit_same_level_image

/-!
Same-level arrows preserve bounded pair orbits.

Suppose first that a pair maps to another pair at the same level. The prescribed type of the mark in the second base is the free extension of its type in the first base. For each bounded t in the first upper object, Lemma 7.2 therefore says that its joint type with the mark in the second base is the free extension of its old joint type. Choose bounded approximation lists in the old base computing this joint type and its mark marginal at the needed testing arities, and include the base entries of t. An isomorphism of the two bases matching these lists exists by bounded diagram homogeneity in C. The approximation calculation and the testing bound show that it transports the whole joint type. The first part of the Lemma gives an isomorphism of the pairs taking the old tuple to its image.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_orbit_same_level_above {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ R → θ ≤ M.μ → M.μ = N.μ →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          (PairOrbitEq M M (Equiv.refl _) t₁ t₂ →
            PairOrbitEq N N (Equiv.refl _) (fun i => f.onY.mapOcc (t₁ i))
              (fun i => f.onY.mapOcc (t₂ i))) := by
  obtain ⟨θMark, hMark⟩ := infra_82_orbit_same_level_mark W P _hpack _harr _hiso R hR
  obtain ⟨θJoint, hJoint⟩ := infra_82_orbit_same_level_joint W P _hpack _harr _hiso R hR
  obtain ⟨θLists, hLists⟩ := infra_82_orbit_same_level_lists W P _hpack _harr _hiso R hR
  obtain ⟨θImage, hImage⟩ := infra_82_orbit_same_level_image W P _hpack _harr _hiso R hR
  refine ⟨max θMark (max θJoint (max θLists θImage)), ?_⟩
  intro M N f hMR hθ hlev ι t₁ t₂ hι horb
  have hθMark : θMark ≤ M.μ := le_trans (le_max_left _ _) hθ
  have hθJoint : θJoint ≤ M.μ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hθ
  have hθLists : θLists ≤ M.μ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hθ
  have hθImage : θImage ≤ M.μ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hθ
  have hFree := hMark M N f hMR hθMark hlev
  have hJointFree := hJoint M N f hMR hθJoint hlev hFree t₁ t₂ hι horb
  obtain ⟨γ, Z, hZ⟩ :=
    IsIsolatingFragment.of_relativelyIsolated (M.dominated ι t₁ hι)
  obtain ⟨e, he, hbij, hmatch⟩ := hLists M N f hMR hθLists hlev t₁ hι Z hZ
  exact hImage M N f hMR hθImage hlev t₁ t₂ hι horb hJointFree Z e hZ he hbij hmatch

end
end AEC
