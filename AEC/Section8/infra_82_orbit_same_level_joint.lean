module

public import AEC.Section8.infra_82_orbit_same_level_joint_empty
public import AEC.Section8.infra_82_orbit_same_level_joint_pos

/-!
For each bounded t in the first upper object, Lemma 7.2 therefore says that its joint type with the mark in the second base is the free extension of its old joint type.
An empty list is the mark after reindexing. A nonempty list is a separate tip.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_orbit_same_level_joint {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W) (hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ R → θ ≤ M.μ → M.μ = N.μ →
        AEC.General.IsTiedFreeMixed f.onX
          (asTuple M.incl M.incl_arrow M.b)
          (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k)))
          (Equiv.refl M.bIdx) →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          PairOrbitEq M M (Equiv.refl _) t₁ t₂ →
          AEC.General.IsTiedFreeMixed f.onX
            (asTuple M.incl M.incl_arrow (seqJoint M.b t₁))
            (asTuple N.incl N.incl_arrow
              (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i))))
            (Equiv.refl (M.bIdx ⊕ ι)) := by
  obtain ⟨θ, hpos⟩ :=
    infra_82_orbit_same_level_joint_pos W P hpack harr hiso R hR
  refine ⟨θ, ?_⟩
  intro M N f hMR hθ hlev hMark ι t₁ t₂ hι horb
  by_cases hE : IsEmpty ι
  · exact infra_82_orbit_same_level_joint_empty W P hpack harr hiso R hR
      M N f hMR hlev hMark t₁ hι hE
  · exact hpos M N f hMR hθ hlev hMark t₁ t₂ hι (not_isEmpty_iff.mp hE) horb

end
end AEC
