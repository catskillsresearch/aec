module

public import AEC.Section8.infra_82_orbit_same_level_image_empty
public import AEC.Section8.infra_82_orbit_same_level_image_pos

/-!
The approximation calculation and the testing bound show that it transports the whole joint type. The first part of the Lemma gives an isomorphism of the pairs taking the old tuple to its image.
An empty list is fixed by the identity of the target pair. A nonempty list is a separate tip.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_orbit_same_level_image {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ R → θ ≤ M.μ → M.μ = N.μ →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          PairOrbitEq M M (Equiv.refl _) t₁ t₂ →
          AEC.General.IsTiedFreeMixed f.onX
            (asTuple M.incl M.incl_arrow (seqJoint M.b t₁))
            (asTuple N.incl N.incl_arrow
              (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i))))
            (Equiv.refl (M.bIdx ⊕ ι)) →
          ∀ {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M.hμ M.X))
            (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
            IsIsolatingFragment
              (asTuple M.incl M.incl_arrow (seqJoint M.b t₁))
              (Equiv.refl (M.bIdx ⊕ ι)) Z →
            W.permitted (X := M.X) (Y := N.X) e →
            (∀ v, Function.Bijective (e.onVertex v)) →
            (∀ j, e.mapOcc (Z j) = f.onX.mapOcc (Z j)) →
            PairOrbitEq N N (Equiv.refl _) (fun i => f.onY.mapOcc (t₁ i))
              (fun i => f.onY.mapOcc (t₂ i)) := by
  obtain ⟨θ, hpos⟩ :=
    infra_82_orbit_same_level_image_pos W P hpack harr hiso R hR
  refine ⟨θ, ?_⟩
  intro M N f hMR hθ hlev ι t₁ t₂ hι horb htied γ Z e hfrag he hbij hmatch
  by_cases hE : IsEmpty ι
  · exact infra_82_orbit_same_level_image_empty W P hpack harr hiso R hR
      M N f hMR hlev t₁ t₂ hE
  · exact hpos M N f hMR hθ hlev t₁ t₂ hι (not_isEmpty_iff.mp hE) horb htied Z e
      hfrag he hbij hmatch

end
end AEC
