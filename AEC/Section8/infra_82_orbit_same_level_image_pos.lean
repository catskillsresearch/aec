module

public import AEC.Section8.Lemma82StepsSupport

/-!
A nonempty bounded list is carried to the same orbit by a same-level marked arrow when its joint
with the mark is the tied free extension and an isolating fragment has been matched on the bases.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_orbit_same_level_image_pos {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W) (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ R → θ ≤ M.μ → M.μ = N.μ →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          Nonempty ι →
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
  sorry

end
end AEC
