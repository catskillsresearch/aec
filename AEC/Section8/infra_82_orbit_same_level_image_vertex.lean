module

public import AEC.Section8.infra_82_orbit_same_level_image_test

/-!
A nonempty bounded list in a scheme with at least one vertex is carried to the same orbit by a
same-level marked arrow when its joint with the mark is the tied free extension and an isolating
fragment has been matched on the bases. The type-joints of the two image lists agree; the pair
orbit is `infra_82_orbit_same_level_image_test`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_orbit_same_level_image_vertex {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (hv : Nonempty S.Vertex) :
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
  refine ⟨0, ?_⟩
  intro M N f _hMR _hθ hlev ι t₁ t₂ hι hne horb htied γ Z e hfrag he hbij hmatch
  obtain ⟨α, hαb, hαX, hαY, hαt⟩ := horb
  have hfin : Finite M.bIdx :=
    Finite.of_equiv _ (M.realEq.trans (P.arity M.hμ M.X)).symm
  have hbIdx : #M.bIdx < M.μ :=
    (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite M.μ M.hμ)
  have hγ : #γ < M.μ := hfrag.1
  have hbι : #(M.bIdx ⊕ ι) < M.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite M.μ M.hμ) hbIdx hι
  have hb : #((M.bIdx ⊕ ι) ⊕ γ) < M.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite M.μ M.hμ) hbι hγ
  obtain ⟨eα, heα, hmap, hD⟩ :=
    infra_82_image_type_diagram hlev f α hαb t₁ t₂ hαt Z hb
  exact infra_82_orbit_same_level_image_test W P hpack harr hiso hv M N f hlev
    t₁ t₂ hι hne α hαb hαX hαY hαt htied Z e hfrag he hbij hmatch eα heα hmap hD

end
end AEC
