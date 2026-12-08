module

public import AEC.Section8.infra_82_base_homogeneity

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: AEC/Section8/text.md:30
- step: The first part of the Lemma gives an isomorphism of the pairs taking the old tuple to its image.
- excerpt: The approximation calculation and the testing bound show that it transports the whole joint type. The first part of the Lemma gives an isomorphism of the pairs taking the old tuple to its image.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_orbit_same_level_image_test {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso)
    (_hv : Nonempty S.Vertex)
    (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N)
    (hlev : M.μ = N.μ)
    {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y))
    (_hι : #ι < M.μ) (_hne : Nonempty ι)
    (α : MarkedArrow K S W P M M) (hαb : α.markMap = Equiv.refl _)
    (_hαX : ∀ v, Function.Bijective (α.onX.onVertex v))
    (_hαY : ∀ v, Function.Bijective (α.onY.onVertex v))
    (hαt : ∀ i, α.onY.mapOcc (t₁ i) = t₂ i)
    (_htied : AEC.General.IsTiedFreeMixed f.onX
      (asTuple M.incl M.incl_arrow (seqJoint M.b t₁))
      (asTuple N.incl N.incl_arrow
        (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i))))
      (Equiv.refl (M.bIdx ⊕ ι)))
    {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M.hμ M.X))
    (_e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X))
    (_hfrag : IsIsolatingFragment
      (asTuple M.incl M.incl_arrow (seqJoint M.b t₁))
      (Equiv.refl (M.bIdx ⊕ ι)) Z)
    (_he : W.permitted (X := M.X) (Y := N.X) _e)
    (_hbij : ∀ v, Function.Bijective (_e.onVertex v))
    (_hmatch : ∀ j, _e.mapOcc (Z j) = f.onX.mapOcc (Z j))
    (eα : SystemArrow K S (W.asSystem N.hμ N.X) (W.asSystem N.hμ N.X))
    (heα : W.IsStructIso (X := N.X) (Y := N.X) eα)
    (_hmap : ∀ j, eα.mapOcc (f.onX.mapOcc (Z j)) = f.onX.mapOcc (α.onX.mapOcc (Z j)))
    (_hD : W.DiagramEq (X := N.Y) (Y := N.Y)
      (typeJoint (p := asTuple N.incl N.incl_arrow
          (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i))))
        (fun j => f.onX.mapOcc (Z j)))
      (typeJoint (p := asTuple (SystemArrow.comp eα N.incl)
          (W.comp eα N.incl (W.structural_iso N.X N.X eα heα) N.incl_arrow)
          (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₂ i))))
        (fun j => f.onX.mapOcc (Z j)))) :
    PairOrbitEq N N (Equiv.refl _) (fun i => f.onY.mapOcc (t₁ i))
      (fun i => f.onY.mapOcc (t₂ i)) := by
  sorry

end
end AEC
