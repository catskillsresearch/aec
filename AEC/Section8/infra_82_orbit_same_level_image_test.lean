module

public import AEC.Section8.infra_82_base_homogeneity
public import AEC.Section8.infra_82_joint_ext
public import AEC.Section8.infra_82_mark_type_iso_general
public import AEC.Section8.infra_82_mixed_preserve_test
public import AEC.Section8.infra_82_mixed_preserve_compute
public import AEC.Section7.infra_72s_mixed_isolated
public import AEC.Section7.infra_72s_mi_over_A
public import AEC.Section7.infra_79s_galois_trans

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

/-- Lemma 8.2 proof, same level (aec.tex 3327): "Choose bounded approximation lists in the old base
computing this joint type and its mark marginal at the needed testing arities, and include the base
entries of t. An isomorphism of the two bases matching these lists exists by bounded diagram
homogeneity in C. The approximation calculation and the testing bound show that it transports the
whole joint type. The first part of the Lemma gives an isomorphism of the pairs taking the old tuple
to its image." The image joint `(b, f t₁)` is the free extension of `tp(b, t₁/M.X)` (`htied`), so the
pushed list `f Z` computes it (Lemma 7.2 "Moreover", mixed form, 2827-2830, `infra_72s_mixed_isolated`,
with the mark marginal `hFree`); the automorphism `eα` of `N.X` matching the lists preserves the
prescribed type of the mark (Definition 8.1, 3303 "The assignment commutes with isomorphisms") and the
diagram over `f Z` (`hD`), hence the whole joint type; the base entries follow, and the first part of
the Lemma (`infra_82_mixed_preserve_test` at the level of `N`) gives the pair isomorphism.
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): the stub had no level hypothesis, so neither
Lemma 7.2's closure refinement (2816 "at sufficiently closed eligible levels") nor the pair test could
be applied. It now returns an eligible subclass `T` of `R`, takes `[CategoricalUnbounded K]`, the
Section 8 standing assumptions `hord : IsOrdinaryScheme W` and `hElig` (aec.tex 3301 "Throughout this
Section, C is a working scheme whose arrows are precisely the componentwise strong embeddings
preserving its specified maps and distinguished data. In particular, there is no additional condition
on intersections or on bases"; "An unbounded output class is asserted under the eligible-subclass
hypothesis of Convention 5.3"), and the mark marginal `hFree` (3327 "The prescribed type of the mark
in the second base is the free extension of its type in the first base"), which the caller
`infra_82_orbit_same_level_above` already derives. -/
theorem infra_82_orbit_same_level_image_test {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso)
    (hord : IsOrdinaryScheme W) (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
    ∀ (_hv : Nonempty S.Vertex) (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
    M.μ ∈ T → M.μ = N.μ →
    ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)),
    #ι < M.μ → Nonempty ι →
    ∀ (α : MarkedArrow K S W P M M), α.markMap = Equiv.refl _ →
    (∀ v, Function.Bijective (α.onX.onVertex v)) →
    (∀ v, Function.Bijective (α.onY.onVertex v)) →
    (∀ i, α.onY.mapOcc (t₁ i) = t₂ i) →
    AEC.General.IsTiedFreeMixed f.onX (asTuple M.incl M.incl_arrow M.b)
      (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k))) (Equiv.refl M.bIdx) →
    AEC.General.IsTiedFreeMixed f.onX
      (asTuple M.incl M.incl_arrow (seqJoint M.b t₁))
      (asTuple N.incl N.incl_arrow
        (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i))))
      (Equiv.refl (M.bIdx ⊕ ι)) →
    ∀ {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M.hμ M.X))
      (_e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
    IsIsolatingFragment
      (asTuple M.incl M.incl_arrow (seqJoint M.b t₁))
      (Equiv.refl (M.bIdx ⊕ ι)) Z →
    W.permitted (X := M.X) (Y := N.X) _e →
    (∀ v, Function.Bijective (_e.onVertex v)) →
    (∀ j, _e.mapOcc (Z j) = f.onX.mapOcc (Z j)) →
    ∀ (eα : SystemArrow K S (W.asSystem N.hμ N.X) (W.asSystem N.hμ N.X))
      (heα : W.IsStructIso (X := N.X) (Y := N.X) eα),
    (∀ j, eα.mapOcc (f.onX.mapOcc (Z j)) = f.onX.mapOcc (α.onX.mapOcc (Z j))) →
    W.DiagramEq (X := N.Y) (Y := N.Y)
      (typeJoint (p := asTuple N.incl N.incl_arrow
          (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i))))
        (fun j => f.onX.mapOcc (Z j)))
      (typeJoint (p := asTuple (SystemArrow.comp eα N.incl)
          (W.comp eα N.incl (W.structural_iso N.X N.X eα heα) N.incl_arrow)
          (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₂ i))))
        (fun j => f.onX.mapOcc (Z j))) →
    PairOrbitEq N N (Equiv.refl _) (fun i => f.onY.mapOcc (t₁ i))
      (fun i => f.onY.mapOcc (t₂ i)) := by
  sorry

end
end AEC
