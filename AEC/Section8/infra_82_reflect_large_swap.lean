module

public import AEC.Section8.Lemma82StepsSupport
public import AEC.Section8.infra_82_mark_tied_general
public import AEC.Section8.infra_82_joint_ext
public import AEC.Section8.infra_82_mark_type_iso_general
public import AEC.Section7.infra_72s_mixed_isolated
public import AEC.Section7.infra_72s_mi_over_A
public import AEC.Section7.infra_79s_galois_trans
public import AEC.Section7.infra_79s_tied_congr

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: AEC/Section8/text.md:36
- step: Each list computes the free extension of its small type there.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Lemma 8.2 proof, reflection (aec.tex 3333): "Match that test upstairs over both approximation
lists. Each list computes the free extension of its small type there". The image joint
`(b, f t)` over the large base `N.X` is the free extension of `tp(b, t/M.X)` (Lemma 7.2, mixed form,
3329 "Their joint types with the marks lift freely by the mixed-level form of Lemma 7.2"), so the
pushed small approximation list `f Z₂` computes it (Lemma 7.2 "Moreover", 2827-2830 "Moreover this
type is isolated relative to u, using the same isolating fragment as q. The second assertion also
holds when A is at a smaller eligible level than B"). Consequently two bounded lists `L`, `L'` of
`N.X` with one diagram over `f Z₂` have one diagram together with the image joint: underlying
homogeneity (Definition 5.2(3)) gives an automorphism of `N.X` fixing `f Z₂` and taking `L` to `L'`;
it preserves the prescribed type of the mark (Definition 8.1, 3303 "The assignment commutes with
isomorphisms") and the diagram over `f Z₂`, hence the whole joint type.
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): new stub isolating the "each list computes"
sentence of 3333 for the second approximation list; the classes are the closure refinements of
Lemma 7.2 (2816 "at sufficiently closed eligible levels") and Theorem 6.6 amalgamation (2643). -/
theorem infra_82_reflect_large_swap {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W) (hpack : IsWorkingPackage W)
    (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ T → N.μ ∈ T → M.μ < N.μ →
        ∀ {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
        ∀ {γ₂ : Type u} (Z₂ : γ₂ → Occurrence K S (W.asSystem M.hμ M.X)),
          IsIsolatingFragment (asTuple M.incl M.incl_arrow (seqJoint M.b t))
            (Equiv.refl (M.bIdx ⊕ ι)) Z₂ →
        ∀ {γ : Type u} (L L' : γ → Occurrence K S (W.asSystem N.hμ N.X)), #γ < M.μ →
          W.DiagramEq (X := N.X) (Y := N.X)
            (Sum.elim (fun j => f.onX.mapOcc (Z₂ j)) L)
            (Sum.elim (fun j => f.onX.mapOcc (Z₂ j)) L') →
          W.DiagramEq (X := N.Y) (Y := N.Y)
            (typeJoint (p := asTuple N.incl N.incl_arrow
              (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i)))) L)
            (typeJoint (p := asTuple N.incl N.incl_arrow
              (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i)))) L') := by
  sorry

end
end AEC
