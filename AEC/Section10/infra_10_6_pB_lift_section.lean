module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.infra_10_6_pB_testing
public import AEC.Section10.infra_10_6_pB_restrict

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: AEC/Section10/text.md:82
- step: The restriction of p^{B'} along a pointed arrow B → B' (computed in a section at B's level, aec.tex 2802) is p^B.
- note: lifting clause of Proposition 10.6 (aec.tex 4070 'Uniqueness and transitivity of free extension prove the assertion for pointed arrows'): the restriction of the nonalgebraic extension over B' to B is a nonalgebraic extension of p₀ over B, so it is p^B by uniqueness (infra_10_6_pB_testing)
- excerpt: For a pointed model B at such a level, $ p_{0} $ has a unique nonalgebraic extension $ p^{B} $ over B; it is its free lift. This family lifts freely along pointed arrows, including the permitted mixed arrows.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 10.6, lifting clause: restriction** (aec.tex 4070 "Uniqueness and transitivity of
free extension prove the assertion for pointed arrows"). A nonalgebraic extension `q'` of `p₀` over
`B'` restricts along a pointed arrow `f : B → B'`, in a section at the level of `B` (aec.tex 2802 "A
type over an object at a smaller eligible level is computed in a section of that level"), to a
nonalgebraic extension of `p₀` over `B`; by uniqueness it has the Galois type of `q`. -/
theorem infra_10_6_pB_lift_section (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (W : WorkingScheme K oneVertexShape.{u}) (hW : IsWorkingPackage W)
    (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) (hPS : C.IsPointedScheme) :
    ∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
      (B : W.Object μ hμ) (B' : W.Object ν hν)
      (f : SystemArrow K oneVertexShape (W.asSystem hμ B) (W.asSystem hν B'))
      (hf : W.permitted (X := B) (Y := B') f)
      (q : TupleOver K oneVertexShape.{u} W hμ B) (q' : TupleOver K oneVertexShape.{u} W hν B')
      (e : q.idx ≃ q'.idx),
      Nonempty (q.idx ≃ PUnit.{u + 1}) → q.ν = μ → q'.ν = ν → q.NonAlg → q'.NonAlg →
      q.ExtendsP0 D C → q'.ExtendsP0 D C →
      ∃ (r : TupleOver K oneVertexShape.{u} W hμ B) (er : r.idx ≃ q'.idx),
        TupleOver.SectionRestrictOf f q' r er ∧ SameGaloisType q r (e.trans er.symm) (Equiv.refl r.idx) := by
  sorry

end
end AEC
