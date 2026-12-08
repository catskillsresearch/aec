module

public import AEC.Section10.ResultsSupport

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: AEC/Section10/text.md:82
- step: Uniqueness and transitivity of free extension prove the assertion for pointed arrows.
- note: lifting clause of Proposition 10.6 (aec.tex 4066, 4070): p^B lifts freely along pointed arrows, including the permitted mixed arrows.
- excerpt: For a pointed model B at such a level, $ p_{0} $ has a unique nonalgebraic extension $ p^{B} $ over B; it is its free lift. This family lifts freely along pointed arrows, including the permitted mixed arrows. Naming further bounded data of a fixed diagram within the base does not change type computation over the whole base.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_6_pB_lift (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (W : WorkingScheme K oneVertexShape.{u}) (hW : IsWorkingPackage W)
    (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) (hPS : C.IsPointedScheme) :
    (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
      (B : W.Object μ hμ) (B' : W.Object ν hν)
      (f : SystemArrow K oneVertexShape (W.asSystem hμ B) (W.asSystem hν B'))
      (hf : W.permitted (X := B) (Y := B') f)
      (q : TupleOver K oneVertexShape.{u} W hμ B),
      Nonempty (q.idx ≃ PUnit.{u + 1}) → q.NonAlg → q.ExtendsP0 D C →
      ∃ (q' : TupleOver K oneVertexShape.{u} W hν B') (e : q.idx ≃ q'.idx),
        q'.NonAlg ∧ q'.ExtendsP0 D C ∧ IsFreeLift q q' f hf e) := by
  sorry

end
end AEC
