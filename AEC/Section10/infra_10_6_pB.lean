module

public import AEC.Section10.ResultsSupport

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: AEC/Section10/text.md:82
- step: For a pointed model B at such a level, $ p_{0} $ has a unique nonalgebraic extension $ p^{B} $ over B; it is its free lift.
- note: stated for the pointed scheme of Proposition 10.6 (aec.tex:4066), with `p₀` from `D` (`D.M0`, `D.realizes`): only tuples over pointed objects at its levels whose entries realize `p₀` over the indicated copy. It was stated for an arbitrary working package with an unrelated `p₀`, and claimed every nonalgebraic singleton is a free lift of it, which the paper does not claim.
- excerpt: For a pointed model B at such a level, $ p_{0} $ has a unique nonalgebraic extension $ p^{B} $ over B; it is its free lift. This family lifts freely along pointed arrows, including the permitted mixed arrows. Naming further bounded data of a fixed diagram within the base does not change type computation over the whole base.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_6_pB (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (W : WorkingScheme K oneVertexShape.{u}) (hW : IsWorkingPackage W)
    (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) :
    -- existence of `p^B` over each pointed object
    (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ),
      ∃ q : TupleOver K oneVertexShape.{u} W hμ B,
        Nonempty (q.idx ≃ PUnit.{u + 1}) ∧ q.NonAlg ∧ q.ExtendsP0 D C) ∧
    -- uniqueness of the nonalgebraic extension of `p₀` over the whole base
    (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
      (q₁ q₂ : TupleOver K oneVertexShape.{u} W hμ B) (e : q₁.idx ≃ q₂.idx),
      Nonempty (q₁.idx ≃ PUnit.{u + 1}) →
      q₁.NonAlg → q₂.NonAlg → q₁.ExtendsP0 D C → q₂.ExtendsP0 D C →
      SameGaloisType q₁ q₂ e (Equiv.refl q₂.idx)) ∧
    -- the family lifts freely along pointed arrows, including permitted mixed arrows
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
