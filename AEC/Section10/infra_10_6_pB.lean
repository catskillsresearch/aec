module

public import AEC.Section10.ResultsSupport

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: AEC/Section10/text.md:82
- step: For a pointed model B at such a level, $ p_{0} $ has a unique nonalgebraic extension $ p^{B} $ over B; it is its free lift.
- excerpt: For a pointed model B at such a level, $ p_{0} $ has a unique nonalgebraic extension $ p^{B} $ over B; it is its free lift. This family lifts freely along pointed arrows, including the permitted mixed arrows. Naming further bounded data of a fixed diagram within the base does not change type computation over the whole base.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_6_pB (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (W : WorkingScheme K oneVertexShape.{u}) (hW : IsWorkingPackage W) :
    ∃ (μ₀ : Cardinal.{u}) (hμ₀ : μ₀ ∈ W.eligible) (X₀ : W.Object μ₀ hμ₀)
      (p₀ : TupleOver K oneVertexShape.{u} W hμ₀ X₀),
      Nonempty (p₀.idx ≃ PUnit.{u + 1}) ∧
      (∀ i (x : ((W.asSystem hμ₀ X₀).obj (p₀.val i).1).carrier),
        p₀.incl.onVertex (p₀.val i).1 x ≠ (p₀.val i).2) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
        (f : SystemArrow K oneVertexShape (W.asSystem hμ₀ X₀) (W.asSystem hμ B))
        (hf : W.permitted (X := X₀) (Y := B) f)
        (q : TupleOver K oneVertexShape.{u} W hμ B) (e : p₀.idx ≃ q.idx),
        (∀ j (y : ((W.asSystem hμ B).obj (q.val j).1).carrier),
          q.incl.onVertex (q.val j).1 y ≠ (q.val j).2) →
        IsFreeLift p₀ q f hf e) ∧
      (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
        (B : W.Object μ hμ) (B' : W.Object ν hν)
        (f : SystemArrow K oneVertexShape (W.asSystem hμ B) (W.asSystem hν B'))
        (hf : W.permitted (X := B) (Y := B') f)
        (q : TupleOver K oneVertexShape.{u} W hμ B) (eB : p₀.idx ≃ q.idx)
        (fB : SystemArrow K oneVertexShape (W.asSystem hμ₀ X₀) (W.asSystem hμ B))
        (hfB : W.permitted (X := X₀) (Y := B) fB),
        IsFreeLift p₀ q fB hfB eB →
        ∃ (q' : TupleOver K oneVertexShape.{u} W hν B') (e : q.idx ≃ q'.idx),
          (∀ j (y : ((W.asSystem hν B').obj (q'.val j).1).carrier),
            q'.incl.onVertex (q'.val j).1 y ≠ (q'.val j).2) ∧
          IsFreeLift q q' f hf e) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
        (q₁ q₂ : TupleOver K oneVertexShape.{u} W hμ B) (e : q₁.idx ≃ q₂.idx),
        (∀ j (y : ((W.asSystem hμ B).obj (q₁.val j).1).carrier),
          q₁.incl.onVertex (q₁.val j).1 y ≠ (q₁.val j).2) →
        (∀ j (y : ((W.asSystem hμ B).obj (q₂.val j).1).carrier),
          q₂.incl.onVertex (q₂.val j).1 y ≠ (q₂.val j).2) →
        SameGaloisType q₁ q₂ e (Equiv.refl q₂.idx)) := by
  sorry

end
end AEC
