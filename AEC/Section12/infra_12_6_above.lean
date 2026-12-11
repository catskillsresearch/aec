module

public import AEC.Section12.ResultsSupport

/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: AEC/Section12/text.md:94
- step: Let E(J) be a pointed K-presentation of cardinality µ at a sufficiently closed uniform level.
- excerpt: Let E(J) be a pointed K-presentation of cardinality µ at a sufficiently closed uniform level. Let V ⊆ J be a convex substrip of cardinality µ. Let B ⊆ E(J) be a permitted parameter layout, with chosen representations of all its entries using positions in J \ V. Include the fixed point data among these represented parameters.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_6_above (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) :
    ∃ T : Set Cardinal.{u}, (∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧
      ∀ μ ∈ T, ∀ {J Jstar : Type u} [LinearOrder J] [LinearOrder Jstar]
        [Nonempty J] [Nonempty Jstar] (incl : J ↪o Jstar) (V : Set J),
        #J = μ → V.OrdConnected → #V = μ →
        ∀ {α : Type u} (σ : Cardinal.{u}), #α ≤ σ → σ < μ →
        ∀ (zStar : α → SupportTerm E.lab E.arity Jstar) (old : Set α),
          (∀ i ∈ old, ∃ t : SupportTerm E.lab E.arity J, (∀ a, t.pos a ∉ V) ∧
            zStar i = SupportTerm.along incl t) →
          ∃ z : α → SupportTerm E.lab E.arity J,
            (∀ i ∈ old, zStar i = SupportTerm.along incl (z i)) ∧
            ∀ {ι : Type u} (q : ι → SupportTerm E.lab E.arity J), (∀ k a, (q k).pos a ∉ V) →
              ∀ (κ : Cardinal.{u}) (hq : #(α ⊕ ι) ≤ κ), κ < μ →
                SameNaturalDiagram K E D κ hq
                  (Sum.elim z q) (Sum.elim zStar (fun k => SupportTerm.along incl (q k))) := by
  sorry

end
end AEC
