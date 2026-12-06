module

public import AEC.Section12.ResultsSupport

/-!
Let E(J) be a pointed K-presentation of cardinality µ at a sufficiently closed uniform level. Let V ⊆ J be a convex substrip of cardinality µ. An unoccupied convex strip realizes a placed comparison inside the original presentation.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_6_above (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ →
      ∀ {J Jstar : Type u} [LinearOrder J] [LinearOrder Jstar]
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
