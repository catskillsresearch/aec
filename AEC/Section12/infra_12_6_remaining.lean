module

public import AEC.Section12.infra_12_6_above

/-!
# Hole tip `infra_12_6_remaining`

The cardinals above the realization threshold are an unbounded class.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal Set

theorem infra_12_6_remaining (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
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
  obtain ⟨θ, hθ⟩ := infra_12_6_above K E D
  refine ⟨Ici θ, ?_, ?_⟩
  · intro κ
    refine ⟨κ ⊔ θ, ?_, ?_⟩
    · exact le_sup_left (a := κ) (b := θ)
    · rw [Set.mem_Ici]
      exact le_sup_right (a := κ) (b := θ)
  · intro μ hμ
    exact hθ μ hμ

end
end AEC
