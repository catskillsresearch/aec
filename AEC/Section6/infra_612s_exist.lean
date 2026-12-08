module

public import AEC.Section6.ProductTiedScheme

/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme
- step: existence of `p ⊗ q`
- excerpt: aec.tex 2733 "For bounded types p(x), q(y) over A, realize p in an extension B ≥ A and then realize q^B in a further extension."
- note: any-scheme port of the single-model `infra_612_tied_exists` (`AEC/Section6/ProductTied.lean`, clause of `proposition_6_12`); arities `< μ` (bounded at the smallest level, 2733), as in `general_theorem_6_10_scheme`. Piece of `general_proposition_6_12_scheme`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 6.12 (any scheme): existence of `p ⊗ q`.** -/
theorem infra_612s_exist {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : TupleOver K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∃ (joint : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx), General.IsProductTied p q joint e) := by
  sorry

end
end AEC
