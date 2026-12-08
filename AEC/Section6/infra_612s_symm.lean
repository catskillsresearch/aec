module

public import AEC.Section6.ProductTiedScheme

/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme
- step: symmetry, for the actual `μ`-types
- excerpt: aec.tex 2733 "Binary products are symmetric, with the indicated permutation of coordinates."
- note: any-scheme port of the single-model `infra_612_tied_symm_copies` (`AEC/Section6/ProductTied.lean`, clause of `proposition_6_12`); arities `< μ` (bounded at the smallest level, 2733), as in `general_theorem_6_10_scheme`. Piece of `general_proposition_6_12_scheme`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 6.12 (any scheme): symmetry, for the actual `μ`-types.** -/
theorem infra_612s_symm {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : TupleOver K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∀ (j₁ j₂ : TupleOver K S W hμ A) (e₁ : p.idx ⊕ q.idx ≃ j₁.idx) (e₂ : q.idx ⊕ p.idx ≃ j₂.idx),
          General.IsProductTied p q j₁ e₁ → General.IsProductTied q p j₂ e₂ →
          ∀ (j'₁ j'₂ : TupleOver K S W hμ A) (r₁ : j'₁.idx ≃ j₁.idx) (r₂ : j'₂.idx ≃ j₂.idx),
            SameGaloisType j₁ j'₁ (Equiv.refl j₁.idx) r₁ →
            SameGaloisType j₂ j'₂ (Equiv.refl j₂.idx) r₂ → j'₁.ν = μ → j'₂.ν = μ →
            SameGaloisType j'₁ j'₂ (r₁.trans e₁.symm)
              ((r₂.trans e₂.symm).trans (Equiv.sumComm _ _))) := by
  sorry

end
end AEC
