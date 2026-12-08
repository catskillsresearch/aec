module

public import AEC.Section6.ProductTiedScheme

/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme
- step: associativity, for the actual `μ`-types (intermediate products `μ`-types)
- excerpt: aec.tex 2733 "Finite products associate"
- note: any-scheme port of the single-model `infra_612_tied_assoc_copies` (`AEC/Section6/ProductTied.lean`, clause of `proposition_6_12`); arities `< μ` (bounded at the smallest level, 2733), as in `general_theorem_6_10_scheme`. Piece of `general_proposition_6_12_scheme`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 6.12 (any scheme): associativity, for the actual `μ`-types (intermediate products `μ`-types).** -/
theorem infra_612s_assoc {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : TupleOver K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∀ (r : TupleOver K S W hμ A), r.ν = μ → #r.idx < μ →
          ∀ (pq qr j₁ j₂ : TupleOver K S W hμ A) (epq : p.idx ⊕ q.idx ≃ pq.idx) (eqr : q.idx ⊕ r.idx ≃ qr.idx)
            (e₁ : pq.idx ⊕ r.idx ≃ j₁.idx) (e₂ : p.idx ⊕ qr.idx ≃ j₂.idx),
            General.IsProductTied p q pq epq → General.IsProductTied pq r j₁ e₁ →
            General.IsProductTied q r qr eqr → General.IsProductTied p qr j₂ e₂ →
            pq.ν = μ → qr.ν = μ →
            ∀ (j'₁ j'₂ : TupleOver K S W hμ A) (r₁ : j'₁.idx ≃ j₁.idx) (r₂ : j'₂.idx ≃ j₂.idx),
            SameGaloisType j₁ j'₁ (Equiv.refl j₁.idx) r₁ →
            SameGaloisType j₂ j'₂ (Equiv.refl j₂.idx) r₂ → j'₁.ν = μ → j'₂.ν = μ →
            SameGaloisType j'₁ j'₂
              ((r₁.trans e₁.symm).trans ((Equiv.sumCongr epq.symm (Equiv.refl _)).trans
                (Equiv.sumAssoc _ _ _)))
              ((r₂.trans e₂.symm).trans (Equiv.sumCongr (Equiv.refl _) eqr.symm))) := by
  sorry

end
end AEC
