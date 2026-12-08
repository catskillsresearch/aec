module

public import AEC.Section6.ProductTiedScheme

/-!
- result: Proposition 6.12 (products of bounded types), arbitrary working scheme
- step: finite products commute with coordinate projections
- excerpt: aec.tex 2733 "Finite products associate, are permutation invariant, and commute with coordinate projections."
- note: any-scheme port of the single-model `infra_612_tied_finite_proj_level (via copies)` (`AEC/Section6/ProductTied.lean`, clause of `proposition_6_12`); arities `< μ` (bounded at the smallest level, 2733), as in `general_theorem_6_10_scheme`. Piece of `general_proposition_6_12_scheme`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 6.12 (any scheme): finite products commute with coordinate projections.** -/
theorem infra_612s_proj {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q : TupleOver K S W hμ A), p.ν = μ → q.ν = μ → #p.idx < μ → #q.idx < μ →
        (∀ (n m : ℕ) (b : Fin n → TupleOver K S W hμ A), (∀ i, (b i).ν = μ ∧ #(b i).idx < μ) →
          ∀ (s : Fin m ↪ Fin n) (j j' : TupleOver K S W hμ A)
            (E : (Σ i, (b i).idx) ≃ j.idx) (E' : (Σ i, (b (s i)).idx) ≃ j'.idx),
            General.IsFiniteProductTiedLevel n b j E →
            General.IsFiniteProductTiedLevel m (fun i => b (s i)) j' E' →
            ∀ (jc jc' : TupleOver K S W hμ A) (r : jc.idx ≃ j.idx) (r' : jc'.idx ≃ j'.idx),
            SameGaloisType j jc (Equiv.refl j.idx) r →
            SameGaloisType j' jc' (Equiv.refl j'.idx) r' → jc.ν = μ → jc'.ν = μ →
            SameGaloisType
              (jc.reindex (fun t : (Σ i, (b (s i)).idx) => r.symm (E ⟨s t.1, t.2⟩))) jc'
              (Equiv.refl _) (r'.trans E'.symm)) := by
  sorry

end
end AEC
