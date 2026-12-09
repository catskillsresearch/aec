module

public import AEC.Section7.infra_713s_wt_defs

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: freeness of the marks: in an all-dominated pre-chain of a product-independent list each mark is free over its stage from A
- excerpt: aec.tex 3062 "At stage i, finite domination makes the actual b_i free over M_i from A: its products with finite selections of previous marks are still the original ones, since arrows preserve types."
- note: piece of `infra_713s_witness` (Lemma 7.12(1), arbitrary scheme); general-scheme counterpart of `infra_712_free_marks_statement` (Lemma 7.11 for the truncated chain, with the products from product independence). Stub (Dec 8); to be split further (Lemma 7.11 for the scheme, the products, the induction).
-/

@[expose] public section

namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **7.12(1) freeness of the marks (scheme).** -/
theorem infra_713s_wt_free (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        ∀ C : General.TiedListPreChain L, C.AllDominatedIncrement → ∀ i, C.FreeAt i := by
  sorry

end
end AEC
