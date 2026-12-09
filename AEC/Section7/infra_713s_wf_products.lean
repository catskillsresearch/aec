module

public import AEC.Section7.infra_713s_wp_list
public import AEC.Section7.infra_713s_wp_transfer

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the products of a mark with finite selections of earlier marks, from product independence
- excerpt: aec.tex 3062 "At stage i, finite domination makes the actual b_i free over M_i from A: its products with finite selections of previous marks are still the original ones, since arrows preserve types."
- note: piece of `infra_713s_wf_step`; general-scheme counterpart of `infra_712_products` (Lemma712Products.lean: level copies of the partial products, Proposition 6.12 symmetry/associativity). Stub (Dec 8), split: `infra_713s_wp_list` (products in the list) and `infra_713s_wp_transfer` (transfer to the chain marks); the remaining glue is the counterpart of `infra_712_products_of_L` (marks and entries coincide in the top through `mark_spec`, `mark_step`, `comm_A`).
-/

@[expose] public section

namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **7.12(1) products below a mark (scheme).** -/
theorem infra_713s_wf_products (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L →
        ∀ (C : General.TiedListPreChain L) (i : L.δ), C.prodBelow (C.markTuple i) (i : WithTop L.δ) := by
  sorry

end
end AEC
