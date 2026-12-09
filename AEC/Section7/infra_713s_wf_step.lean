module

public import AEC.Section7.infra_713s_wf_claim
public import AEC.Section7.infra_713s_wf_products

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: one freeness step: if the marks below i are free, so is b_i
- excerpt: aec.tex 3062 "At stage i, finite domination makes the actual b_i free over M_i from A: its products with finite selections of previous marks are still the original ones, since arrows preserve types."
- note: piece of `infra_713s_wt_free`; general-scheme counterpart of `infra_712_free_step_of_products`: Lemma 7.11 (`infra_713s_wf_claim`) at stage `i` with `x = bᵢ` (`markTuple`), products by `infra_713s_wf_products`. Stub (Dec 8).
-/

@[expose] public section

namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **7.12(1) one freeness step (scheme).** -/
theorem infra_713s_wf_step (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L →
        ∀ C : General.TiedListPreChain L, C.AllDominatedIncrement →
          ∀ i : L.δ, (∀ k, k < i → C.FreeAt k) → C.FreeAt i := by
  sorry

end
end AEC
