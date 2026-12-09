module

public import AEC.Section7.infra_713s_wf_sc_prod
public import AEC.Section7.general_proposition_7_5_scheme_product_free
public import AEC.Section6.infra_613s_trans

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11, successor stage: Proposition 7.5 on the all-dominated increment, then transitivity
- excerpt: aec.tex 3060 "Proposition 7.5, applied to the all-dominated increment M_{i+1}, makes x/M_{i+1} free from M_i. Transitivity makes it free from A."
- note: piece of `infra_713s_wf_claim`; general-scheme counterpart of `infra_711_successor_of_product`: `infra_713s_wf_sc_prod`, `general_proposition_7_5_scheme_product_free`, `infra_613s_trans`. Stub (Dec 8).
-/

@[expose] public section

namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Lemma 7.11, successor stage (scheme).** -/
theorem infra_713s_wf_succ (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ] (C : General.TiedListPreChain L),
        C.AllDominatedIncrement →
        ∀ (i0 : L.δ) (j : WithTop L.δ), (i0 : WithTop L.δ) ⋖ j →
          C.FreeAt i0 → C.Claim (i0 : WithTop L.δ) → C.Claim j := by
  sorry

end
end AEC
