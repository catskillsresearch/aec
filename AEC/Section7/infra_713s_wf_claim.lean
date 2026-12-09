module

public import AEC.Section7.infra_713s_wf_first
public import AEC.Section7.infra_713s_wf_limit
public import AEC.Section7.infra_713s_wf_succ

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11 on a pre-chain: the induction over the stages
- excerpt: aec.tex 3058 "Lemma 7.11. Suppose (M_i)_{i ≤ δ} is an all-dominated-increment chain over A for finite tuples (b_i)_{i < δ}. If a finite tuple x in an actual coupling has product over A with every finite selection of the accumulated b_i, then tp(x/M_δ) is free from A." ; 3060 "Induct on the stage."
- note: piece of `infra_713s_wt_free`; general-scheme counterpart of `claim_all` / `infra_711_at_level`, from `infra_713s_wf_first`, `infra_713s_wf_succ`, `infra_713s_wf_limit` by well-founded induction. Stub (Dec 8).
-/

@[expose] public section

namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Lemma 7.11 (scheme, pre-chain form).** -/
theorem infra_713s_wf_claim (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ] (C : General.TiedListPreChain L),
        C.AllDominatedIncrement →
        ∀ j : WithTop L.δ, (∀ i : L.δ, (i : WithTop L.δ) < j → C.FreeAt i) → C.Claim j := by
  sorry

end
end AEC
