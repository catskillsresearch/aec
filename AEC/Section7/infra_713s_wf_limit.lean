module

public import AEC.Section7.infra_713s_wf_defs
public import AEC.Section6.infra_613s_local
public import AEC.Section6.infra_613s_trans

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11, limit stage: local character for the finite tuple, the induction hypothesis and transitivity
- excerpt: aec.tex 3062 "At a limit j, local character for the finite tuple x gives a proper stage i < j from which x/M_j is free. The induction hypothesis and transitivity give freeness from A."
- note: piece of `infra_713s_wf_claim`; general-scheme counterpart of `claim_limit` / `infra_711_limit` (Proposition 6.13 on the stages below `j`: `infra_613s_local`, `infra_613s_trans`). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Lemma 7.11, limit stage (scheme).** -/
theorem infra_713s_wf_limit (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ] (C : General.TiedListPreChain L) (j : WithTop L.δ),
        (∀ i, ¬ i ⋖ j) → (∃ i, i < j) → (∀ i, i < j → C.Claim i) → C.Claim j := by
  sorry

end
end AEC
