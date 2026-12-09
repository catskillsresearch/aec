module

public import AEC.Section7.infra_713s_wf_defs

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11, first stage: the claim at the first stage M_0 = A
- excerpt: aec.tex 3060 "Induct on the stage." ; 3053 "A witnessing chain is a continuous chain (M_i)_{i ≤ δ} of objects, with M_0 = A"
- note: piece of `infra_713s_wf_claim`; general-scheme counterpart of `claim_first` (`infra_711_tiedFree_of_bijective`). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Lemma 7.11, first stage (scheme).** -/
theorem infra_713s_wf_first {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X : W.Object μ hμ} {L : TupleList W hμ X} [LinearOrder L.δ]
    (C : General.TiedListPreChain L) (j : WithTop L.δ) (hmin : ∀ k, j ≤ k) : C.Claim j := by
  sorry

end
end AEC
