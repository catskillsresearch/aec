module

public import AEC.Section7.infra_713s_wt_succ
public import AEC.Section7.infra_713s_wt_limit

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the pre-chain recursion: an all-dominated-increment pre-chain inside a common ambient with the list
- excerpt: aec.tex 3062 "For the first assertion, maintain a common ambient containing the original list and the already constructed witnessing chain. ... At limits take the coherent unions. ... the chain has the stipulated total size."
- note: piece of `infra_713s_witness` (Lemma 7.12(1), arbitrary scheme); general-scheme counterpart of `infra_712_prechain_statement`. Stub (Dec 8): successors by `infra_713s_wt_succ`, limits by `infra_713s_wt_limit`, by well-founded recursion along `WithTop L.δ`.
-/

@[expose] public section

namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **7.12(1) pre-chain (scheme).** -/
theorem infra_713s_wt_prechain (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        #(Σ i, L.indexAt i) < μ →
        ∃ C : General.TiedListPreChain L, C.AllDominatedIncrement := by
  sorry

end
end AEC
