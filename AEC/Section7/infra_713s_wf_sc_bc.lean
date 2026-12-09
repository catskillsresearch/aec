module

public import AEC.Section7.infra_713s_wf_sc_pair

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11, successor: free base change of the product x ⊗ b_i from A to M_i
- excerpt: aec.tex 3060 "The induction hypothesis applied to this tuple says that its joint type over M_i is free from A. Products lift freely by Proposition 6.12; hence x and b_i still have product over M_i." ; 2733 "Furthermore (p ⊗ q)^B = p_B ⊗ q^B."
- note: piece of `infra_713s_wf_sc_prod`; general-scheme counterpart of `infra_711_succ_base_change` (`infra_612s_base_change`). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Lemma 7.11, successor: free base change (scheme).** -/
theorem infra_713s_wf_sc_bc (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ] (C : General.TiedListPreChain L),
        C.AllDominatedIncrement →
        ∀ (i0 : L.δ) (j : WithTop L.δ) (h : (i0 : WithTop L.δ) ⋖ j), C.FreeAt i0 →
          ∀ x : TupleOver K S W hμ (C.stage ⊤), Finite x.idx → x.ν = μ → C.prodBelow x j →
            C.freeAt x (i0 : WithTop L.δ) →
            C.freeAt (infra_713s_pairUp C x i0) (i0 : WithTop L.δ) →
            General.IsProductTied
              ((x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)).restrict
                (C.step h.le) (C.step_arrow h.le))
              (General.infra_75_markOver (C.step h.le) (C.step_arrow h.le)
                (x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)) (C.mark i0 j h.lt))
              (General.infra_75_jointOver (C.step h.le) (C.step_arrow h.le)
                (x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)) (C.mark i0 j h.lt))
              (Equiv.refl _) := by
  sorry

end
end AEC
