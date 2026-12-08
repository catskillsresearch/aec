module

public import AEC.Section6.infra_61s_profile_embed

/-!
- result: Lemma 6.1 (parameter orbits for a scheme), general working scheme
- step: one profile over the parameter support gives one diagram over the parameters
- excerpt: aec.tex 2105 "On term lists diagrams are natural: they depend only on labels and the order and equality pattern of all positions used, including in comparisons between eligible levels."; 2578 "there are at most χ diagrams of σ-tuples over a fixed parameter tuple".
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_61s_same_profile_diag {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (Pd : TermPresentationData W) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I = μ) {ι ρ : Type u} (hα : #(ι ⊕ ρ) < μ)
    (tx ty : ι → Σ v, SupportTerm (Pd.fs.Lab v) (Pd.fs.arity v) I)
    (tc : ρ → Σ v, SupportTerm (Pd.fs.Lab v) (Pd.fs.arity v) I)
    (h : orbTermProfile Pd.fs (orbTermSupport tc) tx = orbTermProfile Pd.fs (orbTermSupport tc) ty) :
    W.DiagramEq (X := Pd.pres hμ I hI) (Y := Pd.pres hμ I hI)
      (orbTermList Pd hμ I hI (Sum.elim tx tc)) (orbTermList Pd hμ I hI (Sum.elim ty tc)) := by
  sorry

end
end AEC
