module

public import AEC.Section7.GeneralPackage

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: an isolated type is isolated by a fragment of size at most h(σ)
- excerpt: aec.tex 2852 "Proposition 7.3. There is a bound function h, depending only on the fixed
  working scheme, with the following property. Put σ = |u, c| + ℵ_0. At sufficiently closed
  eligible levels, precisely one of the following alternatives holds for q = tp(u, c/A): 1. q is
  isolated relative to u by a fragment of size at most h(σ); 2. there are an extension A ≤ B at
  the same level and an extension q_B of q such that q_B ≠ q_{B^fr}, q_B ↾ u = tp(u/A)_{B^fr}."
- note: the uniform-fragment consequence of Prop 7.3 used by Lemma 7.6 (2914 "By Proposition 7.3,
  choose a large-base isolating fragment W ⊆ B with |W| ≤ h(|u, c| + ℵ_0)"): a relatively isolated
  q is not in alternative 2, so it is in alternative 1. `general_proposition_7_3` (GeneralPackage)
  states only a weak dichotomy (untied marginal, extension along the host), which does not give
  this; single-model source `infra_73_uniform_of_block` (AltTwoTied.lean, block restriction).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Prop 7.3, uniform fragment (any scheme).** -/
theorem infra_73s_uniform_fragment {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ h : Cardinal.{u} → Cardinal.{u}, ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : TupleOver K S W hμ A)
        {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        q.ν = μ → #q.idx < μ → IsRelativelyIsolated q e →
        ∃ (ι : Type u) (Z : ι → Occurrence K S (W.asSystem hμ A)),
          #ι ≤ h (#q.idx + ℵ₀) ∧ IsIsolatingFragment q e Z := by
  sorry

end
end AEC
