module

public import AEC.Section7.infra_72_tied_of_isolated_scheme

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: exhaustiveness: without a fragment of size at most h(σ) the second alternative holds
- excerpt: aec.tex 2852 "Proposition 7.3. There is a bound function h, depending only on the fixed
  working scheme, with the following property. Put σ = |u, c| + ℵ_0. At sufficiently closed
  eligible levels, precisely one of the following alternatives holds for q = tp(u, c/A): 1. q is
  isolated relative to u by a fragment of size at most h(σ); 2. there are an extension A ≤ B at
  the same level and an extension q_B of q such that q_B ≠ q_{B^fr}, q_B ↾ u = tp(u/A)_{B^fr}."
- proof: aec.tex 2866-2878 (block restriction): "Present A = F(I) on a well-order of the level
  cardinality µ. We may choose I to have more than σ disjoint consecutive blocks ... Let J_0 consist
  of the supports of the approximation lists, together with an initial segment of order type χ^+ in
  every candidate block ... If Z_0 isolates q, we have the first alternative. Suppose it does not.
  ... Set A_* = F(J_0 ∪ J) ≤ A ... The restrictions of q^0 and q^1 to A_* are equal ... Transport
  the inclusion A_* ≤ A along f ... This is the second alternative."
- note: piece of `general_proposition_7_3`; single-model source `infra_73_block_restriction`
  (BlockRestriction.lean) and `infra_73_alt2_tied` (AltTwoTied.lean). Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Prop 7.3, exhaustiveness (any scheme).** -/
theorem infra_73s_alt2_exists {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ h : Cardinal.{u} → Cardinal.{u}, ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : TupleOver K S W hμ A)
        {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        q.ν = μ → #q.idx < μ →
        ¬ (∃ (ι : Type u) (Z : ι → Occurrence K S (W.asSystem hμ A)),
          #ι ≤ h (#q.idx + ℵ₀) ∧ IsIsolatingFragment q e Z) →
        (∃ (B : W.Object μ hμ) (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
          (hf : W.permitted (X := A) (Y := B) f) (qB : TupleOver K S W hμ B)
          (eB : q.idx ≃ qB.idx),
          qB.ν = μ ∧ SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) ∧
          General.IsTiedFreeMixed f (q.marginal e) (qB.marginal (eB.symm.trans e))
            (Equiv.refl uIdx) ∧
          ¬ General.IsTiedFreeMixed f q qB eB) := by
  sorry

end
end AEC
