module

public import AEC.Section7.infra_72_tied_of_isolated_scheme

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: an arrow A → A fixing a long approximation list of q pointwise does not change q
- excerpt: aec.tex 2876 "The approximation lists for q^0 and p lie in A_*. Their majority evaluations show
  that q^0 and p over A are free from A_*. Also, an isomorphism f: A_* ≃ A may be chosen to fix those
  bounded lists, by bounded diagram homogeneity. The transport assertion for free types then gives
  f q^0 ↾ A_* = q."
- note: piece of `infra_73s_alt2_of_block`; port of `infra_73_restrict_fixed` (AltTwoTied.lean): the
  differing test (`infra_72_differing_test`, testing theorem at arity σ) against the majority of the fixed
  list. The block copy A_* ≤ A followed by f: A_* ≃ A is one arrow g: A → A. "Choose an infinite χ large
  enough for the testing theorem at arity σ" (2866) is the bound `c`. Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Prop 7.3, a fixing arrow keeps the type (any scheme).** -/
theorem infra_73s_restrict_fixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ c : Cardinal.{u} → Cardinal.{u}, ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ} (q : TupleOver K S W hμ A),
        q.ν = μ → #q.idx < μ →
        ∀ (seq : ApproximationSequence q), c (#q.idx + ℵ₀) ≤ seq.τ → seq.τ < μ →
          seq.τ + ℵ₀ < #(seq.κIndex) →
        ∀ (g : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ A))
          (hg : W.permitted (X := A) (Y := A) g),
          (∀ i j, (⟨(seq.family i j).1, g.onVertex _ (seq.family i j).2⟩ :
            Occurrence K S (W.asSystem hμ A)) = seq.family i j) →
          SameGaloisType q (q.restrict g hg) (Equiv.refl q.idx) (Equiv.refl q.idx) := by
  sorry

end
end AEC
