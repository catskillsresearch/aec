module

public import AEC.Section7.infra_72_tied_of_isolated_scheme

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: an arrow A → A fixing a long approximation list of p pointwise makes p tied free along it
- excerpt: aec.tex 2876 "The approximation lists for q^0 and p lie in A_*. Their majority evaluations show
  that q^0 and p over A are free from A_*."
- note: piece of `infra_73s_alt2_of_block`; port of `infra_73_tied_of_fixed` (AltTwoTied.lean): the free
  lift of Theorem 6.10 (`infra_610s_exist`) is identified with p by the differing test, using a common move
  (`infra_613s_common_move`) and the majority of the fixed list. "free" is tied freeness
  (`General.IsTiedFreeMixed`, aec.tex 2802 "We write p_{B^fr} for the free lift p^B of Theorem 6.10";
  interpretation already recorded for Section 7). Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Prop 7.3, a fixing arrow makes the type tied free (any scheme).** -/
theorem infra_73s_tied_of_fixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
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
          General.IsTiedFreeMixed g q q (Equiv.refl q.idx) := by
  sorry

end
end AEC
