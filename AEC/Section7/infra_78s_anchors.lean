module

public import AEC.Section7.infra_78s_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the anchor list I_p
- excerpt: aec.tex 2938 "Fix a bounded approximation list I_p in X which determines p at a
  sufficient testing arity."
- note: piece of `infra_78s_pair`; "sufficient testing arity" is the placed-testing bound of
  Proposition 4.8 at θ, `Cl.P.g θ + ls K`, as in the single-model proof
  (`infra_78_marginal_identify_level`, hypothesis `hτ`), and the list is longer than its
  test size (Lemma 6.9 at sufficiently closed levels).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The anchors `I_p`: an approximation sequence for `p` at a sufficient testing arity. -/
theorem infra_78s_anchors {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ) (p : TupleOver K S W hμ X)
        (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ → #p.idx ≤ θ → p.ν = μ →
        ∃ seq : ApproximationSequence p, Cl.P.g θ + ls K ≤ seq.τ ∧ seq.τ + ℵ₀ < #seq.κIndex := by
  sorry

end
end AEC
