module

public import AEC.Section7.infra_78s_matrix
public import AEC.Section6.infra_69s_exists_seq
public import AEC.Section7.ClosureLevelT

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the anchor list I_p
- excerpt: aec.tex 2938 "Fix a bounded approximation list I_p in X which determines p at a
  sufficient testing arity."
- note: piece of `infra_78s_pair`; "sufficient testing arity" is the placed-testing bound of
  Proposition 4.8 at θ, `Cl.P.g θ + ls K`, as in the single-model proof
  (`infra_78_marginal_identify_level`, hypothesis `hτ`), and the list is longer than its
  test size (Lemma 6.9 at sufficiently closed levels). Proved from `infra_69s_exists_seq`
  (Lemma 6.9 for any scheme) at levels strictly closed under that arity.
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
  obtain ⟨T9, h9, H9⟩ := infra_69s_exists_seq W hW T5 hT5
  -- levels strictly closed under the testing arity `σ ↦ g(σ) + LS(K)` (Section 7 preamble: "A source
  -- level is required to be strictly closed under those bound functions")
  let gb : Cardinal.{u} → Cardinal.{u} := fun σ => Cl.P.g σ + ls K
  have hS : EligibleSubclass T5 (testingClosed Cl gb) := by
    refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed Cl hT5.2.2 gb⟩
    obtain ⟨μ, hκ, hcl, h0, hgμ⟩ := general_closedTail_under Cl.P T5 hT5.2.1 hT5.2.2 gb κ
    exact ⟨μ, hκ, hcl, h0, hgμ⟩
  refine ⟨T9 ∩ testingClosed Cl gb, h9.inter hS, ?_⟩
  rintro μ ⟨m9, -, -, hcl⟩ hμ X p θ hθ hθμ hpθ hpν
  obtain ⟨seq, hle, hlen, -, -⟩ := H9 μ m9 hμ p hpν (hpθ.trans_lt hθμ) (gb θ) (hcl θ hθ hθμ)
  exact ⟨seq, hle, hlen⟩

end
end AEC
