module

public import AEC.Section7.infra_78s_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: stage choice — some stage of cofinality > λ has all required lists isolated
- excerpt: aec.tex 2977-2985 "This process must reach an indicated stage at which every list in
  the second closure requirement is isolated jointly with b. Suppose not, and choose a failing list
  d_i at every stage with cf(i) > λ. The set of these stages is stationary in the regular cardinal
  ρ^+. ... Fodor's pressing-down argument [Fod56] makes j(i) constant on a stationary subset. ...
  Consequently one fixed list d witnesses nonfree extensions at stationarily many stages. In the
  final union, the tuple (b, d) has length at most λ < ρ^+. Local character makes its type free
  from some X_j. Its restrictions at every later successor are then free from their preceding
  base, contradicting the chosen stationarily many nonfree extensions. Fix a stage i at which all
  the required lists are isolated."
- note: piece of `infra_78s_pair`; general-scheme counterpart of `infra_78_isolated_stage`
  (IsolatedStage.lean, MixedDescent.lean: Fodor, stationary fixed list). The levels κ of the
  local-character step form an eligible subclass of T5.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Stage choice.** -/
theorem infra_78s_stage {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ (μ κ ρ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible), κ ∈ T →
        ℵ₀ ≤ μ → μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X), #p.idx < μ →
        ∀ (seq : ApproximationSequence p) (M : General.Matrix78 W hμ hκ X p seq ρ),
          (∀ i, μ < General.stageCof78 i → M.Dich i) →
          ∃ i, μ < General.stageCof78 i ∧ M.Isolated i := by
  sorry

end
end AEC
