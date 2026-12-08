module

public import AEC.Section7.infra_78s_eb_engine

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the limit step of the recursion — the union of a chain of stages below a limit stage is a stage (unions of the pairs and of the bookkeeping sets, invariant (5) preserved)
- excerpt: aec.tex 2973-2975 "At limits use the working scheme's unions; Definition 7.7 preserves the marginal invariant. All these unions have size κ, since ρ^+ < κ."
- note: piece of `infra_78s_eb_matrix`; general-scheme counterpart of the single-model LimitStep / `infra_78_limSpec_exists`. The levels are drawn from an eligible subclass (unions and Definition 7.7 at κ). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **The limit step.** -/
theorem infra_78s_eb_limit (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.SatisfiesContinuityTied Cl p)) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (k : (Order.succ ρ).ord.ToType), Order.IsSuccLimit k →
        ∀ C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k},
          ∃ u, ∃ g : ∀ a, General.StageArr78 (C.st a) u, General.IsUnion78 C u g := by
  sorry

end
end AEC
