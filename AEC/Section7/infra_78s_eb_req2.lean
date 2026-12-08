module

public import AEC.Section7.infra_78s_eb_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: closure requirement 2 at every stage of cofinality > λ, from the successor bookkeeping, local character and the free-extension theorem
- excerpt: aec.tex 2969 "At a limit i of cofinality greater than λ, every requested list was contained at an earlier stage. Local character applied to that list, whose length is at most λ < cf(i), says that its actual type over X_i is free from some earlier stage. Approximations placed in a later intervening successor base still compute it over X_i by the free-extension theorem. Their copies lie in R_i. ... This proves both requirements at the indicated limits."
- note: piece of `infra_78s_en_build`; general-scheme counterpart of `infra_78_bookkeeping_req2_high_cof` / `infra_78_bookkeeping_req2_list_high_cof` (Bookkeeping.lean). The level κ is drawn from an eligible subclass (local character, Proposition 6.13, and the free-extension theorem at κ). Planned proof: continuity puts the list in `S_j`, `j < i`; local character (`infra_613s_local`) gives freeness from some `X_{j'}`, `j' < i`; the copies at the successor of `max j j'` (`BkSucc2`) moved to `X_i` compute the type over `X_i` (free-extension / majority characterization), and lie in `R_i` by `R_mono`. Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Closure requirement 2 at the indicated limits.** -/
theorem infra_78s_eb_req2 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → Order.succ ρ < κ →
        ∀ {X : W.Object μ hμ} {p : TupleOver K S W hμ X} {seq : ApproximationSequence p}
          (M : General.Matrix78 W hμ hκ X p seq ρ), (∀ i, M.BkSucc2 i) →
          ∀ i, μ < General.stageCof78 i → M.Req2 i := by
  sorry

end
end AEC
