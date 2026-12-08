module

public import AEC.Section7.infra_78s_eb_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: closure requirement 1 at every stage of cofinality > λ, from the successor bookkeeping
- excerpt: aec.tex 2969 "At a limit i of cofinality greater than λ, every requested list was contained at an earlier stage. ... The same cofinality argument places every small-hull request in an earlier closure. This proves both requirements at the indicated limits."
- note: piece of `infra_78s_en_build`; general-scheme counterpart of `infra_78_bookkeeping_req1_high_cof` (Bookkeeping.lean). Planned proof: by continuity of `R_i, S_i` and `|A0|, |B0| ≤ λ < cf(i)` the requested sets come from `R_j, S_j` for one `j < i`; the successor pair at `j + 1 < i` (`BkSucc1`) moved along the chain to `i`. Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Closure requirement 1 at the indicated limits.** -/
theorem infra_78s_eb_req1 {W : WorkingScheme K S} {μ κ ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} {X : W.Object μ hμ}
    {p : TupleOver K S W hμ X} {seq : ApproximationSequence p}
    (M : General.Matrix78 W hμ hκ X p seq ρ) (hbk : ∀ i, M.BkSucc1 i)
    (i : (Order.succ ρ).ord.ToType) (hi : μ < General.stageCof78 i) : M.Req1 i := by
  sorry

end
end AEC
