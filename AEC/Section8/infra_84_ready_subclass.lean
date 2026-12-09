module

public import AEC.Section8.Lemma84Layout

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3399
- step: Lemma 7.2, the strip, and Corollary 6.7 hold on one eligible subclass.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 3399: "Let ν < µ be sufficiently
closed levels where Lemma 8.3 holds." aec.tex 3417: "Close ν under the testing and placement
costs for this fixed layout." `Infra84Ready` holds at every level of `E` and for every pair
of levels in `E`, not on a proper subtail. The pieces are `infra_72s_ret_subclass` (after
`eligibleTail` at `succ (succ ℵ₀)`), `infra_72s_tied_of_isolated_mixed`, the strip testing
tail `TT.subclass`, and Corollary 6.7. Each of those is already an `EligibleSubclass`, or is
one by `infra_general_tail_closed_under_subclass` and `EligibleSubclass.tail`. -/
theorem infra_84_ready_subclass {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ E, EligibleSubclass W.eligible E ∧ Infra84Ready W W.eligible E := by
  sorry

end
end AEC
