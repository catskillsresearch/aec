module

public import AEC.Section8.Lemma84Layout
public import AEC.Section6.infra_67s_realize_larger
public import AEC.Section7.infra_72s_ret_subclass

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
  classical
  obtain ⟨TT⟩ := infra_72_testing_tail W hW W.eligible hElig
  have hTT : EligibleSubclass W.eligible TT.T := TT.subclass
  obtain ⟨T67, hE67, h67raw⟩ := infra_67s_realize_larger W hW TT.T hTT
  have h67W : EligibleSubclass W.eligible T67 := EligibleSubclass.trans hE67 hTT
  obtain ⟨Tm, hTm, hmixed⟩ := infra_72s_tied_of_isolated_mixed W hW T67 h67W
  have hTmW : EligibleSubclass W.eligible Tm := EligibleSubclass.trans hTm h67W
  obtain ⟨Tr, hEr, hTrTm, hret⟩ := infra_72s_ret_subclass W hW Tm hTmW
  let E := eligibleTail Tr (Order.succ (Order.succ ℵ₀))
  have hE : EligibleSubclass W.eligible E := hEr.tail _
  refine ⟨E, hE, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ hμE σ _hσ _hσμ hμe A q uIdx cIdx e hq _hcard hlen hiso B f hf qB eB hqB he hm
    have hμTr : μ ∈ Tr := hμE.1
    have hsame : hμe = hEr.1 hμTr := proof_irrel _ _
    subst hsame
    obtain ⟨β, Z, hZ⟩ := IsIsolatingFragment.of_relativelyIsolated hiso
    obtain ⟨hap, hretr⟩ := hret μ hμTr
    have hσ0 : Order.succ ℵ₀ < μ := (Order.lt_succ (Order.succ ℵ₀)).trans_le hμE.2
    exact ⟨General.isolation_free hW f hf eB hq hqB he (hretr A) (le_refl ℵ₀) hσ0 hlen,
      β, Z, hZ, General.isolation_restrict hW hap f hf e eB hq hqB hlen Z hZ he hm⟩
  · intro ν μ hνE hμE _hνμ σ _hσ hν _hμ A B f hf q qB eB _uIdx _cIdx e _wι Z
      hνμ' _hcard hidx hq hqb hfrag he hmarg
    exact hmixed A B f hf q qB eB e hνμ' (hTrTm hνE.1) (hTrTm hμE.1) hidx hq hqb
      (IsRelativelyIsolated.of_fragment hfrag) he hmarg
  · refine ⟨TT, ?_⟩
    intro μ hμE
    exact hE67.1 (hTm.1 (hTrTm hμE.1))
  · intro ν μ hνE hμE hν hμ hνμ A B N f i hf hi
    exact h67raw ν μ (hTm.1 (hTrTm hνE.1)) (hTm.1 (hTrTm hμE.1)) hν hμ hνμ A B N f i hf hi

end
end AEC
