module

public import AEC.Section7.GeneralPackage
public import AEC.Section6.infra_general_tail_closed_under_subclass

/-!
- result: Lemma 7.2 (same-level), amalgamation and retractions
- source: aec.tex:2643
- step: The retraction tail is an eligible subclass.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 2643: "At sufficiently closed
levels, C has amalgamation." `retAmalgamationTail` returns a `Tail`. Its set is the
`testingClosed` class of `general_tail_closed_under` for the testing function of
`general_proposition_6_15`, cut by `labelSup fs < μ` (`eligibleTail` at `succ (labelSup)`).
`infra_general_tail_closed_under_subclass` makes that closure an `EligibleSubclass`, and
`EligibleSubclass.tail` keeps the label cut. The levelwise amalgam and retraction clauses are
those of `retAmalgamationTail`, whose statement is unchanged. -/
theorem infra_72s_ret_subclass {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, ∃ hE : EligibleSubclass W.eligible T, T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T), General.AmalgamationAt W (hE.1 hμ) ∧
        ∀ (A B : W.Object μ (hE.1 hμ))
          (incl : SystemArrow K S (W.asSystem (hE.1 hμ) A) (W.asSystem (hE.1 hμ) B)),
          W.permitted (X := A) (Y := B) incl →
            Nonempty (ApproximateRetraction K S W (hE.1 hμ) A B incl) := by
  sorry

end
end AEC
