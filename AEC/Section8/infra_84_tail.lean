module

public import AEC.Section8.Lemma84Layout

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3401
- step: Chain the Lemma 8.3 tail through Lemma 7.2, the strip, and Corollary 6.7.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (not of the paper). interpretation of aec.tex 3401
"Let ν < µ be sufficiently closed levels where Lemma 8.3 holds" and aec.tex 3417
"Close ν under the testing and placement costs for this fixed layout".
The cuts run in type order. EligibleSubclass to EligibleSubclass first, from `hElig`
(`W.eligible`): the strip testing tail `TT.subclass` (`infra_84_embed_general`) and
Corollary 6.7 (`infra_84_cor67_general`). Lemma 8.3 accepts an `EligibleSubclass`
(`infra_83_values_general`) but returns a `Tail`, so it is not in this prefix.
Then `eligibleTail _ (Order.succ (Order.succ ℵ₀))`. Then the Tail-valued steps:
`retAmalgamationTail` of that eligible tail, and `D.T`. Two `Tail`s do not intersect.
`retAmalgamationTail` is `general_proposition_6_15`, which is the closure points of
`general_tail_closed_under`. That closure is strengthened to an `EligibleSubclass` by
`infra_general_tail_closed_under_subclass` (aec.tex 2132, countable suprema). `D.T` is the
size filter in `infra_83_eval_colours_general`, not closure points of a bound. The result
still lies in `D.T`. -/
theorem infra_84_tail {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    {P : StationaryPrescription K S W} (D : Lemma83Data W P) :
    ∃ T, ∃ _hT : Tail W.eligible T, T ⊆ D.T ∧ Infra84Ready W W.eligible T := by
  sorry

end
end AEC
