module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.DDFixed
public import AEC.Section8.TiedAlongGeneral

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

/-- REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 3399: "Let ν < µ be sufficiently
closed levels where Lemma 8.3 holds." aec.tex 3417: "Close ν under the testing and placement
costs for this fixed layout." `infra_84_ready_subclass` supplies an eligible subclass `E`
on which `Infra84Ready` holds at every level. `D` is the Lemma 8.3 data of
`infra_83_values_general` with that class as `R`, so `D.T ⊆ E`, and readiness restricts
to `D.T`. Frame-level statements still take whatever `D` they are given. -/
theorem infra_84_tail {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hfix : DDFixedPres W DD)
    {P : StationaryPrescription K S W} (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hord : IsOrdinaryScheme W) (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ E, ∃ _hE : EligibleSubclass W.eligible E, ∃ D : Lemma83Data W P,
      D.T ⊆ E ∧ Infra84Ready W W.eligible D.T := by
  sorry

end
end AEC
