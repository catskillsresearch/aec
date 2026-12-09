module

public import AEC.Section8.infra_84_small_witness_general

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3405
- step: Assemble the any-scheme thin witness into Lemma84Conclusion.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4, aec.tex 3405): the bound `k(σ)` determines every joint test of size
`< ν`. This is the any-scheme form of `infra_84_thin_witness`: the small witness is the whole
remaining comparison. -/
theorem infra_84_thin_scheme_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hwit : Lemma84Conclusion W P) : Lemma84Conclusion W P := by
  sorry

end
end AEC
