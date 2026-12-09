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

/-- interpretation (aec.tex 3401 "Let ν < µ be sufficiently closed levels where Lemma 8.3
holds"; aec.tex 3420 "Close ν under the testing and placement costs for this fixed layout").
Start from `D.T` and cut by `infra_72s_diagonal` (Lemma 7.2 at every `σ` below the level),
then by the testing tail of the universal strip (`infra_84_embed_general`) and by
Corollary 6.7 (`infra_84_cor67_general`). `D.T` is a `Tail`. The diagonal takes an
`EligibleSubclass`, so the chain starts from `W.eligible` (Convention 5.3, the section
hypothesis `hElig`) and the result lies in `D.T`. -/
theorem infra_84_tail {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    {P : StationaryPrescription K S W} (D : Lemma83Data W P) :
    ∃ T, ∃ _hT : Tail W.eligible T, T ⊆ D.T ∧ Infra84Ready W W.eligible T := by
  sorry

end
end AEC
