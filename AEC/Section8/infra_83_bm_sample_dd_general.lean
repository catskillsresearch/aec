module

public import AEC.Section8.Lemma83GeneralStages

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the sample's X and L carry the fixed distinguished data.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Definition 5.2(2), aec.tex 2103): "Fixed distinguished data are included in this
request." For `L = N.pres` the clause is `hSL` directly (`eL = N.e`; aec.tex 3343 "L = F(J + W)").
For `X`, `eJ = e ∘ N.e` along the permitted isomorphism `e : N.pres J → M.X` (`Section8Arrows`),
and the fixed terms transport along that arrow (aec.tex 3341 "choose a pair X = F(J)").
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the two clauses stored on `ExpWit83`,
not a `DD` parameter of `Sample83G`. `SampleLang83G.dd_eval` only equates the two chart
evaluations of a fixed term; it does not yet name `DD.dat`. -/
theorem infra_83_bm_sample_dd_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R}
    (hSL : DDFixedAt DD SL.pres SL.ft) {μ : Cardinal.{u}} (Sm : Sample83G W P μ) :
    DDHostClause DD SL.ft hSL.choose Sm.M.X Sm.eJ ∧
      DDHostClause DD SL.ft hSL.choose Sm.L Sm.eL := by
  sorry

end
end AEC
