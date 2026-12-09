module

public import AEC.Section8.Lemma83GeneralChartEls

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the chart positions of J_H, W_H in the expansion, term-defined on their supports.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof): 3374 "Coordinate functions and representations preserve finite support. Thus the positions representing u in J_H + W_H use a fixed finite number of indices per position"; 3377-3383 "The specified positions match those representing an actual tuple u_* ∈ Y ... Extend the partial matches to embeddings of the entire orders J_H, W_H into the respective sample orders ... The initial partial maps are order embeddings by the recorded comparisons". A chart position of `J_I` (resp. `W_I`) is a chart element of `A.EH`, in the chart order.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): stated for the constructed chart elements
`cH` (`Lemma83GeneralChartEls`) instead of arbitrary `cJH`, `cWH`, and with "the positions of an
element supported in `s` are terms over the bundle of `s`" instead of per-position support functions
(3374 "Coordinate functions and representations preserve finite support. Thus the positions
representing u in J_H + W_H use a fixed finite number of indices per position"; the paper never
claims canonical minimal supports). The `Z_H`-clause is dropped (3374 concerns `J_H + W_H`). The term clauses moved to `infra_83_eval_supp_general`. -/
theorem infra_83_eval_chartlink_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc) :
      ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
        (∀ a, @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 (SL.isChart 0) ![cH Hc A 0 I hI a]) ∧
        (∀ a, @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 (SL.isChart 2) ![cH Hc A 2 I hI a] ∧
          ¬ @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 (SL.isChart 0) ![cH Hc A 2 I hI a]) ∧
        (∀ a b, @Language.Structure.RelMap SL.L _ (A.lstr I hI) 2 (SL.chartLt 0)
          ![cH Hc A 0 I hI a, cH Hc A 0 I hI b] ↔ a < b) ∧
        (∀ a b, @Language.Structure.RelMap SL.L _ (A.lstr I hI) 2 (SL.chartLt 2)
          ![cH Hc A 2 I hI a, cH Hc A 2 I hI b] ↔ a < b) := by
  sorry

end Charts83G
end AEC
