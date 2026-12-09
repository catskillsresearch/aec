module

public import AEC.Section8.Lemma83GeneralChartsObj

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

/-- English (Lemma 8.3 proof): 3374 "Coordinate functions and representations preserve finite support. Thus the positions representing u in J_H + W_H use a fixed finite number of indices per position"; 3377-3383 "The specified positions match those representing an actual tuple u_* ∈ Y ... Extend the partial matches to embeddings of the entire orders J_H, W_H into the respective sample orders ... The initial partial maps are order embeddings by the recorded comparisons". A chart position `ι_s x` of `J_I` (resp. `W_I`) is the value in `A.EH` of the hull term `x` at the bundle of `s`, with `s` its support.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`). -/
theorem infra_83_eval_chartlink_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))
    (suppJ : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), Ch Hc 0 I → Finset I) (suppW : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), Ch Hc 2 I → Finset I) :
    ∃ (cJH : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), Ch Hc 0 I → A.EH I hI) (cWH : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), Ch Hc 2 I → A.EH I hI),
      ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
        (∀ z, ∃ t : SL.L.Term (Fin (suppJ I hI z).card × Fin SL.r),
          cJH I hI z = @Language.Term.realize SL.L _ (A.lstr I hI) _
            (Hull83.bundleOf (A.seq I hI) (suppJ I hI z) rfl) t) ∧
        (∀ z, ∃ t : SL.L.Term (Fin (suppW I hI z).card × Fin SL.r),
          cWH I hI z = @Language.Term.realize SL.L _ (A.lstr I hI) _
            (Hull83.bundleOf (A.seq I hI) (suppW I hI z) rfl) t) ∧
        (∀ a, @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 (SL.isChart 0) ![cJH I hI a]) ∧
        (∀ a, @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 (SL.isChart 2) ![cWH I hI a] ∧
          ¬ @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 (SL.isChart 0) ![cWH I hI a]) ∧
        (∀ a b, @Language.Structure.RelMap SL.L _ (A.lstr I hI) 2 (SL.chartLt 0)
          ![cJH I hI a, cJH I hI b] ↔ a < b) ∧
        (∀ a b, @Language.Structure.RelMap SL.L _ (A.lstr I hI) 2 (SL.chartLt 2)
          ![cWH I hI a, cWH I hI b] ↔ a < b) := by
  sorry

end Charts83G
end AEC
