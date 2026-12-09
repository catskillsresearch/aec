module

public import AEC.Section8.Lemma83GeneralChartsObj

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the occurrences of Y_H in the expanded structure, with the vertex reducts.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof): 3346 "Expand a sample by sorts for the orders and charts, chart evaluation maps, the inclusions, and the mark"; 3364 "The evaluation and representation functions give both directions of generation: ... Y_H ≃ F(Z_H)". The occurrences of `Y_I = N.pres Z_I` embed injectively in the evaluation `A.EH` (each element is a label at chart-`Z` positions, sent to the chart evaluation of the evaluated chart positions, which match `Z_I ≃o Z_H` through `A.evaluates`), and the vertex `K`-structures are the reducts along `SL.red`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`). -/
theorem infra_83_eval_occ_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))
     :
    ∃ (occH : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), Occurrence K S (W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)) → A.EH I hI),
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), Function.Injective (occH I hI)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ v {n} (fn : K.τ.Functions n)
        (xs : Fin n → ((W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)).obj v).carrier),
        occH I hI ⟨v, Language.Structure.funMap fn xs⟩ =
          @Language.Structure.funMap SL.L _ (A.lstr I hI) _ ((SL.red v).onFunction fn)
            (fun i => occH I hI ⟨v, xs i⟩)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ v {n} (rl : K.τ.Relations n)
        (xs : Fin n → ((W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)).obj v).carrier),
        Language.Structure.RelMap rl xs ↔
          @Language.Structure.RelMap SL.L _ (A.lstr I hI) _ ((SL.red v).onRelation rl)
            (fun i => occH I hI ⟨v, xs i⟩)) := by
  sorry

end Charts83G
end AEC
