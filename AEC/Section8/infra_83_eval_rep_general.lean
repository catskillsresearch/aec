module

public import AEC.Section8.infra_83_eval_occ_general
public import AEC.Section8.Lemma83GeneralChartEls

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the occurrences of Y_H in the evaluation: terms, vertex sorts and J + W representations.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3364-3366, 3347, 3352): "The evaluation and representation
functions give both directions of generation: X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H).
Representation equalities concern fixed finite tuples of terms and therefore hold in actual
homogeneous samples"; "For each element of a chart choose a representing label and its finite list
of positions"; "Perform this in all the finitely many vertex occurrences". For the canonical
construction (`Yo`, `occo`, `toLo`, `eLo`): an occurrence of `Y_I` supported in `s` is a term over
the bundle of `s` in the evaluation, it has its vertex sort, and its `J + W` representation tag and
coordinates are the label and chart positions of its image in `L_I`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the field group `occTerm`/`vtxH`/`repLH`
of `Template83G`, needed by the matching of `infra_83_ba_match_general` (3378). -/
theorem infra_83_eval_rep_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc) :
    (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
        (y : Occurrence K S (W.asSystem (A.hT.1 hI) (Yo Hc A SL.pres I hI))) (s : Finset I),
        InSupp83 (FbT Hc) I s (Sum.inr y.1) ((eYo Hc A SL.pres I hI y.1).symm y.2) →
        ∃ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
          occo Hc A SL.pres I hI y =
            @Language.Term.realize SL.L _ (A.lstr I hI) _ (fun p => A.seq I hI p.1.1 p.2) t) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) v y,
        @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 (SL.vtx v)
          ![occo Hc A SL.pres I hI ⟨v, y⟩]) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) v y,
        ∃ t : SupportTerm (SL.fs.Lab v) (SL.fs.arity v) (Ch Hc 0 I ⊕ₗ Ch Hc 2 I),
          @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 (SL.repTag 2 v t.label)
            ![occo Hc A SL.pres I hI ⟨v, y⟩] ∧
          (∀ k : Fin (SL.fs.arity v t.label),
            @Language.Structure.funMap SL.L _ (A.lstr I hI) 1 (SL.coord 2 k)
              ![occo Hc A SL.pres I hI ⟨v, y⟩] =
              Sum.elim (cH Hc A 0 I hI) (cH Hc A 2 I hI) (ofLex (t.pos k))) ∧
          SL.fs.realize v t = (eLo Hc A SL.pres I hI v).symm
            ((toLo Hc A SL.pres I hI).onVertex v y)) := by
  sorry

end Charts83G
end AEC
