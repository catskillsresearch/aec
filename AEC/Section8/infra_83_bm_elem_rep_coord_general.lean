module

public import AEC.Section8.BAMatch83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the chart embedding sends the coordinates of the representation.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3374, 3378, 3382): "the positions representing u in
J_H + W_H"; "The specified positions match those representing an actual tuple u_* ∈ Y"; "The
host-order embedding identifies u with u_*." Each coordinate of the entry is a chart position.
`BMChartMatch83` sends it to the sample chart, and `ExpWit83.repL` reads that value back as the
position of the sample representation.
The equality is stated after `hlab : u.label = t'.label`, with `Fin.cast` along `hlab.symm`, so
`SupportTerm.ext_of_label_eq` applies to `t'` and the term pushed by `lexSumEmb83 φJ φW`.
Piece of `infra_83_bm_elem_rep_image_general`. -/
theorem infra_83_bm_elem_rep_coord_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α)
    (hm : BMChartMatch83 D B E φJ φW)
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I) (hs0 : s.Nonempty)
    (hs : 2 * s.card ≤ N)
    (ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier)
    (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)) (ht : D.occH I hI y = D.tH I hI s t)
    (hys : ∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
      D.occH I hI y = D.tH I hI s t → E.occ ⟨y.1, ys⟩ = B.tv s t)
    (u : SupportTerm (SL.fs.Lab y.1) (SL.fs.arity y.1) ((D.JH I hI).α ⊕ₗ (D.WH I hI).α))
    (hco : ∀ k : Fin (SL.fs.arity y.1 u.label),
      @Language.Structure.funMap SL.L _ (D.lstr I hI) 1 (SL.coord 2 k) ![D.occH I hI ⟨y.1, y.2⟩] =
        Sum.elim (D.cJH I hI) (D.cWH I hI) (ofLex (u.pos k)))
    (t' : SupportTerm (SL.fs.Lab y.1) (SL.fs.arity y.1) (E.Sm.J.α ⊕ₗ E.Sm.Wo.α))
    (hlab : u.label = t'.label)
    (hco' : ∀ k : Fin (SL.fs.arity y.1 t'.label),
      Language.Structure.funMap (SL.coord 2 k) ![E.occ ⟨y.1, ys⟩] = E.cL (t'.pos k)) :
    ∀ k : Fin (SL.fs.arity y.1 t'.label),
      t'.pos k = (Charts83G.lexSumEmb83 φJ φW)
        (u.pos (Fin.cast (congrArg (SL.fs.arity y.1) hlab.symm) k)) := by
  sorry

end
end AEC
