module

public import AEC.Section8.BAMatch83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the sample retraction is the retFn term of the matched entry.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3376, 3383): "The positions representing r_i(u) in J_H ...
require only the additional index i"; "The images of u_* under the λ selected actual retractions
belong to the embedded X_H." The retraction of the entry, read in `Y_H`, is `retFn` at the new
index `i` applied to a term for the entry over `s`. In the sample that term is the actual
retraction `r_(jdx i)(y_*)`, by `hretEval`, `hjdx`, and `ExpWit83.retEval`.
Piece of `infra_83_bm_img_general`. -/
theorem infra_83_bm_img_sample_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (jdx : I → E.AR.index) (hjdx : ∀ i, E.ix (jdx i) = B.base (B.φ i) SL.retSlot)
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I) (hs0 : s.Nonempty)
    (hs : 2 * (s.card + 1) ≤ N) (hy : InSupp83 D.F I s (Sum.inr y.1) ((D.eY I hI y.1).symm y.2))
    (ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier)
    (hys : ∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
      D.occH I hI y = D.tH I hI s t → E.occ ⟨y.1, ys⟩ = B.tv s t)
    (i : I) :
    ∃ tr : SL.L.Term ({a // a ∈ insert i s} × Fin SL.r),
      D.occH I hI ⟨y.1, (D.incl I hI).onVertex y.1 (D.ret I hI i y.1 y.2)⟩ =
          D.tH I hI (insert i s) tr ∧
        B.tv (insert i s) tr =
          E.occ ⟨y.1, E.Sm.M.incl.onVertex y.1
            ((E.AR.retr (jdx i)).onVertex y.1 ys)⟩ := by
  sorry

end
end AEC
