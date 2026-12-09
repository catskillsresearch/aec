module

public import AEC.Section8.BAMatch83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: a supported entry is a term, and that term is an occurrence of the sample.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3378): "The specified positions match those representing an
actual tuple u_* ∈ Y." An entry of `Y_H` supported in `s` with `2|s| ≤ N` is a term over the
bundle of `s` (`occTerm`, read by `tH`), of vertex sort `vtxH`. The same term, read in the sample
(`B.tv`), is an occurrence of `Y` (`ExpWit83.vtx`).
Piece of `infra_83_bm_elem_general`. -/
theorem infra_83_bm_elem_term_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I) (hs0 : s.Nonempty)
    (hs : 2 * s.card ≤ N) (hy : InSupp83 D.F I s (Sum.inr y.1) ((D.eY I hI y.1).symm y.2)) :
    ∃ ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier,
      (∃ t : SL.L.Term ({a // a ∈ s} × Fin SL.r), D.occH I hI y = D.tH I hI s t) ∧
        ∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
          D.occH I hI y = D.tH I hI s t → E.occ ⟨y.1, ys⟩ = B.tv s t := by
  sorry

end
end AEC
