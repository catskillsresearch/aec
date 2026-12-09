module

public import AEC.Section8.BAMatch83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the matched mark is the sample mark.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3378, 3346, 3354): "The specified positions match those
representing an actual tuple u_* ∈ Y"; "Expand a sample by sorts for ... the mark"; "Designated
entries keep the necessary sorts nonempty". The mark entries of `Y_H` are the designated constants
(`Template83G.hmarkC`), so a matched entry of a mark entry is the corresponding entry of the
sample's mark (`ExpWit83.markC`, `ExpWit83.occ_inj`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_ba_match_general`. -/
theorem infra_83_bm_mark_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G B.M) (hN : 2 ≤ N) :
    ∃ σ : D.bIdx I hI ≃ E.Sm.M.bIdx, ∀ k (s : Finset I), s.Nonempty → 2 * s.card ≤ N →
      ∀ ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj (D.b I hI k).1).carrier,
        (∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
          D.occH I hI (D.b I hI k) = D.tH I hI s t → E.occ ⟨(D.b I hI k).1, ys⟩ = B.tv s t) →
        E.Sm.M.b (σ k) = ⟨(D.b I hI k).1, ys⟩ := by
  sorry

end
end AEC
