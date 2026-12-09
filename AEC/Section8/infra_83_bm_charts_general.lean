module

public import AEC.Section8.BAMatch83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: extending the partial chart matches to J_H and W_H.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3378-3381): "Choose the sample with order saturation above λ.
Extend the partial matches to embeddings of the entire orders J_H, W_H into the respective sample
orders. In a recursion of at most λ steps, each next position specifies an order pattern over at
most λ earlier positions, and sample order saturation realizes it. The initial partial maps are
order embeddings by the recorded comparisons. We are not extending a map of the entire expanded term
hull." The partial maps send a chart position that is a term over the bundle of `s` (`2|s| ≤ N`,
3376 "Comparing two such positions requires at most twice a fixed finite arity") to that term in
the sample; they are well defined and order preserving by the transfer, and extend by
`OrderSat83.extend_orderEmbedding_linear`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_ba_match_general`. -/
theorem infra_83_bm_charts_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G B.M)
    (hJ : #(D.JH I hI).α < κ) (hW : #(D.WH I hI).α < κ) :
    ∃ (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α),
      BMChartMatch83 D B E φJ φW := by
  sorry

end
end AEC
