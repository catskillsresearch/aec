module

public import AEC.Section8.BAMatch83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the partial chart match is an order embedding.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3376-3381): "Comparing two such positions requires at most
twice a fixed finite arity. ... The initial partial maps are order embeddings by the recorded
comparisons." The partial chart function is strictly monotone: the chart order of two term-named
positions is the formula `chartLt` on their terms, `BMSample83.transfer` moves it to the sample,
and `ExpWit83.lt0` / `lt2` read that as the sample order. Hence the domain order-embeds into the
sample chart. `1 ≤ N` is the same reading as in `infra_83_bm_chart_dom_general`: a closed term is
read on a singleton.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): one statement for both chart orders. -/
theorem infra_83_bm_chart_mono_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    (N : ℕ) (hN : 1 ≤ N) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    {src : Type u} [LinearOrder src] (cH : src → D.EH I hI)
    {tgt : Type u} [LinearOrder tgt] (cS : tgt → B.M)
    (Dom : Set src) (f : Dom → tgt)
    (hmem : ∀ a, a ∈ Dom ↔ ∃ (s : Finset I) (_ : 2 * s.card ≤ N)
        (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)), cH a = D.tH I hI s t)
    (hagree : ∀ (z : Dom) (s : Finset I) (hs : 2 * s.card ≤ N)
        (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)),
        cH z.1 = D.tH I hI s t → cS (f z) = B.tv s t)
    (cLt : SL.L.Relations 2)
    (hord : ∀ a b, @Language.Structure.RelMap SL.L _ (D.lstr I hI) 2 cLt ![cH a, cH b] ↔ a < b)
    (hordS : ∀ a b, @Language.Structure.RelMap SL.L _ B.str 2 cLt ![cS a, cS b] ↔ a < b) :
    ∃ e : Dom ↪o tgt, ∀ z, e z = f z := by
  sorry

end
end AEC
