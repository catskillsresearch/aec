module

public import AEC.Section8.BAMatch83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the partial chart match is a well-defined function on term-named positions.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The chart test of one side (J or W). A J-position is an `isChart 0` element. A W-position is
an `isChart 2` element outside `isChart 0`, the `wSlot` formula (aec.tex 3361 "a sequence ... in
each order sort"; `SampleLangData83G.slotθ`). `no = none` is the J test; `no = some (isChart 0)`
is the W test. -/
def ChartTest83 {L : FirstOrder.Language.{u, u}} {M : Type u} (inst : L.Structure M)
    (yes : L.Relations 1) (no : Option (L.Relations 1)) (x : M) : Prop :=
  @Language.Structure.RelMap L M inst 1 yes ![x] ∧
    match no with
    | none => True
    | some r => ¬ @Language.Structure.RelMap L M inst 1 r ![x]

/-- English (Lemma 8.3 proof, aec.tex 3376-3381): "Comparing two such positions requires at most
twice a fixed finite arity. ... The specified positions match those representing an actual tuple
u_* ∈ Y. ... The initial partial maps are order embeddings by the recorded comparisons." The
domain is the chart positions whose value in the evaluation is a term over some `s` with
`2|s| ≤ N`. On that domain there is a function to the sample chart positions, sending each such
position to the sample position named by the same term. Two representations give one sample
position (`BMSample83.transfer` of the equality, then injectivity of the chart map).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): one statement for both chart orders; the
sides differ by the chart test `ChartTest83` and the coordinate map (`cJ`, or `cL` on the `W`
summand). -/
theorem infra_83_bm_chart_dom_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    {src : Type u} [LinearOrder src] (cH : src → D.EH I hI)
    {tgt : Type u} [LinearOrder tgt] (cS : tgt → B.M) (cS_inj : Function.Injective cS)
    (yes : SL.L.Relations 1) (no : Option (SL.L.Relations 1))
    (hEH : ∀ a, ChartTest83 (D.lstr I hI) yes no (cH a))
    (hS : ∀ x, ChartTest83 B.str yes no x ↔ x ∈ Set.range cS) :
    ∃ (Dom : Set src) (f : Dom → tgt),
      (∀ a, a ∈ Dom ↔ ∃ (s : Finset I) (_ : 2 * s.card ≤ N)
          (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)), cH a = D.tH I hI s t) ∧
      ∀ (z : Dom) (s : Finset I) (hs : 2 * s.card ≤ N)
          (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)),
        cH z.1 = D.tH I hI s t → cS (f z) = B.tv s t := by
  sorry

end
end AEC
