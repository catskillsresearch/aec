module

public import AEC.Section8.infra_84_questioned_small_test_support_general

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3414–3416
- step: Extract a bounded separating test from the questioned disagreement.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- First extract one bounded test in the two layout segments (aec.tex 3414–3416). The bound is
the paper's `k(σ)`: it is chosen on a tail before the frame, the built layout `B`, and the
candidates, so it does not depend on `H`, `H'`, `V` or the objects, and `ν` is closed under it
("Close ν under the testing and placement costs for this fixed layout"). The layout `B` is the one
of the paper's proof: it satisfies the comparison clauses `Infra84Built.Compares` (aec.tex
3411–3413, "Lemma 7.2 determines its joint type"), which is what relates the diagrams in `T`, `T'`
to the layout. If the candidates disagree on the questioned test, whose `C`-part is covered by the
layout (`B.hcover`), they disagree on a test with first part in `U` and second part in the built
`A_{H'}` (read in `C` through `B.jAH`), of size at most `k ν σ`. -/
theorem infra_84_questioned_small_test_general
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S)
    {P : StationaryPrescription K S W} {DD : DistinguishedData W}
    {source : Infra84TailData W P DD} (layout : Infra84LayoutTail W P source) :
    ∃ T : Set Cardinal.{u}, ∃ _hT : Tail W.eligible T, T ⊆ layout.T ∧
      ∃ k : Cardinal.{u} → Cardinal.{u} → Cardinal.{u},
        ∀ ν, ν ∈ T → ∀ σ, σ < ν → k ν σ < ν ∧
          ∀ (F : Infra84Frame W P), F.ν = ν → F.μ ∈ T →
            ∀ {α : Type u} (v : α → Occurrence K S (W.asSystem F.hμ F.Tt))
              (v' : α → Occurrence K S (W.asSystem F.hμ F.Tt')), #α ≤ σ →
              ∀ (B : Infra84Built F), B.Compares →
                ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
                  (F.candT v F.ZU F.ZC) (F.candT' v' F.ZU F.ZC) →
                Nonempty (Infra84QuestionedSmallTest (k ν σ) F B v v') := by
  /- Proof notes (milestone 1; see `PLAN-infra_84_questioned_small_test.md`).
     For this very B, factor F.ZC through B.jAH, then use B.supported_joint_chart.
     Its single embedding e : B.UH → N.pres J reads both questioned legs on a small
     support I, with the two ambient diagrams. All terms from the first segment read
     in U (B.chart_over_U). Also, once U readings are chosen, B.exists_iso_over_AH
     aligns a bounded U list and all of B.AH between the ambients at level μ.

     Missing: choose the representatives, I, and the chart so the fixed designated
     parts cover the question AND every designated term on I has a legal reading
     with the joint diagram. For the anchored route it suffices that the remaining
     evaluations lie in e(layU[U] ∪ layA[B.AH]). Term surjectivity only names
     each selected e(layA(z)); it gives no preimage for another substitution of
     the same label. B.Compares starts with leg entries, not chart terms. A second
     embedding anchored at B.AH would change e, and the constructor's preferred
     layout is not this B. No uniform bound or counterexample follows here.
  -/
  sorry

end
end AEC
