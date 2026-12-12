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
              ∀ (B : Infra84Built F), B.D = layout.D →
                Infra84Built.HasTemplateStep B → B.Compares →
                ¬ W.DiagramEq (X := F.Tt) (Y := F.Tt')
                  (F.candT v F.ZU F.ZC) (F.candT' v' F.ZU F.ZC) →
                Nonempty (Infra84QuestionedSmallTest (k ν σ) F B v v') := by
  /- Proof notes (constructor chart milestone; see `PLAN-infra_84_questioned_small_test.md`).
     The helper now requires B.D = layout.D and Infra84Built.HasTemplateStep. The
     layout fixes D across frames, while the certificate records the X/Y term equations
     for the H ↪ H' strip arrow. The constructor supplies it from infra_84_built_strip.
     These hypotheses still do not restrict B to the constructor's canonical layU and
     layA, or connect either map to the natural tester's designated terms.

     For this very B, factor F.ZC through B.jAH, then use B.supported_joint_chart.
     Its single embedding e : B.UH → N.pres J reads both questioned legs on a small
     support I, with the two ambient diagrams. All terms from the first segment read
     in U (B.chart_over_U). Also, once U readings are chosen, B.exists_iso_over_AH
     aligns a bounded U list and all of B.AH between the ambients at level μ.

     The helper infra_84_bounded_raw_layout_transfer now proves, for arbitrary B,
     that any bounded chosen (u, b, z) tuple read through the raw strip arrows has
     the same diagram as that tuple read through layU and layA, with the questioned
     tuple order preserved. It does not produce tagged readings for all designated
     tester terms, which is still the gap below.

     In particular, the current arbitrary-B fields hglue, hfree, hUH,
     HasTemplateStep and Compares do not state a range-covering relation for
     layA. chart_over_U covers the first chart segment through layU, but there
     is no corresponding result showing that every designated second-segment
     evaluation belongs to the image of layA in that same chart. The raw
     constructor range theorem applies only to its canonical arrows; diagram
     transfer cannot turn it into this missing pointwise range fact.

     The terms can now be generated at the level of B.D.template:
     exists_U_templateTerm reads U through the H chart, exists_AH_templateTerm
     reads AH through the H' chart, incl_templateTerm identifies the inclusion with
     the template edge, and stepY_templateTerm transports the U-side term along the
     strip. Charts83G.chPullXY_termRep(_along) supplies a Y-term for a pulled X-term
     over the same order.

     The canonical raw arrows now have a proved two-way range description in
     infra84_canonical_two_leg_ranges: layU is the transported Y-chart from H, and
     layA is the X-to-Y template edge at H'. This uses one D.template Y-chart.

     The remaining implication is stronger than exporting the constructor's raw ranges:
     for an arbitrary B satisfying only the hypotheses above, each relevant designated
     tester term on a small support must have a reading through B.layU or B.layA, with all
     readings jointly preserving the diagrams in both ambients. HasTemplateStep controls
     the strip action on template terms, and Compares compares lists only after their
     U/AH parameters are supplied; neither currently gives this range-and-joint-reading
     property. The raw constructor range lemma therefore does not apply to arbitrary B.
     No counterexample has been established.
  -/
  sorry

end
end AEC
