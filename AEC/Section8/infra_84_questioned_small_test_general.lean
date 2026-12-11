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
  /- Proof notes for a later attempt:
     * FULL PLAN: see `PLAN-infra_84_questioned_small_test.md` in the repository root (architecture,
       exact missing pieces G1-G6, files to generalize, order of work).
     * Statement correction (Dec 11, late): the theorem now takes the comparison clauses
       `B.Compares` (what `Infra84LayoutTail.built` gives for the layout `B`); for an arbitrary built
       `B` the claim cannot hold, since nothing else relates `B` to `Tt`, `Tt'`. The local
       realizations are no longer hypotheses: they are constructed in the proof, for the test list
       actually used (Lemma 6.4 / saturation), and the questioned `C`-part is covered by `B.hcover`
       (`infra_84_questioned_C_factor_general`). `infra_84_small_witness_general` supplies `B` and
       `B.Compares` from `layout.built`.
     * PROGRESS (Dec 11): the designated-part tester of step (2) below is now proved.
       - `exists_designatedTester` (`AEC/Section4/DesignatedTesting.lean`, order presentations),
         `NatRel.exists_designatedTester` (`AEC/Section7/GeneralDesignatedTesting.lean`, any natural
         diagram relation) and `General.general_65_testing_wellOrdered_designated`
         (`AEC/Section6/General615Designated.lean`, Lemma 6.5's testing sentence for a natural
         presentation over a well-ordered base): placements/tuples that agree on every set of at most
         `g σ` designated terms agree on all designated terms. A part is a set of labels plus a set
         of colours of a monotone colouring `κ : I → Fin m` of the base (`Designated`); the proof
         freezes the colouring (`CFrozen`/`CLayout`, slots cut by colour) and reuses Lemma 4.7.
       - What remains is step (1) and the transport (3): a `NaturalPresentationT W Tm fs Adm`
         (`Section6/NaturalPresentationT.lean`) whose template `Tm` is the `Y` part of the pair
         template `F^b`, with its `natural` clause, and whose objects are `(D.val H).Y`; then
         `W.withTemplate Tm` is a scheme to which the designated Lemma 6.5 applies, with the
         colouring `κ : H' → Fin 2` (`H`, then the strip `RetFiber`) and the parts "`Y`-terms over
         `H`" (= `U_H`) and "images of `X`-terms over `H'`" (= `A_{H'}`, the labels of the edge
         `X → Y`). `Lemma83Conclusion` carries no `natural` field for `F^b`
         (aec.tex 5017: "Lemma 8.3 supplies the individual validity and natural interpretations").
     * G2 scoping update: the presentation isomorphism from the horizontal kind-1 natural
         presentation to `B.UH` should be built from `eYo`, `D.eY`, and `B.hUH`, not from an
         arbitrary empty-list `diagram_iso`. `eYo` is the Y-side evaluation in
         `infra_83_eval_template_general`; the canonical map retains the term provenance needed for
         the designated-part argument. The unresolved part of G2 is still proving the `layU`/`layA`
         image descriptions and designated-part coverage; see the plan file.
     * Restated (Dec 11) to the paper's form: the bound `k ν σ` is existential and chosen on a
       tail before the frame, `B` and the candidates (the paper's "bound `k(σ) < ν`, uniform in
       these objects", with `ν` closed under it), instead of the whole-model testing function
       `TT.g (max σ ℵ₀)` of `Infra72TestingTail`; and the second part of the witness lies in the
       built `A_{H'}` read in `C` through `B.jAH` (it was an arbitrary level-`ν` object). The
       earlier `TT`-bound version is still obtained by
       `infra84_questioned_small_base_query_general` for a separating tuple anywhere in `U_{H'}`.
     * Re-examined from scratch (Dec 11); conclusions, in order of usefulness:
     * (b) What `infra84_questioned_small_base_query_general` gives is a separating `c` anywhere
       in `U_{H'}`. `leftRealizes`/`rightRealizes` match the two hosts with `Tt`/`Tt'` only on the
       layout list and the candidate, so `c` can be pulled back to `Tt`/`Tt'` only when it lies in
       `layU[U] ∪ layA[A_{H'}]`. A mixed term over `H ⊕ RetFiber` does not.
     * (c) The same obstruction is open in the single-model development:
       `lemma84Conclusion_iff_thin_witness` (Layout84Assembly.lean) shows Lemma 8.4 is *equivalent*
       to `infra_84_thin_witness_unrestricted` (one leg of a separating test uniformly small), which
       is proved only under rigidity or relative-generator hypotheses
       (`infra_84_thin_witness_of_relative_generators`, `..._of_base_marks`). Those generator
       hypotheses fail for a large `U` over `A`, so the general case cannot be easier.
     * (d) `infra_84_one_small_leg` shows each leg bounds the other (`ZU'` in terms of `|ZC|`, and
       `ZC'` in terms of `|ZU|`), so bounding the *joint* size needs the paper's designated-part
       placed comparison (Proposition 6.3 for the two-segment layout (8)), not one-object testing.
     * (e) `Lemma83Data.template` presents `U_{H'}` by the doubled template `F^b`, while `TT.N`,
       `TestingBoundAt` and the term support machinery live on `W.template`. No field says the base
       presentation of `F^b` is the natural presentation of `W` (Lemma 8.4 proof: "the base
       presentation of the pair template is a natural term presentation into the already working
       scheme C"). Without that link `U_H` and `A_{H'}` cannot be read as sets of positions in
       `N.pres`, so the one-segment `TT.bound` cannot be restricted to designated parts.
     * (f) The paper's `k(σ)` comes from the two-segment layout ("Close ν under the testing and
       placement costs for this fixed layout"), not from the whole-model tester `TT.g`; this is why
       the statement now has an existential `k`.
     * Plan for a real attempt: (1) add to `Lemma83Data` (or `Infra84Built`) the link of (e);
       (2) prove a designated-part tester for `Lex (I₁ ⊕ I₂)` (the frozen-data and bad-vector
       argument of Prop. 4.8 restricted to terms in one part; the same gap as `infra_12_5_raw`);
       (3) transport `hsep` through the iso `θ : N.pres I ≅ UH` aligned with the two parts.
     * The bounded-query helper gives `c` in `B.UH` and `hsep`; the missing step
       is a bounded test from `F.M.Y` and `B.AH` that still separates.
     * Splitting the support of `c` between the `H` and `RetFiber` segments only
       splits positions. It does not show the disagreement survives when the
       query is moved to either component.
     * `general_615_shift_to_substrip` preserves comparison over its chosen
       base, but that alone does not preserve this local disagreement after a
       shift or retraction.
     * The single-model generator-test argument needs actual language
       generators. Support labels by themselves do not establish that the
       arbitrary `W`-layout is generated by the images of `B.layU` and
       `B.layA`.
     * A successful transfer likely needs the source template's representation
       and retraction provenance, together with `B.layU`, `B.layA`, and
       `B.hglue`, to transport `hsep` and retain the cardinal bound `hc`.
     * G3 finding: `DesignatedTestingClause` fixes ONE arrow pair `f₀ f₁` for all
       designated lists. Such a pair would have to match `uT` on all of `U` and
       `cT ∘ jAH` on all of `A_{H'}`, but `B.Compares` and
       `infra_84_arrow_over_of_bounded_tests` only give arrows per bounded list.
       Use instead a per-list designated clause shaped like `general_64_wellOrdered`
       (host, arrow and tuple indexed by the list, plus a coherence `hcoh`, which
       is where `B.Compares` enters). This is goal G3′ in
       PLAN-infra_84_questioned_small_test.md.
  -/
  sorry

end
end AEC
