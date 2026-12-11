# Plan: prove `infra_84_questioned_small_test_general`

Written for a stronger model (or a long session) picking this up. Status at the time of writing:
the theorem is still `sorry`; everything below it in the Lemma 8.4 chain is proved *from* it
(`infra_84_questioned_bounded_separation_general`, `infra_84_small_witness_general`,
`infra_84_determine_general`, `infra_84_core`, `infra_84_remaining`, `lemma_8_4`).
Board score: 104 (T5). Last commit before this file: see `git log` ("Record designated-tester progress…").

Repo conventions that matter (from this project's history):
* Edit files with an editor, never write Lean through shell redirection; run `lake build`
  (full build must stay green), then `python3 scripts/axioms_check.py`, then
  `python3 scripts/build_holes.py` and `python3 scripts/check_board.py`.
* When a proof attempt fails, put "Proof notes for a later attempt" as a block comment *inside the
  theorem body above `sorry`*, raise the score in `holes-difficulty.json` by 10 (tier T5 if ≥ 85).
  When progress is made, lower it. Commit trailer:
  `Co-authored-by: Copilot <223556219+Copilot@users.noreply.github.com>`.
* Statements must be strictly faithful to the paper (user requirement). Do not add hypotheses the
  paper does not have; standing hypotheses used elsewhere in Section 8 are `[CategoricalUnbounded K]`,
  `hfix hiso hTA hord hElig`.

---------------------------------------------------------------------------------------------------

## 1. What the theorem says (current, restated form)

File: `AEC/Section8/infra_84_questioned_small_test_general.lean`.

```
theorem infra_84_questioned_small_test_general [CategoricalUnbounded K] (W) {P} {DD} {source}
    (layout : Infra84LayoutTail W P source) :
  ∃ T (hT : Tail W.eligible T), T ⊆ layout.T ∧ ∃ k : Cardinal → Cardinal → Cardinal,
    ∀ ν ∈ T, ∀ σ < ν, k ν σ < ν ∧
      ∀ (F : Infra84Frame W P), F.ν = ν → F.μ ∈ T →
        ∀ v v' (#α ≤ σ), ∀ (B : Infra84Built F), B.Compares →
          ¬ DiagramEq (F.candT v F.ZU F.ZC) (F.candT' v' F.ZU F.ZC) →
          Nonempty (Infra84QuestionedSmallTest (k ν σ) F B v v')
```

`Infra84QuestionedSmallTest b F B v v'` (support file `infra_84_questioned_small_test_support_general.lean`)
is: lists `ZU' : ιU' → Occ(M.Y)` and `ZAH' : ιAH' → Occ(B.base.X = A_{H'})` with
`#ιU' + #ιAH' ≤ b` such that `v` and `v'` still disagree on `(ZU', B.jAH ∘ ZAH')`.

`B.Compares` (new in this session, defined in the support file) is exactly what
`Infra84LayoutTail.built` provides for the layout `B` (aec.tex 3411–3413, "Lemma 7.2 determines
its joint type"): for bounded `u ⊂ U`, `z ⊂ A_{H'}` (sizes `< ν`) the joint `(u,b,z)` has the same
Galois type and the same diagram in `T` (and in `T'` through `iso`) as in layout (8) inside `U_{H'}`.
**Why it is needed:** a junk `B` could make the claim false; nothing else ties `B` to `Tt`, `Tt'`.
`infra_84_small_witness_general` obtains `B` and `B.Compares` from `layout.built`.

Paper text (aec.tex 3357–3376, `AEC/Section8/text.md`), the part being formalized:

> Present (A,U,b) as F^b(H) on a well-order of size ν. Given a questioned bounded tuple from C,
> include it over A in a level-ν subobject V ≤ C. Append a universal strip to H to get H'. …
> The joint bounded diagrams of U and A_{H'} inside T are the diagrams of the natural layout
> **U_H ∪ A_{H'} inside U_{H'}** (8) … For a bounded candidate tuple in either ambient, each bounded
> test over the layout has a local realization in U_{H'}, by mixed diagram saturation in C. Apply
> Lemma 6.4 to lift its comparisons to a placed comparison over (8). The layout has **two
> well-ordered horizontal segments with designated term parts**. Proposition 6.3 gives a bound
> depending on the candidate arity and the fixed template, not on H, H' or V. If the two candidates
> disagree on the questioned test, their placed comparisons disagree and yield a witness within that
> bound. Its second-part parameters lie in A_{H'}, already embedded into C; its first-part
> parameters lie in the original U. Close ν under the testing and placement costs for this fixed layout.

So the proof is: **placed comparison (Lemma 6.4) + designated-part uniform testing (Prop 6.3 for
designated parts) + transport back to `Tt`, `Tt'`.**

---------------------------------------------------------------------------------------------------

## 2. What already exists (all axiom-clean: propext, Classical.choice, Quot.sound)

New this session (commits `b1efa3fc`, `98229954`, `7fed7392`):

1. `AEC/Section4/DesignatedTesting.lean` — **Proposition 6.3 for designated parts, for an order
   presentation `E`.** `exists_designatedTester`: for `m : ℕ`, a family `𝒜 : Set (Set E.lab × Set (Fin m))`
   of *parts* (label set, colour set), there is a monotone infinite `g` such that over every
   well-order `I` with monotone colouring `κ : I → Fin m`, two placements of a tuple of length ≤ σ
   that agree (same natural diagram) on every set of ≤ `g σ` *designated* terms agree on all
   designated terms. `Designated 𝒜 κ t := ∃ P ∈ 𝒜, t.label ∈ P.1 ∧ ∀ k, κ (t.pos k) ∈ P.2`.
   Machinery: `CFrozen`/`CLayout` (Prop 4.8's layouts with colour-cut slots),
   `CLayout.exists_embedding` (colour-preserving configuration embedding), `cBadVector`,
   `exists_cFrozenBound` (Lemma 4.7 via `type_u_witness_set`), `mk_terms_le`.
2. `AEC/Section7/GeneralDesignatedTesting.lean` — the same for any `NatRel lab arity`
   (`NatRel.exists_designatedTester`, `NatRel.DesignatedTester`), the form used by working schemes.
3. `AEC/Section6/General615Designated.lean` —
   `General.general_65_testing_wellOrdered_designated` and `General.DesignatedTestingClause`:
   Lemma 6.5's testing sentence for a `NaturalPresentation W fs Adm` over a **well-ordered base**
   `I` with monotone `κ : I → Fin m`: two bounded actual tuples `d₀ ∈ B₀`, `d₁ ∈ B₁` (over arrows
   `f₀ f₁` from `N.pres μ I`) have equal diagrams over every designated list of size `< μ` iff they
   do over every designated list of size ≤ `g σ ⊔ σ ⊔ labelSup fs`. Queries are designated *term
   lists* read by `N.occ`. This mirrors `general_65_testing_wellOrdered` (same proof, Prop 6.3
   replaced by the designated tester; Lemma 6.4 = `general_64_wellOrdered`).

Existing infrastructure the proof should use (do not rewrite):

* `AEC/Section8/Lemma84Layout.lean`: `Infra84Frame`, `Infra84Built` (H, H', strip, `UH`, `layU`, `layA`,
  `jAH`, `hglue`, `hfree`, `hUH : HEq UH (D.val H').Y`, `stripDecomp : H' ≃o stripAppend H (RetFiber ν)`),
  `jointT/jointT'/jointUH`, `Lemma83Data`.
* `AEC/Section8/infra_84_questioned_small_test_support_general.lean`:
  `infra84_questioned_local_full_disagreement_general`, and `infra84_questioned_small_base_query_general`
  (the **one-segment** version with the whole-model tester `TT.bound`; its structure is the template
  to copy: choose `θ : N.pres I ≅ UH` by `diagram_iso` of the empty list, push the layout list through
  `θ`, argue `hnotAll`, apply the testing clause, pull the separating `c` back through `θ`).
* `AEC/Section8/infra_84_questioned_C_factor_general.lean`: `infra_84_questioned_C_factor_general`
  (questioned `C`-tuple factors through `A_{H'}` via `B.hcover`),
  `infra_84_questioned_local_realizations_general`, `Infra84QuestionedLocalRealizations`.
* `AEC/Section8/infra_84_segment_supports_general.lean`: `infra_84_split_term_supports`,
  `infra_84_built_split_support` (splits a bounded set of `H'`-positions over the two segments
  `H`, `RetFiber`; already proved).
* `AEC/Section8/infra_84_joint_*`, `infra_84_T_section`, `infra_84_align_common`,
  `infra_84_layout_type_general` (`Infra84LayoutTail.built` = the comparison clauses).
* `AEC/Section8/Layout84Assembly.lean` — the **single-model** analogue (two-segment chart
  `infra_84_layout_chart`, `Layout84Reading`, `infra_84_joint_tests_single`, `infra_84_one_small_leg`,
  `lemma84Conclusion_iff_thin_witness`). It stops at exactly the same place: Lemma 8.4 for a single
  model is *equivalent* to `infra_84_thin_witness_unrestricted`, proved only under rigidity /
  relative-generator hypotheses. The designated tester above is the missing ingredient there too, so
  the same plan closes the single-model case (a good warm-up / sanity check, see §6).

---------------------------------------------------------------------------------------------------

## 3. What is missing (G1–G6), in dependency order

### G1. (DONE, commit after `5da35f4e`) A natural presentation of the **Y-side** of the pair template, with horizontal terms
The designated parts live in `U_{H'} = Y_{H'}` (upper object), whose elements are terms over the
**horizontal** well-order `H'`. `Lemma83Conclusion`/`Lemma83Data` carry only `template : TermTemplate K S.doubled`
with *no* `FiniteSupport` and *no* `natural` clause, so the designated Lemma 6.5 cannot be applied
to it. (aec.tex 5017: "Lemma 8.3 supplies the individual validity and natural interpretations" —
this is a property of the Lemma 8.3 construction that was not exported.)

What the construction does provide (`AEC/Section8/Lemma83GeneralCharts*.lean`,
`Lemma83GeneralChartsObj.lean`, `Lemma83GeneralChartPresentation.lean`):
* `Charts83G.Ch Hc t I` (`t : Fin 3`): chart orders `J_I = Ch 0 I`, `Z_I = Ch 1 I`, `W_I = Ch 2 I`
  (padded orders of size `#I`, `infra_83_charts_size_general`).
* `Xo I = N.pres (Ch Hc 0 I)`, `Yo I = N.pres (Ch Hc 1 I)` (`N : NaturalPresentation W fs padded`),
  `Lo I = N.pres (Ch 0 I ⊕ₗ Ch 2 I)`, with `eXo eYo eLo` and edge lemmas.
* For `t = 0` only: `chPullTemplate Hc : TermTemplate K S` (`present I := W.template.present (Ch Hc 0 I)`),
  `chPullFS Hc fs : (chPullTemplate Hc).FiniteSupport` (labels `ChPullLabel`, term over `G Hc 0 stage`,
  arity `stage+1`, i.e. **terms over the horizontal order `I`**), and
  `chPullNaturalPresentation : NaturalPresentationT (Wpull) (chPullTemplate Hc) (chPullFS Hc fs) padded`
  (≈ 340 lines, `Lemma83GeneralChartPresentation.lean`; it uses `chPullPointPattern` and
  `infra_83_charts_size_padded Hc I … 0`). `infra_84_built` already uses it for `A_{H'}` (the X side),
  via `TT : Infra72TestingTail Wpull …`.

**G1 status:** `AEC/Section8/Lemma83GeneralChartsT.lean` now contains the kind-parameterized port: `ChPullLabelT Hc kd fs v`, `chPullTemplateT Hc kd`, `chPullFST Hc kd fs`, `chPointMap_patternT`, and `chPullNaturalPresentationT Hc kd fs N T hT hLang : NaturalPresentationT (W.restrictEligible T …) (chPullTemplateT Hc kd) (chPullFST Hc kd fs) padded` for any chart kind `kd : Fin 3` (use `kd = 1` for `Y`/`Z`). It was produced mechanically from the `kd = 0` development (no behaviour change for `kd = 0`; the old files are untouched) and is axiom-clean. The remaining text of this item is kept for context.

**Original task G1:** the same for `t = 1` (the `Z`/`Y` side). `chPullTemplate`, `chPullFS`, `ChPullLabel`,
`chPullRealize*`, `chPullRealize_surjective`, `chPullRealize_map`, `pattern_vertex`,
`chPullPointPattern`, `chPullPresentationObject/Equiv`, `chPullNaturalPresentation` hard-code the
kind `0` (`G Hc 0`, `Ch Hc 0`, `chPointMap Hc 0`, `chMap Hc 0`, `hG Hc 0`, …) but the underlying
lemmas (`infra_83_colMap_functor`, `charts83_coord_emb`, `infra_83_charts_size_padded … 0`) already
take the kind as a parameter. Generalize all of them to `(t : Fin 3)` (mechanically replace `0` by
`t`; `hfun` in `Lemma83GeneralChartsObj.lean` already proves functoriality for `0` and `1`). Expect
this to be the largest single piece (≈ 1500 lines to port), but it is mostly parameter threading.
Alternative cheaper route if G1 is too costly: build one natural presentation of the **doubled**
template `FbT = Fb Hc (XY Hc) _` (a `TermTemplate K S.doubled`) with horizontal terms; but its
`FiniteSupport` needs the `XY` transports (`Lemma83GeneralXY.lean`, `infra_83_XY_*`), which is harder.

### G2. Identify `U_{H'}` with `N_Y.pres ν H'` and the two designated parts
Need: a structural isomorphism `ψ : N_Y.pres ν H' → B.UH`. Do **not** use `diagram_iso` on the
empty list: it produces an arbitrary structural isomorphism and loses the term-level provenance
needed for the designated parts. Instead use the construction's evaluation equivalences:
`N_Y.pres` at `H'` is `Yo H'`, and `eYo` identifies the `Ch Hc 1 H'` template presentation with
that object. The stored `D.eY H' hH'` identifies the same template presentation with
`(D.val H').Y`; `Infra84Built.hUH : HEq UH (D.val H').Y` then transports to `B.UH`. Thus ψ should
be the composite of `eYo`, `(D.eY).symm`, and the `hUH` transport, rather than a fresh isomorphism.
The map must still be shown compatible with `layU`, `layA`, such that, with the colouring
`κ : H' → Fin 2`, `κ = 0` on `stripEmb '' H`, `κ = 1` on `stripFiber '' RetFiber` (monotone because
`stripDecomp : H' ≃o stripAppend H (RetFiber ν)` is a lexicographic sum, H below RetFiber), and
parts `𝒜 = {(Y-labels, {0}), (X-image-labels, {0,1})}`:
* (D1) every designated term `t` has `ψ(N_Y.occ t) ∈ range layU ∪ range layA`;
* (D2) every element of the layout list (`layU` of `ZU` and of the mark `b`, `layA` of the `A_{H'}`
  coordinates of `ZC`) is `ψ(N_Y.occ t)` for a designated `t` (so the layout list is designated);
* (D3) `U_H = layU[U]` = Y-terms over colour 0; `A_{H'}` = images of X-terms over all of `H'`
  (edge `X → Y`, `RJZk`/`eXo_edge`/`eYo_edge`, `infra_83_XY_natural_general`).
This is where `B.stripEmb`, `B.stripFiber`, `B.step`, `B.hglue`, `B.presIso`, `infra_84_lift_mu` and
`infra_84_built_strip` (the construction of the strip in `infra_84_built.lean`) must be unpacked.
Note `infra_84_built` hides this in a long proof; a lemma exposing `ψ` and (D1)–(D3) should be added
there (the construction already defines `G := TT.N.pres hνP I`, `G'`, `eI`, `eI'`, `isoI`, `isoI'`).

Findings while scoping G2:
* `Template83G` (via `infra_83_eval_template_general`) sets `ZH I = Ch Hc 1 I`, `JH I = Ch Hc 0 I`,
  `genY = eYo`, `genX = eXo`, with `chartBaseTerm` the identity; so the Y-side presentation is
  literally `N.pres (Ch Hc 1 I)` and `Yo I = N.pres (Ch Hc 1 I)` (`Lemma83GeneralChartsObj`).
* Stronger G2 route established from the construction: `Template83ChartBaseTerms` only stores the
  X-side `chartBaseTerm`, but `Template83G`'s Y-side `eY` is directly `eYo`
  (`infra_83_eval_template_general`). Therefore the desired `ψ` is available canonically from
  `eYo`, `D.eY`, and `B.hUH`; no unrelated empty-list diagram isomorphism is needed. The remaining
  work is to instantiate the kind-1 natural presentation at `H'`, normalize the dependent
  transports, and prove that `layU`/`layA` have the required term-level image descriptions.
* The X→Y transport `ι` is characterised only by `Charts83G.IsXYι` / `RelJZ`
  (`Lemma83GeneralXY.lean`): `x ∈ F(J_I)` and `y ∈ F(Z_I)` are related when, on one finite support,
  the X-chart evaluation of `x`'s positions and the Y-chart evaluation of `y`'s positions agree in
  the witness structure. So (D3) is NOT a syntactic statement; define `A_{H'}` semantically
  (terms whose `ψ`-image lies in the image of the edge `X → Y`, i.e. the `ι`-image) and prove
  (D1)/(D2) via `RelJZ` and `infra_83_XY_natural_general`.
* `infra_84_built.lean` ~l.453-541 builds `layU = presIso.onY ∘ step.onY`, `layA = valI'.incl`,
  `hglue`, and `hUH : HEq UH valI'.Y`; this is where `ψ` has to be extracted.

### G3. The host realization for the *actual* test list (placed comparison)
`Infra84QuestionedLocalRealizations` realizes only the questioned list `(ZU, b, zC) ⌢ v` in a host
over `UH`. The proof needs the placed comparison of `v` (in `Tt`) and `v'` (in `Tt'`) over the whole
layout presentation: i.e. `P₀, P₁` as in `general_65_testing_wellOrdered_designated`, built from
arrows `f₀ f₁ : N_Y.pres ν H' → Tt, Tt'` such that `f₀ ∘ ψ⁻¹ ∘ layU = uT` on `U`, `f₀ ∘ ψ⁻¹ ∘ layA = cT ∘ jAH` on
`A_{H'}` (and `f₁` with `uT' ∘ iso.onY`, `cT'`). These exist because of `B.Compares` + amalgamation +
exhaustion (`SatisfiesExhaustion`, `Infra84Cor67`/Corollary 6.7: the same technique as
`infra_84_layout_arrow_T` in `Layout84Assembly.lean`, whose general analogue is the arrow "UH → Tt
chosen after the first-leg list"; see `infra_84_T_section`, `infra_84_joint_T`, `infra_84_align_common`).
**Subtlety already found in the single-model file:** these arrows fix the images only on the chosen
list, so state the clause with the arrows chosen *after* the list (as `Layout84Reading` does) and use
the designated clause per list.

**G3 feasibility finding (claude-opus-5.5 session).** `DesignatedTestingClause` as stated in
`General615Designated.lean` is *not* usable here directly. Its hypotheses fix ONE arrow pair
`f₀ : N.pres I → B₀`, `f₁ : N.pres I → B₁`, valid for every designated list. Such a pair would have
to agree with `uT` on all of `U` and with `cT ∘ jAH` on all of `A_{H'}` at once.
- `B.Compares` provides only bounded-list `DiagramEq`/`SameGaloisType`.
- The single-model arrow (`infra_84_arrow_over_of_bounded_tests` via
  `exists_strong_embedding_into_larger`) fixes `A_{H'}` plus one bounded `U`-list.
- Its doc says that exhausting `U` stage by stage does not give compatible arrows.

A per-list arrow `f^L` cannot be fed to the fixed-arrow clause either. The clause's small designated
lists also contain `U`-terms outside `L`, where `f^L` need not equal `uT`.

The route that fits the existing machinery is the **per-list (host-indexed) form used by Lemma 6.4**,
`general_64_wellOrdered` in `General615.lean` (around line 989). It takes `host hβ p`, `f hβ p` and
`d hβ p` for each bounded list `p`, together with a coherence hypothesis `hcoh`: a `DiagramEq` between
the data for `p` and the data for `p ∘ ι`. It then produces a single placement in an enlargement `J'`.

New sub-goal **G3′**: prove a designated testing clause with per-list arrows.
- **Inputs:** for each bounded designated list `p`, permitted arrows `f₀^p`, `f₁^p` and tuples `d₀^p`,
  `d₁^p`, coherent under restriction (the `hcoh` of 6.4).
- **Conclusion:** the usual "agree on designated lists `< μ` ⇔ agree on designated lists `≤ g σ`".
- **Proof sketch:** copy `general_65_testing_wellOrdered_designated`, replacing its fixed-arrow
  prescription with the host-indexed `Lp`/`q` of `general_64_wellOrdered`. The coherence step `hcoh'`
  is exactly where `B.Compares` (bounded lists, restriction-stable) enters.

Then G3 reduces to building, per bounded list, the single-model arrow (port of
`infra_84_arrow_over_of_bounded_tests` to `Tt`/`Tt'`) and checking coherence from `B.Compares`.
Estimated size: G3′ ≈ 400–700 lines (mostly a copy of the 6.5 designated proof); the G3 arrows
≈ 300–500 lines.

### G4. Cardinal bookkeeping and the tail
Take `g` from `NatRel.exists_designatedTester (N_Y.natRel) 𝒜` and put
`k ν σ := g σ ⊔ σ ⊔ labelSup fs` (the bound in `general_65_testing_wellOrdered_designated`),
and choose the tail `T` closed under it with `general_tail_closed_under`
(`AEC/Section6/General615.lean`; it needs `C : LevelClosure`) intersected with `layout.T`. The
statement's `k ν σ < ν` must come from this closure. Note `Infra72TestingTail` closes `ν` under the
*whole-model* `TT.g`; here a second closure (under the designated bound) is required, so do not reuse
`TT.T` blindly. `infra_84_built` already builds `TT` for `Wpull`; extend that construction or build a
second tail.

### G5. The proof proper (given G1–G4)
1. From `hdis`: `zC` with `F.ZC = B.jAH ∘ zC` (`infra_84_questioned_C_factor_general B`).
2. Layout list `L := (ZU, b, zC)` is designated by (D2); `#L < ν`.
3. Suppose no small designated test separates `v, v'`. By the designated clause (⇐ direction,
   i.e. `.mpr`) they agree on all designated lists `< ν`, in particular on `L`; transport that
   agreement through `f₀,f₁` and `B.Compares` to `Tt`/`Tt'` to contradict `hdis`
   (this is the `hnotAll`/`hsmallFalse` pattern of `infra84_questioned_small_base_query_general`).
4. Otherwise there is a designated list `c` of size `≤ k ν σ` on which they disagree; by (D1) each
   entry is `layU u` or `layA a`; split `c` into `ZU'` (from `U`) and `ZAH'` (from `A_{H'}`), with
   `#ιU' + #ιAH' ≤ k ν σ`; the disagreement is, by G3, a disagreement in `Tt`/`Tt'` of
   `candT v ZU' (jAH ∘ ZAH')` vs `candT' v' ZU' (jAH ∘ ZAH')`.

### G6. Repair of `Infra84QuestionedSmallTest`
Already restated in this session to have `ZAH' : ιAH' → Occ(B.base.X)` (the paper's "second-part
parameters lie in A_{H'}"). No further change expected.

---------------------------------------------------------------------------------------------------

## 4. Suggested order of work

1. (Optional warm-up, ~1–2 days of Lean) Single-model: use `exists_designatedTester` (Section 4) to
   prove `infra_84_thin_witness_unrestricted` for `SingleModelData`, hence
   `Lemma84Conclusion P.scheme Pr` (`lemma84Conclusion_iff_thin_witness`). This exercises G2/G3/G4
   in a setting with an actual `OrderPresentation` (no G1), and shows whether (D1)–(D3) are right.
2. G1 (generalize the chart pull to kind `t`) as its own file, e.g.
   `AEC/Section8/Lemma83GeneralChartPresentationY.lean`; check by re-deriving `chPullNaturalPresentation`
   for `t = 0` as the specialization (no behaviour change).
3. G2: expose `ψ`, the colouring and (D1)–(D3) from `infra_84_built` as a new lemma
   `infra_84_built_designated` (statement first, `sorry`, then fill).
4. G3: the arrows `f₀ f₁` (port of `infra_84_layout_arrow_T`).
5. G4, G5. Then remove the `sorry`, update the notes, lower/clear the board entry
   (`holes-difficulty.json`, remove the entry once proved), rebuild the board, commit.

## 5. Risks / unknowns (be honest with the board)

* The doubled template `FbT` is defined from the XY transports; the claim that `A_{H'}` equals the
  Y-terms with X-labels (D3) depends on how `XY` maps X-charts into Z-charts (`RJZk`, `RelJZ`);
  if the labels of the image of the edge are not Y-labels, define the designated part semantically
  (terms whose realization lies in the image of the edge) — the designated tester only needs a
  *set of terms* per part (`Designated` can be replaced by any predicate closed under pulling back
  along order embeddings that preserve colours; generalize `Designated` accordingly if needed).
* The chart orders are only *padded*; the designated tester is for a **well-ordered** horizontal
  order, which is what the horizontal `H'` is (G1 keeps terms horizontal). Do not try to apply it to
  `Ch Hc 1 H'` directly.
* `Lemma84Conclusion` quantifies the bound `k` before the objects; G4 must respect that order.
* If G2's identification fails because `Lemma83Data` forgot the isomorphism's compatibility with
  `layU/layA`, strengthen `Infra84Built` (it is internal) rather than the theorem statement.

## 6. Related holes that this unlocks
* `infra_12_5_raw` (Lemma 12.5): needs the same tester **plus the rational fibres** (freeze `J₀`, the
  exceptional fibres with tile label and rational coordinate; the ordinal vector is the lengths
  `α_{i,u}` of horizontal positions of non-exceptional fibres of tile `i` in each strict cut `u` of
  the frozen order; embeddings are the identity on every fibre; the retained tuple `c` is part of the
  tuple). `CLayout`/`exists_embedding` is the base for it; the colour of a base position would become
  the pair (tile label, fibre status).
* After `infra_84_questioned_small_test_general`: `infra_84_small_witness_general` (blocked) becomes
  green; then Lemma 8.4 is complete, which unblocks `infra_85_*` (Lemma 8.5 uses 8.4) and, through it,
  `infra_86_scheme`, `infra_9_3_succ`, …
