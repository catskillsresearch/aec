# Finishing `infra_84_questioned_small_test_general`

**Verdict:** the testing argument looks doable for the two-segment chart constructed in the proof of Lemma 8.4. For the [exact Lean statement](./AEC/Section8/infra_84_questioned_small_test_general.lean), there is one further mathematical obligation: obtain a suitable chart **for the `B` supplied by the caller**. That is not established, and failure to establish it is not a counterexample. Start by testing that obligation, not by porting the whole proof of Lemma 6.5.

This supersedes the global placement strategy in revision `ac075a40`; that revision retains the earlier G1–G6 implementation notes.

## What is already proved

- [Factorization](./AEC/Section8/infra_84_questioned_C_factor_general.lean) gives `z` with `F.ZC i = B.jAH.mapOcc (z i)`. Thus the original question itself supplies an allowed separating test of size `#F.questU + #F.questC < ν`. The missing result is **uniform thinning**, not separation. Taking the size of that question as `k ν σ` gets the quantifiers wrong.
- [The horizontal natural presentation](./AEC/Section8/Lemma83GeneralChartsT.lean), `chPullNaturalPresentationT` at kind `1`, and the [designated tester](./AEC/Section7/GeneralDesignatedTesting.lean), `NatRel.exists_designatedTester`, are available. The latter works on **any nonempty well-order** with a monotone finite colouring, not just an order of eligible cardinality.
- [`B.Compares`](./AEC/Section8/infra_84_questioned_small_test_support_general.lean) identifies the joint diagrams of bounded **parameter lists and marks** on each side with the diagram in `B.UH`. It says nothing about `v` or `v'`. Do not infer coherence of candidate realizations from it.

## 1. First milestone: the exact chart needed for one question

Fix the horizontal presentation `N`, its labels and its family of designated parts **before** the frame. For a given `F`, `B`, and factored question, try to prove the following local representation statement. It does not mention candidates or a separating bound:

1. There is a nonempty well-order `I₀` of cardinality `< ν` with monotone two-colouring. Write `E` for the type of **all** designated terms over `I₀`. For each such term there is a tagged reading in `Occ(U) ⊕ Occ(B.AH)`. The readings cover the original questioned entries with their actual ambient interpretations, on both sides.
2. There is an embedding `I₀ ↪o J` into an admissible order of size `μ`. The **one list indexed by `E`**, evaluated by `N` in `N.pres J`, has the diagram of its tagged readings in `Tt`, and likewise in `Tt'`. This asks for equality of joint diagrams, not equality of chosen models or global arrows fixing either part. Preserve overlaps and repeated entries.

**Try it first with `B` an arbitrary variable.** In [the layout interface](./AEC/Section8/Lemma84Layout.lean), `B.D` is a field, `step` is a marked arrow, `hglue` identifies the composites on the base, and `hUH` identifies the upper *object*. None of those fields states that `B.D` is the fixed source template, that `step` is the arrow of `stripEmb`, or that `layU` and `layA` are the two canonical chart maps. In contrast, [the constructor](./AEC/Section8/infra_84_built.lean) chooses `D := source.toLemma83Data …`, `layUraw := presIso.onY.comp step.onY`, and `layAraw := valI'.incl`. Unfolding the constructor does not prove those equations about its caller's `B`.

The pass condition is to obtain both items, including readings back into **this** `B.AH`. A diagram comparison of the enumerated chart with its readings in `B.UH` suffices if composed with `B.Compares` (split the tags and reindex away the finite mark). An isomorphism moving only the original questioned entries is not enough: all the entries of `E` must be aligned. Nor does `layout.built` give this result: it returns **some** `B`.

### Arbitrary-`B` attempt: first segment proved; second designation open

The [three verified helpers](./AEC/Section8/infra_84_questioned_small_test_support_general.lean) apply to the supplied `B` without changing the theorem:

- `exists_iso_over_AH`: apply `F.htypes` for a chosen bounded `u` over `C`, enumerate **all** of `B.AH` through `B.jAH`, and apply `diagram_iso` at `μ`. The combined length, including the finite mark, is `≤ ν < μ`. One isomorphism matches `u` and every `AH` entry in the two ambients. No candidate-matching property is asserted.
- `chart_over_U`: choose an isomorphism `p : N.pres H → U` and the natural arrow along `slot : H ↪o J`. Apply `F.ready.h67` to extend this arrow along `layU ∘ p`. This gives **one** `e : B.UH → N.pres J` with `range(e ∘ layU)` exactly the evaluations of all terms along `slot`. Thus for an initial-segment slot the first colour is certified, including terms not selected by the question.
- `supported_joint_chart`: in that **same** chart choose first-segment representatives for `u` and representatives for `e(layA(z))`. Their combined supports plus one point have size `< ν`. Restricting the terms to this suborder preserves their evaluations. Removing the marks by injective reindexing of `B.Compares` gives the two diagrams for the original list, with no injectivity restriction on the list itself. The concrete specialization was also checked: take the kind-1 horizontal presentation on `eligibleTail layout.T (Order.succ source.source.samples.L.card)`, the ordinal initial segment `ν.ord.ToType ↪o μ.ord.ToType`, and `z` from `infra_84_questioned_C_factor_general B`; rewrite using `F.ZC = B.jAH.mapOcc ∘ z`. All three helpers and the specialization printed just `[propext, Classical.choice, Quot.sound]`.

**Next implication to prove:** for the fixed designation, choose such a chart and representatives so that the question is designated and **every** designated term over the small support has a tagged reading in the *same* chart. A sufficient range criterion is that each evaluation outside `e(layU[U])` lies in `e(layA[B.AH])`. Equivalently for the milestone, a simultaneous match of joint diagrams fixing the questioned readings suffices; pointwise equality in a preselected chart is not required. Having a representative for each `e(layA(z))` does not imply this criterion for other substitutions of those labels. Anchoring a second embedding on `AH` changes the chart map; the two range descriptions cannot simply be combined. Do not spend the next attempt on cross-ambient coherence or on the support cardinality.

One possible relaxation if the labels of the second part depend on `B`: keep the label type, arity, natural relation and colour type fixed, but take the supremum of the testing functions over *all* families `D : Set (Set lab × Set (Fin 2))` before choosing the tail. This is a small index type, so the supremum at a fixed arity is still a cardinal in the same universe. Prove the resulting uniform domination explicitly if using this variant. It does **not** make an arbitrary subset of realized terms definable by labels and colours.

### One-leg testing reduction: steps 1–2 completed

The general mixed-level testing machinery now includes [`infra_79s_shrink_one_query_leg`](./AEC/Section7/infra_79s_id_testing.lean): freeze any bounded tuple (including the candidate and a chosen list from the opposite leg) as tuple coordinates, section the second ambient to level `ν`, and use same-type agreement to extend agreement from small queries to every joint list of size `< ν`. The result accepts arbitrary working schemes and does not require either ambient to be the constructor's preferred layout.

The wrapper [`infra_79s_id_testing_one_query_leg`](./AEC/Section7/infra_79s_id_testing.lean) supplies a tail and a query bound `τ < ν` from `infra_79s_id_testing`. For fixed levels and tuple-size bound `σ`, this `τ` is selected before the base object, ambient objects, candidate tuples, and frozen opposite-leg coordinates. Thus the bound needed for the mixed test is obtained by adding the size of the frozen tuple to `τ`; it is not chosen from the questioned list.

Both declarations compile. This completes the abstract one-leg reduction and its uniform-bound step, **not** `infra_84_questioned_small_test_general`: the target has no hypothesis that either questioned leg is bounded, and the reduction does not prove that one is bounded or solve the arbitrary-`B` chart-coverage implication above. Next, connect this reduction to the target only after establishing the needed small-leg condition without strengthening the theorem.

## 2. How to construct and test the chart in the canonical case

- Start with `H ↪o H'` and colour its initial segment `0` and the appended strip `1`. For the `U`-part, represent an occurrence by a kind-1 term over `H` and carry the term along the inclusion. Use `chPullRealize_mapT` and surjectivity, not an arbitrary isomorphism on the empty list.
- For the `AH`-part, test the following finite-stage lemma first. For an X-label with horizontal arity `n`, evaluate it on the identity tuple in `Fin n`; map the value across `X → Y` there; choose a Y-term representing the result over `Fin n`. Prove, using [XY naturality](./AEC/Section8/infra_83_XY_natural_general.lean), that substitution along **any** increasing `Fin n ↪o H'` has the same Y-value as first substituting the X-term and then crossing the edge. For pulled labels `n = stage + 1`, so this finite base is nonempty. The chosen Y-term can use fewer than `n` positions: to use a *label-only* designation, encode it as a Y-label on the **full original stage** (allow unused positions in its internal chart term), and prove this encoding commutes with substitution. Verify both that every such designated term lands in the edge image and that every required edge image has such a representative. A semantic image predicate alone is not the [definition of `Designated`](./AEC/Section4/DesignatedTesting.lean).
- At the evaluation/constructor sites, use the actual [`Yo`, `eYo`, and `inclo` equations](./AEC/Section8/infra_83_eval_template_general.lean) and the two `lay*raw` equations to get joint term readings. Check what is exported: `Template83ChartProvenance.baseTerms` certifies the **X** side. Do not treat the Y equations local to the constructor as projections from arbitrary source data.
- Take `I₀` to be the union of the finite horizontal supports of the designated representatives of the question, with one extra position if necessary. Its inherited order and colouring suffice. The support size is at most `max ℵ₀ (size of question)`; the [term-count lemma `mk_terms_le`](./AEC/Section4/DesignatedTesting.lean) gives `#E ≤ max (max #I₀ #labels) ℵ₀ < ν` on the chosen tail. This needs no regularity of `ν`. **Do not try to build a scheme object of size `#I₀`.** Evaluate its terms by inclusion into the actual `H'` presentation.
- Extend `H'` to `J = H' ⊕ₗ μ.ord.ToType`. This well-order has size `μ` and is padded. Use the mixed-level [`NaturalPresentationT.arrow`](./AEC/Section6/NaturalPresentationT.lean) and diagram preservation to carry the enumerated list from level `ν` to level `μ`. Its readings in both ambients have the same diagram there. This is a way to meet item 2 without assuming `IsWorkingPackage W` in the selected theorem; the existing saturation wrapper takes that additional input.

**If only the canonical case works:** the next lemma to attempt is bounded transfer: transfer the canonical enumerated diagram to tagged parameters of the specified `B` while fixing the questioned readings in both ambients. Whole-object identification is unnecessary. Conversely, an embedding of `B.AH` *into* a larger canonical strip does not pull a test outside its range back into `B.AH`. If bounded transfer or an independent construction for arbitrary `B` cannot be justified, report the exact missing implication. The [downstream theorem](./AEC/Section8/infra_84_small_witness_general.lean) only needs a chosen layout; preserving chart provenance at construction time could finish that paper-facing route, but **changing to that route is not a proof of the selected statement**.

## 3. Turn the local chart into a small witness

This replaces the previous plan's global-arrow/per-list-coherence step. Do not use the fixed-arrow `DesignatedTestingClause` on all of `H'`.

1. Use [`WorkingScheme.diagram_iso`](./AEC/Section5/WorkingScheme.lean) **at level `μ`**, on the entire parameter list indexed by `E` from milestone 1. Obtain one structural isomorphism from each ambient to `N.pres J` matching every parameter on that list. Apply the respective isomorphisms to `v` and `v'`. Choose terms for their images using [`NaturalPresentation.exists_termRep`](./AEC/Section6/General615.lean). These give two placements over `I₀`, with slot `I₀ ↪o J`. No compatibility of independently chosen arrows on different questions is required.
2. If the placements agreed on all designated terms of `I₀`, evaluate on the questioned term list and transport back through those same isomorphisms. That contradicts `hdis`. By contraposition of `N.natRel.DesignatedTester`, there is a set `Y ⊆ E` of size at most `g (max σ ℵ₀)` on which the **enumeration of `Y`** separates. To justify “enumeration”: if the joint diagrams agreed on `Subtype.val : Y → _`, `NatRel.reindex` along `Sum.map id` of the index map would give agreement for *any* list from `Y`, repetitions included.
3. Use [`NaturalPresentation.natDiag_of_diagramEq`](./AEC/Section6/General615.lean) contrapositively to get actual disagreement on the enumeration in `N.pres J`. Split `Y` by its two tags, transport back through the fixed isomorphisms and reindex to `F.candT`/`F.candT'`. The two index types have sum equivalent to `Y`, so the sum of their cardinals is `#Y`. If the enlarged list included the mark for `B.Compares`, discard its auxiliary slots **before** applying the tester; do not infer disagreement after dropping coordinates from a disagreeing list.

**Scope of verification:** the abstract step from failed `AgreeOnTerms` to a separating enumeration was checked in Lean against `AEC.Section7.GeneralDesignatedTesting` alone: `#print axioms boundedChartTest` returned `[propext, Classical.choice, Quot.sound]`. This checks the tester's output shape; it does not verify the local chart or the transport proof.

<details><summary>Reproducible extraction check (input to <code>lake env lean --stdin</code>)</summary>

```lean
import AEC.Section7.GeneralDesignatedTesting
open AEC Cardinal
universe u
variable {L I α : Type u} {a : L → ℕ} [LinearOrder I] [Nonempty I] [WellFoundedLT I]
  {N : NatRel L a} {m : ℕ} {D : Set (Set L × Set (Fin m))} {κ : I → Fin m}
  {g : Cardinal.{u} → Cardinal.{u}} {σ : Cardinal.{u}} {P Q : Placement L a I α}

theorem boundedChartTest (hg : N.DesignatedTester D g) (hm : Monotone κ)
    (hs : ℵ₀ ≤ σ) (ha : #α ≤ σ)
    (hd : ¬ N.AgreeOnTerms P Q {t | Designated D κ t}) :
    ∃ Y : Set (SupportTerm L a I), (∀ t ∈ Y, Designated D κ t) ∧ #Y ≤ g σ ∧
      ¬ N.R (P.joint (Subtype.val : Y → _)) (Q.joint (Subtype.val : Y → _)) := by
  classical
  by_contra hn
  apply hd (hg κ hm σ hs ha P Q ?_)
  intro Y hY hcard β par hp
  have hy : N.R (P.joint (Subtype.val : Y → _)) (Q.joint (Subtype.val : Y → _)) :=
    by_contra fun h => hn ⟨Y, hY, hcard, h⟩
  let f := Sum.map (id : α → α) (fun b => (⟨par b, hp b⟩ : Y))
  have he (R : Placement L a I α) : R.joint par = fun i => R.joint Subtype.val (f i) := by
    funext i; cases i <;> rfl
  rw [he P, he Q]
  exact N.reindex _ _ f hy

#print axioms boundedChartTest
```

</details>

## 4. Choose the tail once and check completion

Start inside `layout.eligible`, remove the initial segment below the chart-language/label thresholds, and fix `N`, the parts and their tester `g` there. Use [closure inside that eligible subclass](./AEC/Section7/ClosureLevelT.lean) to obtain the final unbounded `T` with `ℵ₀ < ν` and `g τ < ν` for every infinite `τ < ν`. Then `k ν σ := g (max σ ℵ₀)` works for finite and infinite `σ`. The *intermediate* size `#E` can depend on the question; the *output* bound cannot. Never assume that the intersection of two arbitrary unbounded tails is unbounded.

Finish only when the unchanged selected declaration and its caller build, `#print axioms AEC.infra_84_questioned_small_test_general` contains no `sorryAx`, and the full build, axiom audit and proof-hole board checks pass. Neither a proof for one `B` under an extra chart hypothesis nor a green build that still warns about `sorry` meets that criterion.
