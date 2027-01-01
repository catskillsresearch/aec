### `infra_14_2_plus` re-proved with basis partitions; provisional on `infra_10_5_omit_union` (Dec 8)

- Picked from `todo/` as the easiest hole whose cited results are all proved (Lemma 11.4).
- Fidelity fix (interpretation, matching the paper's statement): Lemma 14.2 (aec.tex 5278) chooses
  "witnessing global basis partitions (H_s⁻) and (H_s⁺)". The first proof (8d5f71c) met only the
  old Lean statement (card + span), using all pieces of `Y` as a spanning, non-independent top.
  Now `PX.IsBasisPartition HX` / `PY.IsBasisPartition HY` (`AEC/Section14/BasisPartition.lean`:
  pieces disjoint in the top, union finitely independent in the sense of Def 10.3) is a
  hypothesis of `infra_14_2_plus` and a conclusion of `infra_14_2_minus`, `infra_14_2_plus`,
  `infra_14_2_partitions`, `infra_14_2_remaining`, `infra_14_2_assemble` and `lemma_14_2`
  (7423788). `hls0 : ls K ≤ D.lam0` was added with it (λ₀ is a closed level, aec.tex 3992/4078;
  Theorem 10.5 needs it, and Sections 10 and 11 already carry it).
- Proof (paper's route). Theorem 10.5 is packaged as a finitary Mathlib matroid
  (`AEC/Section10/PointMatroid.lean`: `pointMatroid`, with `infra_pm_indep_insert`,
  `infra_pm_augment` (Steinitz exchange `pm_steinitz`), `infra_pm_closure`, `infra_pm_indep_map`,
  `infra_pm_closure_map`). Proper faces: `HY s = h_s[HX s]`, independent and spanning the lower
  pieces at every proper face ("Thus h_s[H_s⁻] is a relative basis at s"). Lemma 11.4's
  assembly is `infra_pm_cube_assemble` (induction on faces, contraction by the lower pieces). Top
  ("Complete them by a relative basis at its top"): a basis `I` of `A ∪ T` containing the lower
  union `A`, where `T` = all pieces of `Y`; `HY top = I \ A`. Card: `≤ |T| = κ_top` (uses hγ);
  `≥` because `A ∪ H⁺_top` is independent (`infra_pm_skew`) and bases of `(M ／ A)` restricted to
  `(A ∪ T) \ A` have one cardinality ("relative rank is invariant").
- `#print axioms infra_14_2_plus`: only sorryAx, inherited solely from `infra_10_5_omit_union`
  (open, via `infra_10_5_pregeom_idem` / `infra_10_5_exch_finite` in Theorem 10.5). So
  `infra_14_2_plus`, `infra_pm_augment` and `infra_pm_closure` are provisional, and done once
  `omit_union` is.
- `hγ : ℵ₀ ≤ γ` (interpretation, from the first proof) is still needed: Section 14 fixes γ "from
  Theorem 13.5 ... In particular γ > λ₀", as `theorem_14_3` has.
- Note: `lemma_11_4`'s Lean statement is weaker than aec.tex 4356 ("For each active s, choose any
  basis B_s of P(X_s) over D_s(X). Then the B_s form a witnessing partition for X");
  `infra_pm_cube_assemble` has that content in matroid form.

### `infra_14_2_subcubes`: basis partitions and `λ₀ < γ` passed in (Dec 8) — interpretation, NOT a repair

- The subcubes are built inside the fixed *witnessing global basis partitions* (aec.tex 5278: "One
  can choose witnessing global basis partitions (H_s⁻) and (H_s⁺) ... Fix such partitions"). The
  proof uses the basis half: "The selected pieces are subsets of the single global independent
  basis and hence are independent together", and "Being subsets of the same global basis proves
  the relative independence requirement for their inclusions". So `infra_14_2_subcubes` now takes
  `hbasX : PX.IsBasisPartition HX`, `hbasY : PY.IsBasisPartition HY`, supplied by
  `infra_14_2_partitions` in `infra_14_2_remaining`.
- The Löwenheim–Skolem stage needs `LS(K) ≤ λ₀ ≤ χ`: "Their sizes are at most χ: the LS bound,
  point, retained smaller vertices, and requested data all fit within that cardinal" (the point
  `M₀` has size `λ₀`). Section 14's standing choice says "In particular γ > λ₀". So
  `hγ0 : D.lam0 < γ` is added to `lemma_14_2`, `infra_14_2_assemble`, `infra_14_2_remaining` and
  `infra_14_2_subcubes`, and `hγ`, `hls0` are passed to `infra_14_2_subcubes`. `theorem_14_3`
  picks `γ` existentially, so it can meet this.
- With this, `infra_14_2_subcubes` is the only sorry under `lemma_14_2`.

### Corollary 14.4 zero-axis step pre-decomposed; `LS(K) ≤ λ₀` threaded (Dec 8) — interpretation, NOT a repair

- `infra_14_4_zero` (aec.tex 5352: "On zero axes the only active piece is a basis of the whole
  point geometry. Its size is the model cardinality by Corollary 10.10") is now proved from two new
  stubs and `corollary_10_10`'s rank clause:
  `infra_14_4_basis` (Theorem 10.5: "In particular bases exist") and `infra_14_4_zero_system`
  (the zero-axis pointed system with the basis as its one piece).
- The basis needs Theorem 10.5's setting `LS(K) ≤ λ₀`. λ₀ is "a sufficiently closed single-model
  level", Proposition 10.2, and `corollary_10_10` already assumes it. So `hls0` is added to
  `infra_14_4_zero`, `infra_14_4_remaining`, `infra_14_4_assemble` and `corollary_14_4`. The open
  hole `infra_14_5_point` now also records `ls K ≤ D.lam0` for its minimal data, which comes from
  Proposition 10.2. `K.Mem M.M` follows from `M.copy_strong`, so no membership hypothesis is needed.

### Lemma 14.2: subcube arrows land in the systems re-pieced by the fixed partitions (Dec 8) — interpretation, NOT a repair

- `GeometricArrow` requires `onVertex s '' U.piece ⊆ X.piece` (`extends_piece`). The old statement
  asked for `intoX : GeometricArrow UX X` with pieces landing in, and for nongrowing `s` equal to,
  the chosen partition `HX`. That forces `HX s ⊆ X.piece s`, which fails whenever the chosen basis
  partition is not `X`'s own named pieces. That is the usual case: the plus-side partition is
  transported from the minus side. The paper never names `X`'s pieces. Def 14.1 says "The bases
  are not named", and Lemma 14.2 says "Their witnessing pieces are subsets I_s± ⊆ H_s±", relative
  to the fixed partitions.
- Fix: in `lemma_14_2`, `infra_14_2_assemble`, `infra_14_2_remaining` and `infra_14_2_subcubes`,
  the arrows `intoX`, `intoY`, `oldX`, `oldY` now land in `X.repiece HX` and `Y.repiece HY`, which
  have the same vertices and inclusions as `X` and `Y` with the fixed partitions as pieces. Arrow
  pointedness is stated vertexwise: `(intoX.onVertex t).comp (PUX.copy t) = PX.copy t`.

### `infra_14_2_subcubes` pre-decomposed; `hγbasis` threaded (Dec 8) — interpretation, NOT a repair

- Assembled (aec.tex 5302–5326, "We construct the desired subsystems by a countable closure
  process, on both sides and at all the finitely many vertices") from four new stubs:
  - `infra_14_2_su_union` (5312 "Take the unions of the chosen models through the countable
    process ... the AEC chain axioms give strong limit models U_{t,-} ≤_K X_{t,-}"): an increasing
    ω-sequence of strong submodels of one model has a strong union whose image is the union.
  - `infra_14_2_su_ls_closure` (5304–5310 "At each finite stage choose, by the Löwenheim–Skolem
    axiom, strong submodels of the ambient vertices containing all requests so far ... These
    operations make at most χ requests at each stage"): finitely many ambient models, a seed of
    ≤ χ requests and a rule `R` making finitely many requests per element give strong submodels of
    size ≤ χ containing the seed and closed under `R`.
  - `infra_14_2_su_small` (5306 "the LS bound, point, retained smaller vertices, and requested
    data all fit within that cardinal"; (16) at 5274 "Corollary 10.10 shows that the same formula
    gives ‖X_t‖"): a vertex of size < κ has size ≤ χ.
  - `infra_14_2_su_system` (5314–5326 "Put I_{s,-} = H_{s,-} ∩ P(U_{s,-}) ... Therefore P(U_{t,-}) =
    cl(⋃ I_{s,-}) ... Being subsets of the same global basis proves the relative independence
    requirement"): closed submodels on one side form a pointed subsystem with pieces `H_s ∩ U_s`,
    an arrow into `X.repiece HX`, and every old subsystem inside them factors through it.
- The request rule: the inclusions `s ⊆ t`, `h_t` and `h_t⁻¹` on proper faces, and for each point
  a finite support from the basis pieces below its vertex (each coordinate requested at its own
  label). The seed: the requests, the copies of `M₀`, every vertex of size < κ in full, every
  nongrowing piece in full ("Nongrowing pieces and vertices were retained in full"), and at each
  `s ∈ Q` χ fresh coordinates of `H_s±` chosen outside all requests. Since old subsystems lie inside
  the requests, these are fresh for every old subsystem ("There are enough coordinates since
  |H_s±| = κ and the old piece has size at most χ < κ"). Both sides choose their fresh coordinates
  separately; the h-closure keeps the faces matched.
- Interpretation (not a repair): `hγbasis` added to `infra_14_2_subcubes`, `infra_14_2_remaining`,
  `infra_14_2_assemble` and `lemma_14_2`. It is Section 14's standing choice of γ (aec.tex 5266:
  "Choose it strictly above the no-growth threshold λ of Corollary 10.10 ... In every pointed model
  of cardinality at least γ, model cardinality equals the cardinality of a basis of its point
  geometry"), in the form of Corollary 10.10's rank clause. `theorem_14_3` discharges it by
  choosing γ above Cor 10.10's λ. The retained-vertex bound (16) needs it: a vertex of size < κ is
  retained in full, and its size must be ≤ χ.
- `infra_10_7_prime_avoid` (Dec 8, Proposition 10.7 helper, for `infra_10_7_st_chain`; aec.tex 4082
  "One may keep the chain inside N: at each step primeness embeds the required all-dominated increment into N..."; uses Theorem 7.13(3) primeness, aec.tex 3071):
  inside a λ₀-model N, a λ₀-model M' ≤ N containing A ≤ N and finitely many points ys, omitting a
  point y outside cl(P(A) ∪ ys) — exactly the `IsProductOverModel` clause. Hypothesis is
  independence over P(A) ∪ ys, not only P(A): a point in that closure lies in every such M'. Reduced
  to the stub `infra_10_7_prime_hull` (placed all-dominated hull; its points are in cl(P(A) ∪ ys)).
- `infra_14_2_su_union` DONE (Dec 8): the ω-chain of factor embeddings (strong by coherence),
  `K.chain_union` and `K.chain_upper`; the union's image is the union of the images by
  `ChainUnion.covers`.

#### `infra_14_2_su_ls_closure` DONE (Dec 8)
Stages `T₀ = seed`, `T_{k+1} = T_k ∪ ranges of the LS hulls of T_k ∪ R(those ranges)`; each stage
has size ≤ χ (finitely many indices, finite requests per element); per index the hulls increase,
and `infra_14_2_su_union` gives the strong union (aec.tex 5304–5312).
- `infra_713s_continuity` (aec.tex 3077) pre-decomposed: `infra_713s_cont_finite` (finite sublists
  stay tied free at the union of a Def 7.7 chain) and `infra_713s_cont_whole` (finite data
  determine the whole tied-free lift); the Def 7.7 tail is the closure tail `Cl.tail`.

#### `infra_14_2_su_system` DONE (Dec 8)
Vertices `U_t`, inclusions factored through the ambient ones (strong by coherence), copies of `M₀`
factored (Δ by `Delta_reflect`), independence pulled back (`infra_pm_indep_map`), pieces
`i_s⁻¹ H_s`. `P(U_t) = cl(⋃ I_s)` (aec.tex 5318): ⊆ by the requested finite supports and the
pull-back of closure along `i_t` (`su_inClosure_preimage`); ⊇ since points transport
(`point_image` / `point_of_image`). Old subsystems inside the `U_t` factor; their arrows keep the
relative independence ("Being subsets of the same global basis proves the relative independence
requirement for their inclusions").

#### `infra_14_2_su_small` DONE; Lemma 14.2 sorry-free (Dec 8)
(16) at a vertex `t` with `γ ≤ ‖X_t‖`: the lower pieces `⋃_{s ⊆ t} X.le(H_s)` are independent
(transport from the top, `infra_pm_indep_map`, and the basis partition) and span `P(X_t)`, so
`hγbasis` gives `‖X_t‖ = |⋃ H_s|`. If `‖X_t‖ < κ` then every `κ_s < κ` (s ⊆ t), hence `≤ χ`, and
the finite union has size `≤ χ`. With this, `infra_14_2_subcubes`, `infra_14_2_remaining`,
`infra_14_2_assemble` and `lemma_14_2` are sorry-free: `#print axioms lemma_14_2` = propext,
Classical.choice, Quot.sound. Open consumer note: `theorem_14_3` must discharge `hγbasis` by
choosing γ above Corollary 10.10's λ (Cor 10.10's rank clause).

### Items 1–2 audit (Dec 15, after fc462067)

**Item 1, `hγΔ : D.diagramBound ≤ γ` on Lemma 14.2 (kept; INTERPRETATION, re-justified).** aec.tex 5188: "Fix a common uniform level γ from Theorem 13.5, for all the geometric shapes and their exact boundary assertions. Choose it strictly above the no-growth threshold λ of Corollary 10.10, and above all fixed point and single-model thresholds." Lemma 14.2 (5198) then speaks of "a cardinal χ with γ ≤ χ < κ" for that fixed γ. The planned removal (raise γ inside the proof to `max γ D.diagramBound`) does not work: χ is given with `γ ≤ χ` only, the subcubes `U±` are pointed (so of size ≥ `D.diagramBound` by `MinimalData.HasDiagram.card`) and spanned by pieces of size ≤ χ (Definition 11.1 span), and Corollary 10.10 (`hγbasis`) makes their size the size of a spanning basis, ≤ χ. When `γ ≤ χ < D.diagramBound ≤ κ` the conclusion is unsatisfiable while the hypotheses are not, so without `hγΔ` the Lean statement would be false. `hγΔ` is therefore the section's standing choice of γ, of the same kind as the already present `hγ0` (γ > λ₀) and `hγbasis` (Corollary 10.10), and it stays on `lemma_14_2` / `infra_14_2_assemble` / `infra_14_2_remaining` / `infra_14_2_subcubes`. Flagged for Lars: this is a hypothesis on a paper-result statement, justified only as the section-level choice of γ.
- REPAIR OF STUB DECOMPOSITION: Theorem 14.3 makes the choice itself. `infra_14_3_remaining` now asks `infra_14_3_base` for a level above `max (succ λ) D.diagramBound` and passes `hγΔ` to `infra_14_3_step` (new stub hypothesis), which applies Lemma 14.2. `theorem_14_3`'s statement is unchanged (it already chooses γ existentially).

**Item 2, `D.HasDiagram` on Corollary 14.4's chain (kept; INTERPRETATION, statement text).** aec.tex 5292: "Corollary 14.4 (Pointed categoricity on a tail). For every cardinal κ ≥ γ, any two models of cardinality κ carrying the fixed point pattern are pointedly isomorphic." Proof (5294): "On zero axes the only active piece is a basis of the whole point geometry. Its size is the model cardinality by Corollary 10.10. Apply Theorem 14.3 with the one-element cardinal assignment κ. The boundary is empty." "Carrying the fixed point pattern" is part of the paper's statement, and the pattern is the copy of M₀ whose enumeration has diagram ∆ (4017 "whose enumeration has diagram ∆"; 5304 "so M has the required point pattern"). So the hypotheses `D.HasDiagram M.M M.copy` / `D.HasDiagram N.M N.copy` on `corollary_14_4`, `infra_14_4_assemble`, `infra_14_4_remaining`, `infra_14_4_zero` and `infra_14_4_zero_system` are the statement's own and stay, labelled INTERPRETATION in each file. Theorem 14.5 supplies them (`infra_14_5_point_pattern`, proved, following 5300).


### infra_14_3_step strength recheck and handoff (Dec 15, after f84cc3d9)

Board at f84cc3d9: 1 sorry (`infra_14_3_step`, now open), 1995 done, 16 provisional, 0 problems. theorem_12_2, lemma_12_6, lemma_12_3, lemma_12_5 are sorryAx-free and done. theorem_1_2, theorem_1_3, theorem_14_3, corollary_14_4, theorem_14_5 and their assemblies are provisional, waiting only on `infra_14_3_step`.

Strength recheck of `infra_14_3_step` (both directions), against aec.tex 5250 "Theorem 14.3 (Exact lifting at every larger cardinal). For every finite allowed shape and every monotone assignment (κ_s : s ∈ L) of cardinals at least γ, any prescribed boundary isomorphism between two systems with that assignment extends to an isomorphism of their tops." and 5252 "We induct on the cardinal κ = max_{s∈L} κ_s, proving the assertion simultaneously for all finite shapes and all assignments with that maximum. ... Suppose κ > γ and the assertion is known at every smaller maximum.":
* induction hypothesis `ih`: every shape, every assignment ≥ γ with all κ_s < κ (= "known at every smaller maximum", simultaneous in the number of axes as 5272 requires: "since it is simultaneous in the number of axes and its maximum decreased") — matches, not stronger;
* conclusion: every shape and assignment with max = κ (`_hmax`, `_hreach`), pointed systems and pointed h, conclusion `BoundaryExtendsToTop` — matches the theorem's conclusion for that maximum, not weaker;
* `hγΔ`, `hγbasis`, `hγ0`, `hls0`: the section's standing choice of γ (5188 "above all fixed point and single-model thresholds"; already recorded as INTERPRETATION / REPAIR OF STUB DECOMPOSITION) and Lemma 14.2's inputs — no extra paper hypothesis.
Verdict: matches; no restatement.

Suggested smallest-stub split for `infra_14_3_step` (5254–5280), to be done before any fill:
(a) inactive top: the prescribed map gives the conclusion (5254 "an inactive top equals a proper active vertex"; reuse the Theorem 12.2 inactive case);
(b) the growing label set Q = {s : κ_s = κ} is upward closed (5266);
(c) the enlarged shape L' = L ∪ {s ∪ {k} : s ∈ Q} on n+1 axes is admissible, and its assignment (old sizes, χ on new labels) is monotone, ≥ γ, with max < κ (5268);
(d) initial stage: Lemma 14.2 on both sides at χ < κ, then ih gives f₀ (5262);
(e) successor stage: Lemma 14.2 extension part (exactly χ new coordinates on Q, none elsewhere) (5264);
(f) the two layers U_i → U_{i+1} as one system of shape L' with the boundary prescription f_i ∪ h_t, commuting on subfaces (5268–5270);
(g) ih on L' gives f_{i+1} extending f_i and h_t (5270);
(h) limit stage: componentwise unions are systems (strong submodels by the AEC union axiom, pieces independent by finite character, spanning), f_i = ⋃_{j<i} f_j (5272–5274);
(i) cardinal bounds at proper stages: successor κ = τ⁺ (χ = τ), regular limit, singular (5276–5280);
(j) equal piece sizes on the two sides at every stage (5282);
(k) final union: cofinal enumeration segments give the original systems; ⋃ f_i is the top isomorphism (5284);
(l) assembly (transfinite recursion on i < cf κ).
Likely missing Lean infrastructure: adding an axis to a geometric system (two-layer system of shape L'), and unions of continuous chains of pointed geometric systems; check Section 11/12/13 for existing pieces (e.g. `ChainUnionAt`, `PlusBoundaryExt` in Section12/UpperTree.lean) before writing new ones.


### Session Dec 15 (from ef167ed0): split of infra_14_3_step

* Split `infra_14_3_step` (REPAIR OF STUB DECOMPOSITION; assembly proved; aec.tex 5254–5284, quoted in each stub header). Assembly: if the top is inactive, `infra_14_3_st_inactive` (5254 "As before, an inactive top equals a proper active vertex and its prescribed map already gives the conclusion"); otherwise fix the partitions of Lemma 14.2 (`infra_14_2_partitions`, 5254 "Choose the global basis partitions of Lemma 14.2"), take the directed family of stages covering both tops (`infra_14_3_st_chain`) and read off the top isomorphism (`infra_14_3_st_final`, 5284 "The union of the f_i is an onto isomorphism of the tops with every prescribed restriction").
* New definitions in Section14/LiftStage.lean (definition file, not a board node): `LiftCube` (the subcubes U± of a stage, 5256–5258: arrows into X, Y re-pieced by the fixed partitions; pieces H_s ∩ P(U_s), 5322 "Put I_{s,-} = H_{s,-} ∩ P(U_{s,-})"; vertices of size < κ and nongrowing pieces retained in full; growing pieces of one size ρ ∈ [γ, κ); proper-face ranges matched by h), `LiftStage` (a cube with the top map f of the full system isomorphism, 5256 "compatible full system isomorphisms f_i: U_i⁻ ≃ U_i⁺. Every proper-face restriction of f_i is the given h_t on that subface"), `LiftStage.Le` (extension), `LiftCube.imgX/imgY`.
* Stubs: st_inactive, st_final, st_upclosed (5266), st_init_assign (5262), st_ext_assign (5268), st_restrict (5262), st_full (5256), st_glue (5268, adding an axis without a uniform level), st_layer_bdry (5270), st_cubes (5262), st_succ_cubes (5264), st_limit (5272–5274), st_card_cof (5276–5280), st_card_incr (5282); sub-assemblies to be written: st_initial (5262), st_succ (5264–5270), st_chain (5256–5282).
  * Corrected (formerly recorded as an INTERPRETATION; Dec 15): aec.tex 5276 resulted from interleaved text in an early copy, two sentences interleaved ("coherent,At a nonzeroso f_i is limitan ontoi < isomorphismδ, ..."). The reading is confirmed against source/eventual.pdf, which reads: "At a nonzero limit i < δ, take componentwise unions and put f_i = ⋃_{j<i} f_j. The maps are coherent, so f_i is an onto isomorphism between these unions, with its required face restrictions." AEC/Section14/text.md (from which aec.tex is generated) was corrected to the PDF text and the stray line "S" above it dropped. Not an interpretation and not a repair of the English proof. (`infra_14_3_st_limit`)
  * INTERPRETATION: the three cardinal cases of 5276–5280 (successor, regular limit, singular) are instances of one bound, fewer than cf(κ) cardinals below κ have sum below κ (`infra_14_3_st_card_cof`); the equal-size claim at limits (5282 "At a limit their sizes are the same cardinal sum of the initial piece and the previously added disjoint pieces") is `infra_14_3_st_card_incr`.
  * INTERPRETATION: "all growing pieces at stage i have the same cardinality ρ_i" (5258) is read for the labels with κ_s = κ, on both sides (`LiftCube.growX/growY`).
  * Not a repair of the English proof: the step follows the paper's route (initial stage by Lemma 14.2 and the induction hypothesis, successor by adding an axis, unions at limits).

* `infra_14_3_st_inactive` proved (aec.tex 5254): with u the largest active label, the inclusions X_u → X_univ and X_b → X_s (b largest active in s) are bijective at sizes ≥ γ, so the top map is h_u transported, and it restricts to h_s on every proper face through h_b. REPAIR OF STUB DECOMPOSITION: added `hγinact` (inactive vertices equal their largest active lower vertex at sizes ≥ γ) to `infra_14_3_step` and `infra_14_3_st_inactive`; it is the section's standing choice of γ, aec.tex 5188 "Choose it strictly above the no-growth threshold λ of Corollary 10.10", 5196 "It also shows that an inactive vertex equals X_{a_L(t)}". `infra_14_3_remaining` now chooses γ also above the threshold of `infra_12_2_inactive_bij`. No new paper hypothesis; not a repair of the English proof.

* `infra_14_3_st_restrict` proved (aec.tex 5262 "whose proper-face maps are the restrictions of the given prescription"): on a proper face, h_s∘intoX factors through intoY because h_s[range intoX] = range intoY (Lemma 14.2(3)); the factor is bijective, commutes with the inclusions by h.comm and the arrow squares, and is pointed. No departure.

* `infra_14_3_st_full` proved (aec.tex 5256 "compatible full system isomorphisms f_i ... Every proper-face restriction of f_i is the given h_t on that subface"): the stage's top map at the top and the restriction of h (`infra_14_3_st_restrict`) on proper faces; commutation into the top is `LiftStage.top_face`. Paper-order exception: proved after the restriction step of 5262, which it uses. No departure.

* Fixed two deprecation warnings in `infra_14_3_st_full` (dif_pos/dif_neg replaced by dite_eq_left_of_eq_true/dite_eq_right_of_eq_false); proof unchanged.

* `infra_14_3_st_init_assign` proved (aec.tex 5262 "This gives systems with the same piece sizes and maximum below κ"): κ_s on retained labels, χ on growing ones; monotone since a retained label below a growing one has κ_s ≤ χ, and a growing label is never below a retained one. No departure.

* `infra_14_3_st_upclosed` proved (aec.tex 5266 "if s ∈ Q and s ⊆ t ∈ L, then κ ≤ κ_t ≤ κ, so t ∈ Q"). Paper-order exception: committed before `infra_14_3_st_cubes` (5262) because it was written alongside the initial assignment. No departure.

* `infra_14_3_st_cubes` proved (aec.tex 5262 "Apply Lemma 14.2 on both sides"): `infra_14_2_subcubes` at the fixed partitions packaged as a `LiftCube` with ρ = χ. REPAIR OF STUB DECOMPOSITION: `infra_14_2_subcubes` now also concludes the selected pieces I_s = H_s ∩ P(U_s) (aec.tex 5322 "Put I_{s,-} = H_{s,-} ∩ P(U_{s,-})") and the vertex bound ≤ χ (aec.tex 5306 "Their sizes are at most χ"), both already established in its proof (from `infra_14_2_su_system` and `infra_14_2_su_ls_closure`); `infra_14_2_remaining` discards them. Lemma 14.2's statement is unchanged. Not a repair of the English proof.

* `infra_14_3_st_initial` proved (aec.tex 5262 "Apply Lemma 14.2 on both sides. This gives systems with the same piece sizes and maximum below κ, whose proper-face maps are the restrictions of the given prescription. The induction hypothesis at that maximum supplies f_0"): cubes (`infra_14_3_st_cubes`), restricted prescription (`infra_14_3_st_restrict`), the initial assignment (`infra_14_3_st_init_assign`: retained pieces equal H_s, so have size κ_s; growing pieces have size χ), and the induction hypothesis gives the top map. No departure.

* `infra_14_3_st_succ_cubes` proved (aec.tex 5264 "Apply the extension part of Lemma 14.2. It produces U_{i+1±} containing the old systems and the requested segments, with exactly χ new independent coordinates at every label in Q"): `infra_14_2_subcubes` with the old cube's vertices added to the requests (at most χ, finitely many vertices); the added part of a growing piece has size χ: at most χ since the new piece has size χ, at least χ since it contains the χ fresh coordinates outside the old cube. No departure.

* `infra_14_3_st_ext_assign` proved (aec.tex 5268 "Comparisons among old labels use the old monotonicity, comparisons among new labels use equality to χ, and an old label below a new one has size at most χ by its choice. No new label is contained in an old one. All assigned cardinals are at least γ and the maximum is still strictly below κ"): κ'(t) = χ if the new axis is in t, else σ of the old label; the four inclusion cases are the paper's. No departure.

* `infra_14_3_st_glue` proved (aec.tex 5268 "Regard U_i± → U_{i+1}± as the two layers of systems with active labels L' ... These are valid decompositions: the old and added coordinate sets are disjoint subsets of the fixed global basis, and their unions span the new vertices"): the glued system `Glue115.glued` of Lemma 11.5 (aec.tex 4372) with its layer identifications, pointed by `infra_11_5_glue_pointed`; the piece ranks are the old piece sizes and the complement sizes; the upper copies follow from the lower ones through the layer map. REPAIR OF STUB DECOMPOSITION: `infra_11_5_glue_pointed` is now stated without a uniform level (its hypotheses X.UniformAt μ, Y.UniformAt μ, #C_s = μ and Z.UniformAt μ were unused); its two callers (`infra_11_5_glue`, `infra_12_3_pf_glue`) pass the remaining facts. Not a repair of the English proof.

* `infra_14_3_st_card_cof` proved (aec.tex 5276–5280, the size checks at proper stages): Σ a_i ≤ #ι · sup a_i, sup a_i < κ because #ι < cf κ, and #ι < κ, so the product is below the infinite κ. Paper-order exception: proved before `infra_14_3_st_layer_bdry` (5270), `infra_14_3_st_succ` and `infra_14_3_st_limit` (5272) as an independent lemma. No departure.

* `infra_14_3_st_card_incr` proved (aec.tex 5282 "At a limit their sizes are the same cardinal sum of the initial piece and the previously added disjoint pieces"): a union over a well-order is the disjoint union of the new parts P_i \ ⋃_{j<i} P_j (least index), so its size is the sum of their sizes. Paper-order exception as for `infra_14_3_st_card_cof`. No departure.


### Handoff (Dec 15, after 9398637f): infra_14_3_step

Board at 9398637f: 5 sorry, 2007 done, 17 provisional, 0 problems. Open: `infra_14_3_st_layer_bdry` (5270), `infra_14_3_st_limit` (5272–5274), `infra_14_3_st_final` (5284). Blocked (sub-assemblies with `have := @child.{u}` lines, then sorry): `infra_14_3_st_succ` (5264–5270), `infra_14_3_st_chain` (5256–5282). Proved this session: st_inactive, st_restrict, st_full, st_init_assign, st_upclosed, st_cubes, st_initial, st_succ_cubes, st_ext_assign, st_glue, st_card_cof, st_card_incr. theorem_1_2/1_3, theorem_14_3, corollary_14_4, theorem_14_5 stay provisional until these 5 close.

Plans:
* st_layer_bdry: for a proper t of n+1 axes let s = toOld t; t equals castUp s (last ∉ t) or withLast s (last ∈ t, s proper). Define H.onFace t via le-maps, not casts: Z.le (lab ⊆ t) is bijective when lab = t as Finsets (subst, le_refl); onFace t := Z'.le(lab ⊆ t) ∘ G ∘ (Z.le(lab ⊆ t))⁻¹ with G = φ s or ψ s. comm for t₁ ⊆ t₂: write x = Z.le(lab₁ ⊆ t₁) w, factor through lab₁ ⊆ lab₂ (le_trans), use hφ / hψ / (castUp s₁ ⊆ castUp s₂ ⊆ withLast s₂ with hφ then hφψ); withLast ⊄ castUp (withLast_not_subset_castUp). Strong: strong_of_equiv. Pointed from hφp, hψp and copy_comm.
* st_final: e x := intoY_i (top_i y) for x = intoX_i y; well defined via hdir and Le.2.2 plus injectivity; inverse symmetric (cover Y); map_fun/map_rel: a finite tuple lies in one stage (directedness, induction on Fin m); strong by strong_of_equiv K e (X.inK _); pointed by ptX/top_pt/ptY; faces by top_face.
* st_limit: generalize `infra_14_2_su_union` to a nonempty linear order I : Type u (directLimit_in_class, as in Section2/ChainLift.lean); apply `infra_14_2_su_system` to the union submodels (hle, hcopy, hsupp from one stage: an arrow preserves closure; hUbig from a stage's root); pieces HX ∩ ⋃ ranges = ⋃ imgX by LiftCube.pieceX; retain from any stage; top = union of the stage tops (compatible by Le), built as in st_final.
* st_succ (assembly): `infra_14_3_st_succ_cubes` gives C, keep arrows and increments χ; Q := {s | s ∈ L ∧ κ_s = κ} (`infra_14_3_st_upclosed`); complements C.piece \ keep '' S.piece (IsPieceExtension; empty off Q since retained pieces are H_s on both stages); glue both sides (`infra_14_3_st_glue`); assignment `infra_14_3_st_ext_assign` with σ s = #S.UX.piece s (κ_s retained, ρ_S ≤ χ growing; same on the Y side), new labels χ; boundary `infra_14_3_st_layer_bdry` with φ = a_Y ∘ (full iso of S, `infra_14_3_st_full`) ∘ a_X⁻¹, ψ = b_Y ∘ (restriction of h to C, `infra_14_3_st_restrict`) ∘ b_X⁻¹; ih on extendFamily (Admissible.step hL hQ hQu); T.top := b_Y univ⁻¹ ∘ e ∘ b_X univ; S.Le T from keep arrows and e restricted to the castUp univ face.
* st_chain (assembly; may need its own stubs, e.g. a generic recursion lemma): δ = κ.ord.cof, cofinal α_i, enumerations of the vertices by κ; recursion on i < δ carrying the chain; requests at i = first α_i elements; χ_i = max(γ, small κ_s, old vertex sizes, |α_i|) < κ; at limits `infra_14_3_st_card_cof` bounds the union vertices and `infra_14_3_st_card_incr` (increments χ_j at successors, nothing new at limits) gives the common ρ; I = {i // i < δ}, directed since linear; covering by cofinality.

### Session Dec 15 (from 7f1350b8): remaining Theorem 14.3 step stubs

* `infra_14_3_st_layer_bdry` proved (aec.tex 5270 "Prescribe the boundary maps of these enlarged shapes by f_i on the entire old cube and by the given h_t on every enlarged proper face of the new cube. They commute on all indicated subfaces"): a proper face u of n+1 axes is castUp (toOld u) or withLast (toOld u) (toOld u proper); the face map is φ or ψ at toOld u, transported along the equality leEquiv; commutation splits into the four inclusion cases (castUp/castUp by hφ, castUp/withLast by hφ then hφψ, withLast/withLast by hψ, withLast ⊄ castUp); pointed from hφp/hψp. Same pattern as `infra_12_3_pf_boundary`, whose face-equality helpers it imports. No departure.

* AEC/Section14/text.md: the garbled limit-stage sentence of Theorem 14.3 (aec.tex 5276) replaced with the clean text of source/eventual.pdf ("At a nonzero limit i < δ, take componentwise unions and put f_i = ⋃_{j<i} f_j. The maps are coherent, so f_i is an onto isomorphism between these unions, with its required face restrictions."), joined to the following "The component unions are strong submodels ..." paragraph; stray line "S" dropped. Source text correction against the PDF; no Lean change.

* `infra_14_3_st_succ` proved (aec.tex 5264–5270): `infra_14_3_st_succ_cubes` gives the new cube C with keep arrows; Q = {s ∈ L : κ_s = κ} (`infra_14_3_st_upclosed`); the complements C_s \ keep[S_s] are empty off Q (retained pieces are H_s on both stages) and have size χ on Q; both sides are glued along the keep arrows (`infra_14_3_st_glue`), with old ranks σ_s = κ_s (retained) or ρ_S (growing) and new ranks χ (`infra_14_3_st_ext_assign`); the boundary is f_i (`infra_14_3_st_full`) on the old cube and the restricted h (`infra_14_3_st_restrict`) on the enlarged proper faces (`infra_14_3_st_layer_bdry`); the induction hypothesis on L' gives the new top, which extends f_i on the castUp univ face and restricts to h on proper faces.
  * REPAIR OF STUB DECOMPOSITION: added hypothesis `hρS : ∀ s ∈ L, κ_s < κ → κ_s ≤ S.rho` (the old growing size bounds the retained sizes). Without it the old-label assignment need not be monotone. aec.tex 5268 "The cardinal assignment on L' is monotone. Comparisons among old labels use the old monotonicity", the old monotonicity being that of stage i's own assignment (5262 "systems with the same piece sizes"; 5258 "all growing pieces at stage i have the same cardinality ρ_i < κ, at least γ"). Every stage the construction builds satisfies it (initial and successor ρ = χ, which bounds the retained sizes; limits are sums of earlier ρ_j); `infra_14_3_st_chain` supplies it. No paper hypothesis added; not a repair of the English proof.

* Split of `infra_14_3_st_limit` (aec.tex 5272–5274) into stubs, assembly proved. REPAIR OF STUB DECOMPOSITION (no hypothesis beyond `infra_14_3_st_limit`'s own):
  * `infra_14_3_st_lim_union` (5274 "The component unions are strong submodels of the actual ambient vertices by the AEC common-upper-bound axiom"): union of increasing strong submodels over a nonempty linear order; generalizes `infra_14_2_su_union` (ℕ-indexed).
  * `infra_14_3_st_lim_support` (5274 "Every point in a union vertex occurs at some stage and has a finite support in that stage’s selected pieces"): a point in the image of a pointed subsystem has a finite support in its piece images.
  * `infra_14_3_st_lim_cube` (5272–5274 "take componentwise unions ... These are thus systems of the required shape"): the union cube, via `infra_14_2_su_system`.
  * `infra_14_3_st_lim_top` (5276 as corrected against source/eventual.pdf, "put f_i = ⋃_{j<i} f_j. The maps are coherent, so f_i is an onto isomorphism between these unions, with its required face restrictions"): the union of the stage top maps.
  * The `infra_14_3_st_limit` header now quotes the corrected text and no longer carries the INTERPRETATION.
* Bookkeeping for f30b47e7: removing the four garbled/stray lines from AEC/Section14/text.md shifted later lines by 4; the `- source: AEC/Section14/text.md:N` headers of the Section 14 nodes after line 88 were renumbered to match (92→90, 96→92, 102→98, 104→100, 107→103, 111→107).
* references.bib: added `OpenAI2026Eventual` for the source paper (OpenAI preprint, September 24, 2026; PDF and LaTeX source at openai/math commit 1581d4cb), the one sanctioned edit to references.bib (Lars, Dec 15); no other entry changed. The writeup's abstract intro (scripts/build_aec_tex.py, title page) now cites it. README's Source section gives the same links.

* `infra_14_3_st_lim_union` proved (aec.tex 5274 "The component unions are strong submodels of the actual ambient vertices by the AEC common-upper-bound axiom"): the factor embeddings between the stages form a directed system over the linear order; its limit is in K (`directLimit_in_class`, Lemma 2.1) and its universal property gives a strong map into the ambient model whose range is the union. No departure.

* `infra_14_3_st_lim_support` proved (aec.tex 5274 "Every point in a union vertex occurs at some stage and has a finite support in that stage’s selected pieces"): the arrow reflects the point predicate (indep_image, `pointIndep_singleton_iff`), so the preimage is a point of the pointed subsystem, hence in the closure of its pieces below t; the arrow carries that closure onto a closure of the piece images, which lie in the fixed partition. No departure.

* `infra_14_3_st_lim_cube` proved (aec.tex 5272–5274 "take componentwise unions ... The component unions are strong submodels of the actual ambient vertices ... Union pieces are still independent by finite character. Every point in a union vertex occurs at some stage and has a finite support in that stage’s selected pieces, so the union pieces span. These are thus systems of the required shape"): vertexwise unions by `infra_14_3_st_lim_union`, then `infra_14_2_su_system` (inclusions and copies from a stage, supports by `infra_14_3_st_lim_support`, the root bound from a stage's root piece of size ≥ γ ≥ the diagram bound); retention, faces and piece images from the stages, growing pieces of size ρ and vertices below κ from the size hypotheses. No departure.

* `infra_14_3_st_lim_top` proved (aec.tex 5276, corrected against source/eventual.pdf: "put f_i = ⋃_{j<i} f_j. The maps are coherent, so f_i is an onto isomorphism between these unions, with its required face restrictions"): the stage tops with their factor embeddings form a chain whose union is the cube's top (covering from the ranges); `chain_lift` (Lemma 2.1) gives the union map of the stage maps (coherent by the stage order), onto by covering on the other side; pointed and face-correct from any stage containing the point; it extends every stage. No departure. `infra_14_3_st_limit` has no sorry left.

* REPAIR OF STUB DECOMPOSITION: `infra_14_3_st_final` now takes, and `infra_14_3_st_chain` now concludes, that the stages cover every vertex of both systems, not only the tops. aec.tex 5284 "Finally take the unions over i < δ. The requested enumeration segments are cofinal, so these unions are the two original systems. The union of the f_i is an onto isomorphism of the tops with every prescribed restriction." Covering the tops alone does not give the proper-face restrictions (a point of a proper vertex X_s need not lie in a stage's vertex at s when X_s is growing). The `infra_14_3_step` assembly is unchanged. No paper hypothesis added; not a repair of the English proof.

* `infra_14_3_st_final` proved (aec.tex 5284 "Finally take the unions over i < δ. The requested enumeration segments are cofinal, so these unions are the two original systems. The union of the f_i is an onto isomorphism of the tops with every prescribed restriction"): the union map takes a top point, through any stage containing it, to the image of that stage's top map (well defined by directedness and the stage order); finitely many points lie in one stage, so it preserves functions and relations; it is injective, onto by covering on the other side, pointed from any stage, and has the prescribed face restrictions through a stage containing the face point. No departure.


### Split of infra_14_3_st_chain (REPAIR OF STUB DECOMPOSITION)

aec.tex 5256: "Let δ = cf(κ). Choose an increasing sequence (α_i: i < δ) of ordinals below κ, cofinal in κ, and fix enumerations of every growing vertex on each side by κ." 5262: "For the initial stage, choose χ < κ bounding γ, the retained pieces, and the sizes of the requested initial enumeration segments." 5264: "Choose a cardinal χ < κ which bounds γ, all retained piece sizes, all old vertex sizes, and the next requested enumeration segments." 5272–5282: limit stage. 5287: "The requested enumeration segments are cofinal, so these unions are the two original systems." (The stubs enumerate every vertex, not only the growing ones; nongrowing vertices are "retained in full" (5260) and have fewer than κ elements, so enumerating them too requests nothing new beyond what the paper's stages already contain.)

Split into: infra_14_3_st_ch_rec (recursion with history), _ch_cofinal (index order of type cf κ with cofinal α, no maximum, small initial segments), _ch_vert (enumerations of the vertices by κ), _ch_bound (common bound χ < κ), _ch_reqsize (request segments are small), _ch_init, _ch_succ, _ch_limit (one stage each, stated with LiftStage.ChainStep in AEC/Section14/LiftChain.lean), _ch_cover (directedness and covering from the successor requests). infra_14_3_st_chain is now the proved assembly over these stubs. INTERPRETATION: the paper requests "the first α_i elements" at every stage; here only initial and successor indices make requests and limit indices request nothing (aec.tex 5272 builds the limit stage as a union without new requests), which still covers everything because α is cofinal and every index has a successor. The ChainStep invariant also records the bound "κ_s < κ ⇒ κ_s ≤ ρ" required by infra_14_3_st_succ (see the st_succ note) and the uniform growth used by the limit size count (aec.tex 5276–5280). LiftChain.lean holds two proved helper facts (LiftStage.Le.refl, UniformOver.of_reindex) which are bookkeeping, not paper claims.

- infra_14_3_st_ch_cofinal proved (Dec 15): regular_cofinal_subchain on κ.ord.ToType, cof_toType, and noMaxOrder of κ.ord.ToType for infinite κ. No new labelled items.

- infra_14_3_st_ch_vert proved (Dec 15): vertices are nonempty (they contain the copy of M0, which has size λ0 ≥ LS(K) ≥ ℵ0) and have size ≤ κ (the basis-partition count of infra_14_2_su_small with χ = κ and κ_s ≤ κ), so an injection into κ inverts to a surjection. No new labelled items.

- infra_14_3_st_ch_rec proved (Dec 15): WellFounded.fix with a choice of a successor value, inhabitedness of the value type from the least index. No new labelled items.

- infra_14_3_st_ch_bound proved (Dec 15): χ = γ ⊔ the finite supremum. No new labelled items.

- infra_14_3_st_ch_reqsize proved (Dec 15): #(Iio a) < κ in κ.ord.ToType (mk_Iio_lt, type_toType) and su_card_sigma over the finitely many vertices. No new labelled items.

- infra_14_3_st_ch_init proved (Dec 15): χ from infra_14_3_st_ch_bound over γ, the request sizes and the small κ_s (aec.tex 5262 "choose χ < κ bounding γ, the retained pieces, and the sizes of the requested initial enumeration segments"), then infra_14_3_st_initial; uniform growth because every growing piece of the stage has size ρ. No new labelled items.

- infra_14_3_st_ch_succ proved (Dec 15): χ from infra_14_3_st_ch_bound over γ, request sizes, the small κ_s and the old vertex sizes (aec.tex 5264), then infra_14_3_st_succ over the last stage; the union of earlier piece images is the last stage's (piece images grow along Le, via pieceX), so the uniform growth is the χ-growth of st_succ. Added proved helpers LiftStage.Le.trans, Le.imgX_subset, Le.imgY_subset in LiftChain.lean (bookkeeping, not paper claims). No new labelled items.

- infra_14_3_st_ch_limit proved (Dec 15): ρ is the size of the union of the piece images at one growing label; all growing labels on both sides have the same union size by infra_14_3_st_card_incr from the uniform increments (aec.tex 5276–5280); ρ and the vertex unions are below κ by infra_14_3_st_card_cof (fewer than cf κ stages, each below κ); then infra_14_3_st_limit. The limit stage adds nothing new, so its own increments are empty. No new labelled items.

- infra_14_3_st_ch_cover proved (Dec 15): directedness by max in a linear order; every point is some eX t a, and a < α i for some i, whose immediate successor (least index above i) is a successor index with a < α of it, so its request contains the point (aec.tex 5287 "The requested enumeration segments are cofinal, so these unions are the two original systems"). No new labelled items.
