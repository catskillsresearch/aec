### Proposition 10.7 base (Dec 7)

`proposition_10_7` and the forward chain (`infra_10_7_remaining`, `to_product`, `free`,
`free_later`, `free_later_long`, `known_product`, `same_type`) take `B` as an object of the pointed
scheme of Proposition 10.6 (`PointedCopies.IsLargeObject C lam B`: an object at an eligible level
`μ ≥ lam`, with its copy from `C`), per aec.tex 4074 "Let B be a pointed model at a sufficiently
closed level much larger than λ₀". `W` and `C` come from `proposition_10_6` in
`infra_10_7_assemble` only. The converse nodes (`from_product`, `from_pos`, `from_long`) dropped
an unused `hfwd` hypothesis and stay general.

### Proposition 10.7 "sufficiently closed level" (Dec 8) — NOT a repair of the English proof

aec.tex 4074: "Let B be a pointed model at a sufficiently closed level much larger than λ₀."
aec.tex 4090 (end of the converse): "Bounded testing makes their full types equal."
Prop 6.15 (aec.tex 2761): levels "closed under the bounds below with that cardinal included in
their fixed input data".

Reading: "sufficiently closed" = 6.15's closure. The converse's bounded-testing step holds only
at levels closed under the testing bounds (`TestingBoundAt` in General615.lean), so B's level must
lie in an unbounded set `T ⊆ W.eligible` of levels above λ₀ closed under W's testing function — not
merely be any eligible level ≥ a threshold. This is reading the paper's own closure hypothesis,
**not** repairing a gap. The current Lean `PointedCopies.IsLargeObject lam B` (eligible level ≥ lam)
is still too strong and must become the closure-tail form below.

**Verified recipe for the T-class restatement (all cited lemmas exist and are sorry-free unless
noted):**
1. Prop 10.6 must also expose `∃ T5 : Set Cardinal, EligibleSubclass W.eligible T5` (its
   "sufficiently closed levels µ" form an eligible subclass; lands in the open `infra_10_6_scheme`,
   no regression). Thread it through `infra_10_6_remaining`, `infra_10_6_assemble`,
   `proposition_10_6`, and the `proposition_10_6` destructure in `infra_10_7_assemble`.
2. In `infra_10_7_assemble` build the closed tail T:
   - `general_levelClosure W hW T5 hT5 : Nonempty (General.LevelClosure W T5)` → `Cl`.
   - `General.general_presentationData_F W hW : ∃ fs, Nonempty (NaturalPresentation W fs IsPadded)`
     → `fs, N`.
   - `General.general_lemma_6_5_testing hW Cl fs N : ∃ g, ∀ hμ, TestingBoundAt W fs Cl g (N.atLevel hμ)`
     → testing function `g`.
   - `General.general_tail_closed_under hT5 Cl g : ∃ T, Tail W.eligible T ∧ T ⊆ Cl.tail ∧
     ∀ μ ∈ T, ℵ₀ < μ ∧ ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ` → the unbounded closed `T`, `g`.
   (Section 10 can import Section 7: Section 7 does not import Section 10/11.)
3. Redefine `PointedCopies.IsLargeObject` to take `(T : Set Cardinal)` and require
   `∃ μ hμ X, μ ∈ T ∧ C.toPointed X = B`; thread `T`, `g`, `hTsub : ∀ μ ∈ T, μ ∈ W.eligible`,
   `hTg : ∀ μ ∈ T, ℵ₀ < μ ∧ (closed under g)` through the forward chain (remaining, to_product,
   free, free_later, free_later_long, known_product, same_type). `D.lam0 ≤ Model.card B.M` comes
   from `hTsub` + 10.6's `hlev`. `known_product` ignores T/g.
4. `proposition_10_7` existentially provides `W, C, T, g` with these facts.
5. Then pre-decompose `same_type` along aec.tex 4080–4090 (copies chosen in B by saturation;
   Theorem 7.13 chain in a λ₀-section; local character + Prop 6.12 base change; the known product's
   joint diagram; bounded testing closes it), using the carried `g`-closure of T.

### Proposition 10.7 T-class restatement DONE (Dec 8) — NOT a repair of the English proof

Implemented the reading above (approved by Lars). Changes:
- `PointedCopies.IsLargeObject C T lam B` now requires B's level `μ ∈ T` as well as `lam ≤ μ`
  (new lemma `card_mem_T`).
- Prop 10.6 (`infra_10_6_scheme` → `infra_10_6_remaining` → `infra_10_6_assemble` →
  `proposition_10_6`) also exposes `∃ T5, EligibleSubclass W.eligible T5`: its "sufficiently
  closed levels µ" (aec.tex 4066) contain an eligible subclass in the sense of Convention 5.3
  (aec.tex 2130: "The input eligible class S must contain a fixed definable unbounded subclass T
  closed under suprema of strictly increasing countable sequences"). Lands in the open
  `infra_10_6_scheme`; no regression.
- The forward chain (`remaining`, `to_product`, `free`, `free_later`, `free_later_long`,
  `same_type`) takes `hT5` and concludes `∃ lam, D.lam0 < lam ∧ ∃ T, Tail W.eligible T ∧ ∀ B, ...
  C.IsLargeObject T lam B → ...`. The class `T` is chosen existentially at each node (exactly as
  `lam` already was), so `same_type` builds it as the closure tail of
  `general_tail_closed_under` from `general_levelClosure`, `general_presentationData_F` and
  `general_lemma_6_5_testing`; it is not threaded as a parameter. `known_product` takes any `T`
  (it ignores it). `proposition_10_7` provides `W, C, lam, T` with `Tail W.eligible T`.

### STOP (Dec 8): `infra_10_7_same_type` (and `infra_10_6_pB` uniqueness) need λ₀ closed — proposal pending Lars

Before pre-decomposing `same_type` along aec.tex 4080–4090: the converse needs λ₀ itself to be
closed under the comparison and local-character bounds, which the Lean `MinimalData` does not
record (only `hls0 : ls K ≤ D.lam0`; `proposition_10_2` gives only `aleph0 ≤ D.lam0`).
- aec.tex 4078: "Fix a parameter test Z ⊆ B large enough to be used in the uniform comparison of
  the type of x over B, but with |Z| < λ₀. Choose a regular infinite θ < λ₀ with |Z| < θ. We may
  and do choose λ₀ closed enough that the comparisons and local-character bounds used here fit
  below it."
- aec.tex 3990/3992 (Prop 10.2): "There is a sufficiently closed single-model level λ₀ ...
  We may require at the outset strict closure under all the fixed bounds used below for finite
  tuples and their bounded tests."
- aec.tex 4070 (Prop 10.6 uniqueness, i.e. `infra_10_6_pB`): "A distinguishing test for singleton
  types may be chosen with a fixed bound below λ₀."
For an arbitrary `D` with small `lam0` the test set Z cannot sit in a λ₀-section with M₀ and the
θ copies, so `same_type` as stated is stronger than the paper. Proposal (not done): Prop 10.2
exposes "λ₀ is a sufficiently closed single-model level" (e.g. `ClosedLevel K P.E P.D P.g D.lam0`
and `D.lam0 ∈ infra_73_tailSet P σ` for the relevant σ, P = `singleModelData_of_categorical K`),
and 10.6/10.7 take it alongside `hls0`. This reads the paper's own choice of λ₀; it is not a
repair of the English proof. `same_type` and `infra_11_10_zero` stay out of `todo/` until then.

### λ₀ sufficiently closed — DONE (Dec 8, approved by Lars) — interpretation, NOT a repair

`LamClosedLevel K lam0` (ResultsSupport): `ℵ₀ < lam0 ∧ lam0 ∈ General.closureTail
(singleModelData_of_categorical K) Set.univ` — closure point of the fixed single-model bounds
(stable diagram, placed testing bound: `LamClosedLevel.closedLevel`), closed under the profile
recursion at every smaller test size (`infra_73_tailSet`, used by local character), and a limit
of levels (so a regular θ with |Z| < θ < λ₀ exists). `MinimalData.LamClosed D := LamClosedLevel K
D.lam0`. Quotes: aec.tex 3990 "There is a sufficiently closed single-model level λ₀"; 3992 "We
may require at the outset strict closure under all the fixed bounds used below for finite tuples
and their bounded tests"; 4078 "We may and do choose λ₀ closed enough that the comparisons and
local-character bounds used here fit below it"; 4070 "A distinguishing test for singleton types
may be chosen with a fixed bound below λ₀."
- `infra_10_2_base` (still proved) picks such a λ₀ (`exists_lamClosedLevel`, from
  `general_closedTail_under`); `infra_10_2_type` takes it; `proposition_10_2` now gives
  `∃ D, aleph0 ≤ D.lam0 ∧ D.LamClosed`.
- `infra_10_6_pB`, the 10.6 chain and the whole 10.7 chain take `hD0 : D.LamClosed`.

### `infra_10_7_same_type` pre-decomposed along aec.tex 4078–4090 (Dec 8)

`same_type` is now assembled (no own sorry) from seven stubs, vocabulary in
`infra_10_7_st_defs.lean` (`JointAgree`: D^K(u,Z) = D^K(v,Z) at every test size ρ < μ;
`IsProductOverModel`: successive free realizations over a λ₀-model with λ₀-sized witnesses;
`HasProductWithOverM0`: "x has product with Z over M₀" = in a strong extension, x is such a
product over a λ₀-model containing M₀ and Z):
- `st_tail` (4074): T = closure tail of the single-model data inside 10.6's eligible subclass;
  each μ ∈ T a `ClosedLevel` above λ₀.
- `st_testing` (4090 "Bounded testing makes their full types equal"): tests of size g(ℵ₀)+LS(K).
  Caveat for whoever fills it: the extensions N, N₀ have arbitrary size, and the paper assumes
  no amalgamation beyond closed levels (aec.tex 457); the fill must go through Cor 6.7 /
  `infra_78_tuple_amalgam_large_categorical`-style arguments. If it turns out to need AP for
  large models, the statement (and `IsProductOverBase`) must be cut to level-μ hulls.
- `st_copies` (4080, saturation), `st_chain` (4082, Theorem 7.13 chain in a λ₀-section),
  `st_local` (4084, local character + Prop 6.12 base change), `st_known` (4088, the known
  product restricted to M₀ ∪ Z), `st_uniq` (4084 "D^K(x_j, Z) is determined by p₀ and tp(Z/M₀)").
- Glue: θ = (g(ℵ₀)+LS(K))⁺ is regular, > |Z|, and < λ₀ because λ₀ is a limit closure point
  (`MinimalData.LamClosed`; aec.tex 4078 "Choose a regular infinite θ < λ₀ with |Z| < θ").

### 10.7 converse: joint diagrams compared below λ₀; 10.2 types identified by strong amalgams (Dec 8) — interpretation, NOT a repair

1. **Comparison size.** `JointAgree` in the 10.7 converse chain (`st_copies`, `st_uniq`,
   `st_testing`, `same_type`) is now taken at every test size ρ < λ₀ instead of every ρ < μ.
   aec.tex 4078 "We may and do choose λ₀ closed enough that the comparisons and local-character
   bounds used here fit below it"; 4090 "the two candidate types over B agree on every test of the
   uniform comparison size"; the uniform comparison size g(ℵ₀)+LS(K) is < λ₀ (`hsz` in
   `same_type`). The ρ < μ form asked `st_uniq` for joint diagrams at sizes far above λ₀, where
   the paper's argument (types over M₀ computed in λ₀-sections, 4098 "Their finite sublists have
   product type over M₀") gives nothing, and it made `st_testing`'s hypothesis stronger than the
   paper's. With ρ < λ₀, t(ρ) < λ₀ (λ₀ is a closed level), so all comparisons go through
   λ₀-sections.
2. **`MinimalData.unique_ext` maps are strong.** aec.tex 2655 (Galois type, from Thm 6.6):
   "tp(v/A; B), defined by identification in an amalgam over A"; amalgams in an AEC are strong
   embeddings. The field (and `infra_10_2_type`, open) only gave plain embeddings, which say
   nothing about diagrams. The audit witnesses have `Strong := True`.

### `infra_10_7_st_uniq` DONE; `infra_10_6_pB` pre-decomposed (Dec 8)

- `st_uniq` (aec.tex 4084) is proved from `st_uniq_section` (4054 sections), amalgamation over a
  λ₀-section `C ⊆ B` at the closed level λ₀ (Thm 4.11(1)), `st_uniq_fresh` (4076) and
  `st_uniq_amalg` (Prop 10.2 uniqueness by induction along the list). All four sorry-free.
- `infra_10_6_pB` (aec.tex 4066–4070) is now assembled from `pB_exist` (open: "Existence of p^B is
  mixed free extension of p₀, and Lemma 10.1 gives nonalgebraicity"), `pB_lift` (open: "Uniqueness
  and transitivity of free extension prove the assertion for pointed arrows"), `pB_restrict`
  (proved: restriction to a λ₀-section A ⊆ B containing M₀ and Z, Prop 10.2 identifies the two
  singletons, so their diagrams on Z agree) and `pB_testing` (open: "The bounded testing theorem
  gives equality over B", tests of size g(ℵ₀)+LS(K) < λ₀). `pB_testing` and
  `infra_10_7_st_testing` are the same core (bounded testing over a pointed base); fill them
  together. `hls0` for `pB_restrict` comes from λ₀ being a closed level (`ls_lt`), so
  `infra_10_6_pB`'s statement is unchanged.

### `infra_10_7_st_testing`: level-µ case proved; what remains (Dec 8)

- `infra_10_7_st_testing_level` (proved): if both hosts have the base's size µ, agreement of the
  joint diagrams below λ₀ with every test of size g(ℵ₀)+LS(K) gives an amalgam over B identifying
  the lists. Diagram equality is lifted to every test size below µ by `StableDiagram.same_relevel`
  (Prop 4.2), then Theorem 4.11(2) `ClosedLevel.exists_tuple_amalgam`. So the "below λ₀" reading
  of the comparisons loses nothing.
- Remaining gap in `st_testing` (and `pB_testing`): the hosts `N`, `N₀` have arbitrary size and the
  conclusion asks for strong maps of the whole hosts into one model. The paper has no amalgamation
  above closed levels (aec.tex 457). Cutting to µ-sections gives an amalgam of the sections only.
  The consumer `infra_10_7_free_later_long` needs a strong extension of the given host `N`
  (witness model for `xs_i` over `B ∪ xs_{<i}`). Next step: either restate `same_type`/`st_testing`
  for µ-sized hosts and re-derive `free_later_long` from a µ-section of `N` (the witness model is
  then strong in an extension of the section; check whether `free_later`/`from_long` only need the
  witness inside an extension of some strong submodel of `N` containing `B` and `xs`), or find the
  paper's route (Cor 6.7 "Types of tuples ... obtained in a larger object are actual ν-types").

### Large hosts resolved: types over B at B's level; 10.6's scheme characterized (Dec 8) — interpretation, NOT a repair

Paper: Section 10 opens "Throughout this Section, a level is eligible for the single-model working
scheme" (aec.tex 3984); Prop 10.6 (4066) "models with a distinguished strong copy of M₀ ... form a
categorical working scheme. Arrows preserve the indicated copy pointwise. For a pointed model B at
such a level, p₀ has a unique nonalgebraic extension p^B over B"; the scheme calculus convention
(aec.tex 2802) "All objects and extensions in a displayed type are at one eligible level, unless a
change of level is stated ... A type over an object at a smaller eligible level is computed in a
section of that level"; Theorem 6.6 (2643) "At sufficiently closed levels, C has amalgamation";
aec.tex 457 "No amalgamation ... hypothesis is assumed". Neither 4070 ("The bounded testing
theorem gives equality over B") nor 4090 ("Bounded testing makes their full types equal") changes
level, so the two compared types over B live in extensions at B's level, where Theorem 4.11(2) /
6.6 apply. The Lean asked for strong maps of hosts of any size into one model — amalgamation above
closed levels, which the paper never has. Changes:
1. `PointedCopies.IsPointedScheme` (ResultsSupport): W's levels are Theorem 4.11 closed levels; at
   one level the permitted arrows are exactly the strong maps preserving the indicated copy; every
   pointed model of size µ is copy-isomorphic to an object at µ. `infra_10_6_scheme` (open) now
   gives `∃ C, C.IsPointedScheme` (was `Nonempty (PointedCopies D W)`), and the pB family takes it:
   pB's claims are about the 10.6 scheme, not an arbitrary working scheme with copies (for an
   arbitrary W, K-diagram agreement says nothing about W's permitted arrows, so `pB_testing` was
   unprovable).
2. 10.6 existence of p^B is realized at B's level (`q.ν = μ`), uniqueness compares realizations at
   B's level (`q₁.ν = μ → q₂.ν = μ`). Lifting along (mixed) arrows is unchanged — there the paper
   states the change of level ("including the permitted mixed arrows").
3. `infra_10_7_known_product` gives `Model.card N₀ = Model.card B.M`.
4. (next commit) the 10.7 forward chain takes the extension N at B's level.
4. DONE: the 10.7 forward chain (`same_type`, `free_later_long`, `free_later`, `free`, `to_product`,
   `remaining`, `infra_10_7_assemble`, `proposition_10_7`) takes `Model.card N = Model.card B.M`
   (the extension is at B's level, per 2802 above); `same_type` takes the known product's host at
   B's level (`known_product` provides it). `same_type` now calls `infra_10_7_st_testing_level`
   directly, and the large-host stub `infra_10_7_st_testing` is deleted (obsolete). The converse
   nodes (`from_*`) stay for extensions of any size.

### `infra_10_6_pB_testing` DONE (Dec 8)

aec.tex 4070 "The bounded testing theorem gives equality over B": with both realizations at B's
level, `infra_10_7_st_testing_level` (Theorem 4.11(2)) amalgamates the host vertices over B in a
model N' of size µ identifying the two points. N' with the copy carried through is a pointed model
(Δ kept by `Delta_strong`), so by `IsPointedScheme` it is copy-isomorphic to an object X at µ; the
two maps into X preserve the indicated copy, hence are arrows of the pointed scheme ("Arrows
preserve the indicated copy pointwise", 4066). That is `SameGaloisType`.

### Corollary 10.10 without the extra `DiagramRestricts` hypothesis (Dec 8) — fidelity fix, NOT a repair

`corollary_10_10` carried `hΔ : DiagramRestricts D`, a hypothesis the paper does not state. Its
proof uses it at aec.tex 4157 "The point diagram restricts correctly to them": Δ is "the stabilized
diagram of this entire enumeration" (4064), and stabilized diagrams have "restriction
compatibility, and preservation under strong maps" (2190, Prop 4.2). So it is a property of the
fixed Δ, like `Delta_strong`: new `MinimalData.Delta_reflect` (Δ reflects along strong maps),
supplied by `infra_10_2_delta` (still proved) and the audit witnesses (Δ = True);
`MinimalData.diagramRestricts` derives `DiagramRestricts D`. `corollary_10_10` and
`infra_10_10_assemble` drop `hΔ`. This unblocks the uses of Cor 10.10 in Sections 11 and 14
(`infra_11_10_zero_ktype`, `infra_14_4_zero`), whose statements have no such hypothesis.

### Corollary 10.10 rank clause added (Dec 8) — statement now matches the paper

aec.tex 4146: "Moreover, for every pointed model M with ‖M‖ > λ, |P (M)| = rk(P (M)) = ‖M‖." The
Lean had only |P(M)| = ‖M‖. New stub `infra_10_10_rank` (4164–4168 "If H is a basis of P (M), the
closure bound gives κ = |P (M)| = |cl_M(H)| ≤ |H| + λ₀. Since κ > λ ≥ λ₀, it follows that |H| = κ"):
every basis (finitely independent `Q` with `P(M) = PointClosureOf (pointIndep) Q`) has size ‖M‖.
`corollary_10_10` / `infra_10_10_assemble` gain the clause (no users outside Section 10 yet; it is
what `infra_11_10_zero_ktype` step 1 and `infra_14_4_zero` need).

### Lemma 10.4 converse / `infra_10_5_omit_union`: `ProductAxioms.tower` and `LS(K) ≤ λ₀` (Dec 8) — interpretation (definition fix), NOT a repair

- **Under-strong definition found.** `MinimalData.ProductAxioms` only constrained products from
  one side (`step`: a point outside a model is free over it). "Duplicate-free lists of
  realizations of `p₀`" satisfies every clause (nodup, perm, sublist, map_strong, step) in any
  AEC. In ℚ-vector spaces (generic type over `M₀`) that makes `[a, b]` independent although
  `{a, b}` forces `a + b`, so `infra_10_5_omit_union` and Lemma 10.4's converse were unprovable.
- **Fix: new clause `ProductAxioms.tower`** is the defining construction of a product, Proposition
  6.12 (aec.tex 2733): "For bounded types p(x), q(y) over A, realize p in an extension B ≥ A and
  then realize q^B in a further extension. The joint type of (x, y) over A, denoted p ⊗ q, is
  independent of all choices". With `q = p₀`, `q^B` is the unique nonalgebraic extension (Prop.
  10.2, "This extension is its free lift"). Copies of one type are identified in an amalgam
  (Definition 10.3, 4014: "an identification of two copies of that type is witnessed in an
  amalgam"). So a product `xs ++ [x]` in a size-`λ₀` section `N` has a strong extension `W` of
  `N` (size `λ₀`) with a model `M₀ ≤_K B ≤_K W` of size `λ₀` holding `xs` but not `x`. The
  audit witness `setsProduct` satisfies it (`AEC/Audit/ProductAxiomsAudit.lean`).
- **`LS(K) ≤ λ₀` (`hls0`) added** to `infra_10_5_omit_union`, `infra_10_4_indep_to_omit`,
  `infra_10_4_remaining`, `infra_10_4_assemble`, `lemma_10_4`, `infra_10_5_forced_retained`,
  `infra_10_5_maximal_extend`, `infra_10_5_pregeom_idem`, `infra_10_5_forces` (Theorem 10.5
  and the matroid layer already carry it). Prop. 10.2: "a sufficiently closed single-model level
  λ₀"; Def. 10.3 (4012): "Two sections lie in a third section of size λ₀, by the
  Löwenheim–Skolem axiom and coherence". Refuting `Forces` needs one section holding `S`, `G`
  and `x` together.
- **Route (paper's, 4022–4024 and 4040).** `infra_10_4_section` puts `S ∪ G ∪ {x}` and `M₀` in one
  section `N`. `infra_10_4_pair_product`: there `S, x` is a product (Def 10.3: "Products are
  permutation invariant, so independence is a property of the underlying finite set").
  `tower` then gives "a coupling witnessing that S does not force x" (4024). Its model contains
  `G` because `S` forces `G` ("It contains F by the preceding observation and omits x", 4040).
  The paper reaches the avoiding model through Theorem 7.9 and Proposition 7.5. Here it is the
  construction of `tp(S/M₀) ⊗ p₀` itself, and 7.9 is used only to make it all-dominated, which
  the proof doesn't need.

### `infra_10_6_pB_exist` pre-decomposed; 10.6's levels are sufficiently closed (Dec 8) — interpretation, NOT a repair

- Paper: aec.tex 4070 "Existence of p^B is mixed free extension of p₀, and Lemma 10.1 gives
  nonalgebraicity"; 4066 "At all sufficiently closed levels µ above the bounds for |m̄₀| = λ₀";
  Section 10 preamble (3984) "a level is eligible for the single-model working scheme and for the
  refinements of the calculus that are explicitly invoked".
- `PointedCopies.IsPointedScheme` clause 1 was `ClosedLevel` (Theorem 4.11 levels). Theorem 6.10's
  mixed free extension (`infra_78_tied_free_lift_mixed`) needs recursion-closed levels, which a closure
  point of {t, g} need not be. Clause 1 is now `LamClosedLevel K μ` — the same "sufficiently closed
  single-model level" (closure tail of the single-model data) used for λ₀. `ClosedLevel` follows
  (`LamClosedLevel.closedLevel`); `infra_10_6_pB_testing` adapted, `infra_10_6_scheme` (open) must now
  supply it. Interpretation of "sufficiently closed", not a repair.
- `infra_10_6_pB_exist` is proved (assembly) from the new stub `infra_10_6_pB_seed`: over a model at a
  sufficiently closed level µ > λ₀ with a strong copy of M₀, a realization of p₀ outside it in an
  extension at level µ. The extension with the carried copy is a pointed model (Δ by `Delta_strong`),
  hence copy-isomorphic to an object (clause 3); the map preserves the copy, hence is a scheme arrow
  (clause 2: "Arrows preserve the indicated copy pointwise").
- `infra_10_6_pB_seed` (stub) is to be proved from `infra_10_6_pB_seed_lift` (stub: the mixed free
  extension of tp(a/A) from a λ₀-section A to the base, realized outside the base — Lemma 10.1, mixed
  case — with the same joint diagrams below λ₀ over A), Proposition 10.2 existence over A, and bounded
  testing at the closed level λ₀ (Theorem 4.11(2)) to identify the lift's restriction to A with tp(a/A),
  so the lift realizes p₀ (Definition 10.3).

### infra_10_7_st_copies (Prop 10.7 converse, aec.tex 4080) — decomposition

Quote: "To make the successor choice, include in the bounded match the entire enumeration of M₀, Z, and all earlier copies. The original x, being independent over P (B), is independent from those earlier copies. Saturation realizes its joint diagram inside B. Diagram equality is witnessed by an isomorphism, so it preserves every finite independence comparison over M₀. The total parameters at every choice are bounded at the level of B."

- New stub `infra_10_7_st_copies_step`: one successor choice. For a parameter set Par ⊆ B of size < µ = |B| (a single-model level), a list y in B and a strong k : B → N with k = g on Par and k[y] = xs. Proof plan: a strong hull N' ⊆ N of size µ through g[B] ∪ xs; Prop 4.3 (`sameD_of_strong`, `sameD_equiv`) gives an isomorphism B ≅ N' over Par; pull xs back. The isomorphism is recorded as the map k, which is how "it preserves every finite independence comparison over M₀" is used (strong maps over M₀ reflect finite independence of points).
- `infra_10_7_st_copies` then by well-founded recursion on θ.ord.ToType, parameters M₀ ∪ Z ∪ earlier copies (size ≤ λ₀ < µ), independence of a finite family by induction on its largest index (hypothesis "x independent over P(B)" applied to the earlier copies, reflected along k), and permutation invariance of products.
- `infra_79s_transport` (aec.tex 3010) pre-decomposed: `infra_79s_restrict_type` (restriction of a
  type identification over B), `infra_79s_galois_trans` (transitivity over X through level-λ
  hosts), `infra_79s_tied_type` (tied freeness over X is a property of the type over B).

### Prop 10.6 lifting clause restated; pointed scheme diagrams tied (Dec 8) — interpretation, NOT a repair

Paper: aec.tex 4066 "This family lifts freely along pointed arrows, including the permitted mixed
arrows"; 4068 "The pointed version of the working package follows by reserving its supporting
positions and including the enumeration in every relevant diagram, as in Proposition 5.7"; 4070
"Uniqueness and transitivity of free extension prove the assertion for pointed arrows"; 2802 "A type
over an object at a smaller eligible level is computed in a section of that level".
1. `IsPointedScheme` clause 2 (arrows are exactly the copy-preserving strong maps) now covers mixed
   arrows too ("Arrows preserve the indicated copy pointwise"; single-model arrows are all strong
   maps, Prop 5.6). New clause 4: for lists bounded at both levels, `W.DiagramEq xs ys` iff
   `D.SameD (m̄₀ ⊕ xs) (m̄₀ ⊕ ys)` (`PointedCopies.pointedList`). Before, W's `DiagramEq` was
   unconstrained, so tied freeness of p^B (stated in `W.DiagramEq`) carried no information.
2. `infra_10_6_pB_lift` (and the lifting clause of `infra_10_6_pB`, `infra_10_6_remaining`,
   `infra_10_6_assemble`, `proposition_10_6`): the lift is `General.IsTiedFreeMixed` (it was the untied
   `IsFreeLift`, whose majority clause is vacuous, `AEC/Audit/FreeFromVacuous.lean`), and "it is its
   free lift" is kept as: the restriction to B, computed in a section at B's level
   (`TupleOver.SectionRestrictOf`), has the Galois type of p^B. Hosts of p^B, p^{B'} are at their
   bases' levels, as in the uniqueness clause. A direct `SameGaloisType q (q'.restrict f)` across
   levels would need amalgamation of a level-µ and a level-ν model over B, which the paper never has
   (aec.tex 457).
3. Proof plan (paper's: uniqueness, not a separate Thm 6.10 construction): the lift is p^{B'} itself
   (`pB_exist`). `infra_10_6_pB_lift_section`: a level-µ section of p^{B'}'s host through f[B] and the
   point is a nonalgebraic extension of p₀ over B, so it is p^B (`pB_testing`).
   `infra_10_6_pB_lift_tied`: a moved query Z ⊆ B', Z₀ ⊆ B has SameD(m̄₀ Z₀) = SameD(m̄₀ Z) (clause 4);
   a level-µ section B'' ⊆ B' through m̄₀, Z is carried onto B by Prop 4.3 homogeneity
   (`sameD_equiv`), p^{B'} restricted there becomes a nonalgebraic extension over B, hence p^B, so
   (point, Z₀) and (point', Z) have the same diagram. The general Thm 6.10 (`infra_79s_lift_free`) is
   not used.
- `infra_79s_retraction_pair` (aec.tex 3013-3020) pre-decomposed: `infra_79s_rp_family` (ν of the
  Cor 6.16 retractions, on an eligible subclass) and `infra_79s_rp_closure` (the closure
  construction of (6)).
- `infra_713s_unique` (aec.tex 3075) pre-decomposed: `infra_713s_witness` and
  `infra_713s_witness_unique` (Lemma 7.12 for any scheme). The second list is ordered along the
  given bijection, as in "any actual list with the specified finite products".
- `infra_713s_lift` (aec.tex 3075) pre-decomposed: `infra_713s_lift_proj` (Prop 6.12 finite
  projections) and `infra_713s_lift_det` (witnessed uniqueness at the receiving base).

### Prop 10.6 uniqueness amalgam: extensions at B's level; split out of `infra_10_6_scheme` (Dec 8) — interpretation, NOT a repair

Paper: aec.tex 4066 "For a pointed model B at such a level, p₀ has a unique nonalgebraic extension
p^B over B"; 4070 "The bounded testing theorem gives equality over B"; 2802 "All objects and
extensions in a displayed type are at one eligible level, unless a change of level is stated";
457 "No amalgamation ... hypothesis is assumed". The last clause of `infra_10_6_scheme` asked for a
strong amalgam over B of two realizations in extensions N1, N2 of *any* size — amalgamation above
closed levels, which the paper never has (the repo has only `ClosedLevel.amalgamation` at one level).
Now N1, N2 have B's size (`Model.card N1 = Model.card B.M`, same for N2) in `infra_10_6_remaining`,
`infra_10_6_assemble`, `proposition_10_6`, and the clause is a separate node
`infra_10_6_unique_amalg` (from `IsPointedScheme` + `infra_10_6_pB_testing`), removed from the
open construction stub `infra_10_6_scheme`. No consumer used the unbounded form. (Lemma 10.8's
statement had a similar unbounded amalgam clause; fixed Dec 8, see "Lemma 10.8 at the paper's levels".)

## infra_10_2_type — decomposition (Prop 10.2, aec.tex 3990–4004) — proof route, NOT a repair

Statement unchanged. Paper: 3996 "Suppose that no nonalgebraic singleton type at this level is minimal in the stated sense. A nonalgebraic type always has a nonalgebraic free extension by Lemma 10.1. Consequently every such type has two distinct nonalgebraic extensions over some model of size λ₀ extending its base."; 4002 "At a successor step, split every current p_η over a model extending A_i. There are at most λ₀ such models. Successive amalgamation over A_i, followed by unions, puts all of them into one next base A_{i+1} of size λ₀."; 4004 "This gives more than λ₀ singleton types over A_ϵ, contrary to the type bound. A minimal p₀ therefore exists. Its unique nonalgebraic extensions are free by existence of free lifts."

Lean route: λ₀ is a closure point, hence a strong limit of countable cofinality, so λ₀^ℵ₀ > λ₀ (the same count as 2^ϵ > λ₀). The binary tree of height ϵ is reorganized as a tree of height ω with λ₀-fold branching: each level (`infra_10_2_level`) splits each node λ₀ times along one continuous chain of length λ₀ (`infra_10_2_chain`, successive amalgamation and unions at limits as in 4002–4004); branches are joined by `infra_10_2_union`; distinct branches stay different (first splitting stage), contradicting the type bound (`infra_10_2_count`, Theorem 4.11(3)). Free extension (`infra_10_2_free_ext`) uses the mixed free extension at a larger closed level (`infra_10_2_seed_at`, = `infra_10_6_pB_seed_lift` for any closed λ₀) and bounded testing (`infra_10_2_testing_at`, = `infra_10_7_st_testing_level` for any closed λ₀); it does not use the Lean `lemma_10_1` (whose `IsFreeLift` is untied). Types over λ₀-models are realized in λ₀-models (`LamType`, `AEC/Section10/MinimalTypeDefs.lean`) as in 2802 "A type over an object at a smaller eligible level is computed in a section of that level". `infra_10_2_transport` carries the minimal type to the given M₀ by categoricity in λ₀ and reads "realizes p₀" as in Definition 10.3 (4010).

### Lemma 10.8 at the paper's levels (Dec 8) — interpretation, NOT a repair of the English proof
- Paper: aec.tex 4094 "If A is a sufficiently closed pointed model and r is a nonalgebraic singleton type
  over A ... (1) ... defines a unique nonalgebraic singleton type r^B over every sufficiently closed model B
  having that named diagram; (2) ... lifts freely along arrows preserving the names, including across
  eligible levels; (3) the prescription occurs at arbitrarily large eligible single-model levels"; 2802 "All
  objects and extensions in a displayed type are at one eligible level, unless a change of level is
  stated"; 457 "No amalgamation ... hypothesis is assumed".
- Refinement needed: clause (1)'s uniqueness amalgamated two realizations over `B` in hosts `N1`, `N2` of *any* size
  (the same refinement as the old Prop 10.6 clause required). The paper amalgamates only at closed levels; over a model
  that is merely large (`lam ≤ ‖B‖`) even same-size amalgamation is not available.
- Fix (`lemma_10_8`, `infra_10_8_assemble`, `infra_10_8_remaining`, `infra_10_8_prescription`):
  "sufficiently closed" is an existential class `T` of levels, unbounded, countably sup-closed (the shape of
  Convention 5.3's eligible subclasses) and above `lam`; `A`, `B`, `B'` have sizes in `T`; clause (1)'s
  existence host and both uniqueness hosts have `B`'s size; clause (3)'s recurring models have sizes in `T`.
  No consumer used the old form (`infra_10_9_assemble` cites `lemma_10_8` only as a board edge).
  `infra_10_8_prescription` stays open: it is the approximation-list construction of 4104–4116 (Thm 6.10's
  majority approximations, query matching, Prop 5.7), not reachable from the present infra.
  `todo/infra_10_8_prescription.lean` is now stale (regenerate with todo-gen).

### Prop 10.7's level class is countably sup-closed (Dec 8) — interpretation, NOT a repair
- Paper: aec.tex 4074 "Let B be a pointed model at a sufficiently closed level much larger than λ₀";
  2130 (Convention 5.3) the eligible subclass is "closed under suprema of strictly increasing countable
  sequences", and its threshold/closure refinements stay so.
- `infra_10_7_st_tail` and `infra_10_7_same_type` now also export `CountablySupClosed T`. Proof: new lemma
  `infra_10_7_closureTail_sup` (same file): every condition of `General.closureTail` (membership in the
  countably sup-closed `T5`, strict closure under `D.t`, `g`, `2^·` and the padded recursion below the
  level, the limit-point condition, lower bounds) passes to the supremum; the supremum of an ω-sequence
  has countable cofinality (`cof_iSup_nat_of_strictMono`). Needed so that Claim 11.10's level class is an
  eligible subclass (4466 "at all sufficiently closed uniform levels µ").

### Lemma 10.1 restated with the tied free lift; pre-decomposed (Dec 8) — interpretation, NOT a repair of the English proof
- Paper: aec.tex 3986 "Let p be a nonalgebraic singleton type over an object A of a working scheme. Its free lift over
  an extension B is nonalgebraic. The same assertion holds for a mixed arrow whenever the input arity and the testing
  bounds lie below the smaller level"; proof 3988 "Suppose that the free lift were realized by c ∈ B. Include equality
  with c among its tests. To evaluate that test, the free-extension construction moves c into A, over enough of the
  chosen approximations for p. Its value is then the value of equality with an element of A. Every such equality has
  value false for p, whereas equality with its alleged realization c has value true. This contradicts the evaluation
  rule in Theorem 6.10"; Theorem 6.10 (2710) "it is computed by transporting sufficiently long approximations in A ...
  in a mixed-level use the costs must remain below the level of A".
- Old: hypothesis `IsFreeLift p q f hf e`, the untied notion, vacuous (`AEC/Audit/FreeFromVacuous.lean`): any `q` with
  the right restriction type passes, including a realized one, so the old statement was false.
- New (`lemma_10_1`, `infra_10_1_assemble`, `_remaining`, `_moved_realization`): `A` at level `ν`, `B` at `μ ≥ ν`
  (`ν = μ` is the one-level case), the free lift is `General.IsTiedFreeMixed f p qB e` (queries below `ν`, the
  "testing bounds below the smaller level") with a sufficiently long approximation sequence `seq` for `p`
  (`seq.τ + ℵ₀ < #seq.κIndex`) of query size `≥ 1` (the one test "equality with c").
- Board: the paper's proof cites only Theorem 6.10. Edges `theorem_9_8 → infra_10_1_assemble` and
  `infra_10_product_axioms → infra_10_1_assemble` dropped (neither is cited at 3988; products are Section 10.4 onward);
  `theorem_6_10 → infra_10_1_moved_realization` added.
- Stubs: `infra_10_1_diag_eq_transfer` (equal diagrams of bounded lists agree on equalities of entries),
  `infra_10_1_move` (general-scheme move of a bounded query from `B` into `A`: saturation then homogeneity),
  `infra_10_1_move_query` (one move over the concatenated sequence is a sequence-move); `_moved_realization` is the
  evaluation of the tied lift on the one-point query `c`.

### Section 10: `infra_713_prime_hull` and `general_theorem_7_13_prime_avoid` renamed and moved to Section 10 (Dec 8, Lars: "You rename infra 713 prime hull to a section 10 number maybe?")

- `infra_713_prime_hull` → **`infra_10_7_prime_hull`**, now `AEC/Section10/infra_10_7_prime_hull.lean`
  (todo/ `infra_10_7_prime_hull.lean`).
- `general_theorem_7_13_prime_avoid` → **`infra_10_7_prime_avoid`**, now `AEC/Section10/infra_10_7_prime_avoid.lean`.
  It is stated over Section 10's `MinimalData` (λ₀-models, `InPointSet`, `pointIndep`) and only serves the
  Prop 10.7 chain (`IsProductOverModel` clause of `infra_10_7_st_chain`); it has no Section 7 dependents.
- Sources: aec.tex 3071 (Theorem 7.13(3)) "There is an all-dominated object over X + b, and it embeds
  over these data into an actual ambient containing the given list." and 4082 (Prop 10.7) "One may keep
  the chain inside N: at each step primeness embeds the required all-dominated increment into N over its
  already placed base and the specified next list."
- Rename only: statements and proofs unchanged. Board nodes keep their status (hull open, avoid blocked on
  hull) and the edge hull --> avoid; both nodes' `section` is now 10. Root imports in `AEC.lean` updated.

#### Planned REPAIR OF STUB DECOMPOSITION for `infra_10_7_prime_hull` / `infra_10_7_prime_avoid` (deferred until Section 10 starts)

- The closure clause of `infra_10_7_prime_hull` ("every point of its image lies in the closure of P(A) and
  ys") is not in aec.tex or eventual.pdf; it was introduced by the stub commit 8579763b.
- Planned restatement, following 4082 (the copies "x_i is free over A_i from M_0") and Lemma 7.11 (3040:
  "Proposition 7.5, applied to the all-dominated increment M_{i+1}, makes x/M_{i+1} free from M_i"):
  assume that ys ++ [y] has the Galois product type over A (y free over A from M_0 after ys), and conclude
  that y is outside the image of the embedded all-dominated hull (primeness embeds the hull into N over
  A + ys by Prop 7.5(1); Prop 7.5(3) makes y free over the image; Lemma 10.1 puts it outside), instead of
  the unsourced closure clause.
- Blockers for that proof: a bridge from the abstract `MinimalData` predicates (`realizes`,
  `productCopies`) to the Galois types of the single-model data at λ₀, and placing λ₀ in the tail of
  `theorem_7_9` / `proposition_7_5`. Both are Section 10 work.
- `infra_78s_sb_union` proved (Dec 8): aec.tex 2991-2993 "At proper limits take unions; the upper bound clause into X_i, Y_i keeps them strong there ... Both unions are level-λ objects, and the common upper bound clause gives A ≤ U". The chain arrows are the factorizations through the increasing images (coherence, `infra_79s_factorImage`); Definition 5.2(1) (aec.tex 2383) gives the unions of the A_α and of the U_α with arrows into X_i, Y_i, and A ≤ U is the union arrow of A into U for the cocone A_α ≤ U_α → U. Not a repair.
- `infra_78s_sb_chain` pre-decomposed and assembled (Dec 8), sorry-free, by well-founded recursion on θ⁺: at
  every stage α one step `infra_78s_sb_step` (aec.tex 2988-2990 "take a tuple enumerating U_α. By the second
  closure requirement it has λ approximation copies in R_i. Include every coordinate of these copies in
  A_{α+1}, and include A_α, U_α in the next pair, using the first closure requirement") is applied to
  I_p ∪ (the earlier base images) and b ∪ (the earlier top images); bounded lists are placed by
  `infra_78s_sb_regular` (2994 "Regularity of θ^+ puts (b, c) inside some U_α"). Interpretation (not a
  repair): the chain records increasing images instead of taking scheme unions at limits; the unions are taken
  once, in `infra_78s_sb_union` ("At proper limits take unions" is used only for the final union, which is
  all that the copies clause needs).
- `infra_78s_sb_regular` proved (Dec 8): aec.tex 2996 "Let c have length at most θ in U. Regularity of \(θ^{+}\) puts (b, c) inside some $ U_{α}.$" θ⁺ is regular (`Cardinal.isRegular_succ`), so the supremum plus one of at most θ stages below θ⁺ is a stage below θ⁺ (`Ordinal.iSup_add_one_lt_of_lt_cof`). Not a repair.
- `infra_78s_sb_step` proved (Dec 8): aec.tex 2988-2990 "At successor stage α + 1, take a tuple enumerating U_α. By the second closure requirement it has λ approximation copies in R_i. Include every coordinate of these copies in A_{α+1}, and include A_α, U_α in the next pair, using the first closure requirement. The requests have cardinality λ." Closure requirement 2 on the enumeration of `B0 × Θ` (`Θ = μ.out`, so `|B0 × Θ| ≤ λ`), cut to λ copies; closure requirement 1 on `A0 ∪` (their coordinates, `≤ λ·λ = λ` of them) and `B0`. A bounded list `d` from `B0` is the reindexing along the injection `a ↦ (d a, g a)`; its copies are the restricted copies and every bad index for them is bad for the full list (`WorkingScheme.diagramEq_precomp`, as in `ApproximationSequence.subtuple_uniform`). Interpretation recorded at the stub; not a repair.
- `infra_78s_en_build` pre-decomposed and assembled (Dec 8), sorry-free: `infra_78s_eb_matrix` (the ρ⁺
  recursion, aec.tex 2948-2975) produces the matrix with the successor bookkeeping clauses `BkSucc1`
  (2969 "Mixed Löwenheim--Skolem supplies the requested level-λ pairs") and `BkSucc2` (2969 "Lemma 6.9
  supplies copies of each top list in the current base, at the test sizes below λ and with the displayed
  exception estimate") and the successor dichotomy; `infra_78s_eb_req1` and `infra_78s_eb_req2` derive the
  two closure requirements at stages of cofinality > λ (2969 "At a limit i of cofinality greater than λ,
  every requested list was contained at an earlier stage. Local character ... This proves both requirements
  at the indicated limits"). Interpretation (not a repair): "process all at-most-λ lists in the current
  parameter sets" is recorded as the requests from R_i, S_i being served in R_{i+1}, S_{i+1}; the closure
  "for λ^+ steps" inside a successor is not needed by the cofinality argument, so it is not demanded.
- `infra_78s_eb_req1` proved (Dec 8): aec.tex 2969 "At a limit i of cofinality greater than λ, every requested list was contained at an earlier stage. ... The same cofinality argument places every small-hull request in an earlier closure." By continuity of R_i, S_i the at-most-λ requested sets come from R_{j}, S_{j}; fewer than cf(i) stages are bounded below i (`infra_78s_eb_req1_bound`, `Ordinal.iSup_lt_of_lt_cof`); the successor pair (`BkSucc1`) at the cover of j is moved along the chain to i. A stage of cofinality > λ is a limit (cf 0 = 0, cf of a successor = 1; for λ = 0 the requested sets are empty). Not a repair.
- Board (Dec 8): removed edges `infra_78s_eb_matrix → infra_78s_eb_req1/eb_req2`; those proofs use only the `BkSucc1`/`BkSucc2` definitions, not the `eb_matrix` theorem (edges follow citations).
- `infra_78s_eb_req2` pre-decomposed and assembled (Dec 8), sorry-free: aec.tex 2969 "At a limit i of cofinality
  greater than λ, every requested list was contained at an earlier stage. Local character applied to that list
  ... says that its actual type over X_i is free from some earlier stage. Approximations placed in a later
  intervening successor base still compute it over X_i by the free-extension theorem. Their copies lie in R_i."
  Stubs `infra_78s_er_local` (local character at stage i, base monotone up to i) and `infra_78s_er_transfer`
  (copies over A still compute the type over B with the same exception estimate when the type over B is free
  from A). Continuity and `infra_78s_eb_req1_bound` put the list in S_{j0}; the copies at the cover of j1
  (`BkSucc2`) are moved to X_i. For λ = 0 the list is empty. REPAIR OF STUB DECOMPOSITION:
  `[CategoricalUnbounded K]` added to `infra_78s_eb_req2` (a standing assumption of `infra_78s_en_build`,
  needed by Proposition 6.13).
- `infra_78s_er_transfer` proved (Dec 8): aec.tex 2969 "Approximations placed in a later intervening successor base still compute it over X_i by the free-extension theorem." If |κI| ≤ |Z| + ℵ₀ the bound is trivial; otherwise the copies form an approximation sequence over A at test size |Z| (their exception estimate read in Y_B along g, `W.diagram_preserved`), Z has a sequence-move Z₀ in A (`infra_613s_common_move`), tied freeness answers Z as the type answers Z₀, and every copy good at Z₀ is good at Z. Not a repair.
- `infra_78s_er_local` proved (Dec 8): aec.tex 2969 "Local character applied to that list, whose length is at most λ < cf(i), says that its actual type over X_i is free from some earlier stage." The bases below i form a `SameLevelChain` with union X_i (`contX`); Proposition 6.13 (`infra_613s_local`) gives j_o; `infra_78s_tied_base_mono` moves freeness up to every k < i. REPAIR OF STUB DECOMPOSITION: the conclusion is stated for k < i (stub: k ≤ i); `infra_78s_eb_req2` takes k the cover of j1 < i, which is < i since i is a limit (adjusted there in the same commit).
- `infra_78s_eb_matrix` pre-decomposed and assembled (Dec 8), sorry-free: the stage data `General.Stage78`
  (one column of `General.Matrix78`: X_i ≤ Y_i, X → X_i, b, R_i, S_i, invariant (5)), steps `General.StageArr78`,
  chains `General.StageChain78` and unions `General.IsUnion78` (general-scheme port of the single-model
  `Infra78Stage` / `infra_78_StageArr` / `infra_78_LimSpec`, MatrixEngine.lean). Stubs: `infra_78s_eb_seed`
  (aec.tex 2944 "Extend X by a presentation arrow to a level-κ object X_0, and choose Y_0 ≥ X_0 containing a
  realization b of the free lift of p"), `infra_78s_eb_succ` (2969-2973 "At successor stages, process all
  at-most-λ lists ... apply Proposition 7.3 ... At other stages use compatible extensions and the bookkeeping
  closures"; stage forms `BkS1_78`, `BkS2_78`, `DichS78` of `BkSucc1`, `BkSucc2`, `Dich`), `infra_78s_eb_limit`
  (2973-2975 "At limits use the working scheme's unions; Definition 7.7 preserves the marginal invariant") and
  `infra_78s_eb_engine` (the transfinite recursion). Interpretation, not a repair.
- `infra_78s_eb_seed` proved (Dec 8): aec.tex 2944-2956 "Extend X by a presentation arrow to a level-κ object X_0, and choose Y_0 ≥ X_0 containing a realization b of the free lift of p. ... with I_p ⊆ R_i and b ⊆ S_i." R_0 is the image of the approximation list (|κIndex × p.idx| < λ < ρ), S_0 = j_0[R_0] ∪ b. Not a repair.
- Interpretation (design decision, Dec 8) on sharing code between the single-model engine (MatrixEngine /
  MatrixRecursion / Bookkeeping / SuccessorStep / LimitStep) and the general one (`infra_78s_eb_*`): the
  single-model scheme *is* an instance of the General API (`P.scheme : WorkingScheme K oneVertexShape`), but the
  single-model engine is phrased on plain carrier maps (`Infra78Stage`, `infra_78_StageArr`,
  `infra_78_LimSpec`, using that every level-κ object lives on `κ.ord.ToType`, `infra_78_carrier_fixed`),
  not on `SystemArrow`s; its consumers (15 files, e.g. `Infra78Matrix`, the bookkeeping sets on carriers)
  are stated in that form. Re-deriving them as thin corollaries of the general engine needs a SystemArrow ↔
  plain-map bridge for every statement, which costs more than the port, and closes no hole (they are already
  proved). So the single-model files are kept unchanged; the general engine is written once in the General API
  (only the parts `infra_78s_eb_matrix` needs), and model-independent ordinal lemmas are reused from
  Bookkeeping.lean (`infra_78_stg`, `infra_78_stg_lt`, `infra_78_stg_mono`, `infra_78_stg_surj`,
  `infra_78_stg_ord_limit`) rather than re-proved. A later specialization of the general engine to
  `P.scheme` could retire the single-model engine; not done.
- `infra_78s_eb_engine` proved (Dec 8): aec.tex 2948-2956 "We construct continuous pairs X_i ≤ Y_i (i ≤ ρ^+)
  at level κ, with a single fixed b in all the upper objects. ... we also keep increasing continuous sets R_i ⊆ X_i,
  S_i ⊆ Y_i". The ρ⁺ recursion is the generic coherent-chain engine `infra_78_coherent_chain_engine`
  (ChainEngine.lean, reused unchanged): successor stages are a chosen instance of the successor operator, limit
  stages a chosen union (2973 "At limits use the working scheme's unions"); identity and composition laws come
  from the engine, continuity from the union clauses. Interpretation (not a repair): the engine wants
  non-dependent step data, so steps are packed as `General.Mor78` (formal identity / step with endpoints / junk
  for mismatched composites) and read back by `General.Mor78.eval`; `General.StageArr78.refl/comp` added. No
  statement changed.
- `infra_78s_eb_limit` pre-decomposed and assembled (Dec 8), sorry-free: `infra_78s_el_cocone` (the union
  pair, aec.tex 2973-2975 "At limits use the working scheme's unions ... All these unions have size κ, since
  ρ^+ < κ"), `infra_78s_el_galois` (the mark keeps the type of p, 2948 "a single fixed b in all the upper
  objects") and `infra_78s_el_inv5` (2973 "Definition 7.7 preserves the marginal invariant"). The union stage
  takes R_∞ = ⋃_a R_a, S_∞ = ⋃_a S_a (size ≤ |k|·ρ = ρ), the arrow X → X_∞ and the mark b through one fixed
  earlier stage (independent of the stage by compatibility). Interpretation, not a repair.
- `infra_78s_el_cocone` proved (Dec 8): aec.tex 2973-2975 "At limits use the working scheme's unions ... All
  these unions have size κ, since ρ^+ < κ." `general_54_directed_union` on the chains X_a, Y_a (a < k; |k|·κ = κ),
  the union arrow X_∞ → Y_∞ by its universal property. The identity law of the chain is derived (the self-steps
  are idempotent injective arrows), not assumed. Not a repair.
- `infra_78s_el_galois` proved (Dec 8): aec.tex 2948 "with a single fixed b in all the upper objects". The
  stage's mark type gives the diagrams of p over queries of size < λ (`infra_612s_dEq_of_sameGalois`), the leg
  Y_a → Y_∞ preserves them, and the cross-level realization `infra_78s_es_galois` gives the Galois type of p in
  the union pair. Not a repair.
- `infra_78s_el_inv5` pre-decomposed and assembled (Dec 8), sorry-free, by the two cases of the standing
  hypothesis on the mark (aec.tex 2940 "let p = tp(b/X) be a finite-tuple type"; 2942 "More generally the
  assertion holds for a bounded mark b satisfying Definition 7.7"): `infra_78s_el_inv5_fin` (finite mark: local
  character in the union and transitivity) and `infra_78s_el_inv5_tied` (bounded mark, Definition 7.7).
  Interpretation, not a repair. Open fidelity point recorded for `infra_78s_el_inv5_tied`: Definition 7.7
  (`SatisfiesContinuityTied`) holds only on a tail `T_p ⊆ Cl.tail` chosen with p (2928 "at every sufficiently
  closed eligible level to which p is freely lifted"), while the stub's level κ ranges over a subclass T fixed
  before p; the matrix level must be chosen in `T_p` (2942 "Choose a much larger eligible level κ"), which the
  current statements of the 7.8 engine stack (eb_limit / eb_matrix / en_build / engine, κ ∈ T) do not express.
- `infra_78s_el_inv5_fin` proved (Dec 8): aec.tex 2973 "Definition 7.7 preserves the marginal invariant", for a
  finite mark by local character and transitivity (cf. 3077 "Its actual free evaluations at the proper stages
  persist at the union by local character and transitivity"). The stages below the limit form a
  `SameLevelChain` over X_∞ (ordinal indexing by the Bookkeeping lemmas `infra_78_stg`/`_lt`/`_mono`/`_surj`/
  `_ord_limit`, reused unchanged); Proposition 6.13 (`infra_613s_local`) makes the mark free over X_∞ from some
  stage; that stage's invariant (5) is read in Y_∞ (`infra_79s_tiedFreeMixed_right_congr`) and composed
  (`infra_79s_tied_trans`). Not a repair.
- `infra_78s_eb_succ` pre-decomposed and assembled (Dec 8), sorry-free: `infra_78s_sc_dich` (aec.tex 2969-2973,
  the successor extension: Proposition 7.3 and type-identifying amalgamation when some list is nonisolated
  relative to b, compatible extensions otherwise; gives the dichotomy) and `infra_78s_sc_close` (2969 "process
  all at-most-λ lists ... at most ρ^λ = ρ of them ... Their total number of coordinates is at most ρ": enlarge
  the bookkeeping sets to serve the level-λ pair and Lemma 6.9 copy requests; the pair and the arrows are
  unchanged, so the dichotomy is kept). The clause definitions `BkS1_78`, `BkS2_78`, `DichS78` moved unchanged
  from `infra_78s_eb_succ` to `infra_78s_eb_engine` so the pieces can state them. Interpretation, not a repair.
- **REPAIR OF STUB DECOMPOSITION (Dec 8): κ is chosen after p inside p's Definition 7.7 class**
  (resolves the open point on `infra_78s_el_inv5_tied` above). aec.tex 2946 "Fix a bounded approximation
  list I_p in X ... Choose a much larger eligible level κ": κ is chosen after p. 2928 "A bounded marginal
  type p satisfies the continuity condition used here if the following holds at every sufficiently closed
  eligible level to which p is freely lifted." The general Definition 7.7 (`General.SatisfiesContinuityTied`)
  now reads "every sufficiently closed level" as the levels of a refined eligible subclass of `T5`
  (Convention 5.3, 2130 "an unbounded class of refined levels"; the convention used for every other
  "sufficiently closed" in Sections 6-7): its witness class is `∃ T, Tail ∧ EligibleSubclass T5 T ∧ T ⊆
  Cl.tail`. This is the general-scheme form of the single-model ruling (a) (`infra_78_def77_tail_meet`:
  `T ⊆ infra_78_closedTail P`, same quote). It is not a strengthening beyond the paper: both producers
  already chose a refined class (`infra_713s_continuity`: `testingClosed Cl 0 ∩ T1 ∩ T2`;
  `general_theorem_7_13_scheme_package`: now `testingClosed ⟨P, _⟩ 0` in place of `closureTail`, the same
  class `infra_713s_continuity` uses), and `infra_79s_lift_continuity` passes the class through. The
  clause at one level is the new `@[reducible] General.ContinuityTiedAt p hμ'` (unchanged text).
  Threading: `infra_78s_engine` now picks κ in `T' ∩ Ts ∩ Tb ∩ T_p` (two refined classes meet in a refined
  class, Convention 5.3), and the stage stubs `en_build`, `eb_matrix`, `eb_limit`, `eb_succ`, `el_inv5`,
  `el_inv5_tied`, `sc_dich`, `sc_close` take `General.ContinuityTiedAt p hκ` (Definition 7.7 at the chosen κ)
  in place of `SatisfiesContinuityTied Cl p`. `infra_78s_pair` and Proposition 7.8 are unchanged.
- `infra_78s_el_inv5_tied` proved (Dec 8): aec.tex 2973 "Definition 7.7 preserves the marginal invariant", applied at the
  chosen κ (now in p's Definition 7.7 class, see the repair above) to the X-chain below the limit. Its stage-wise
  hypothesis (each stage's mark tied free from X_0) comes from invariant (5) by cancellation: the Theorem 6.10 free lift
  r of the stage-0 mark (`infra_610s_exist`) is free from X by transitivity (`infra_79s_tied_trans`), so it has the
  stage mark's type (`infra_610s_unique`), and right congruence moves the freeness. Not a repair.
- `infra_78s_sc_dich` proved (Dec 8): general-scheme port of the single-model `infra_78_matrix_successor_step`
  (aec.tex 2969-2973). With a failing list d (relative isolation fails), Proposition 7.3
  (`general_proposition_7_3`, second alternative) gives `f : X_i → B` and `qB` with a nonfree extension of
  tp(b, d/X_i) and a free b-marginal; type-identifying amalgamation (`infra_75s_type_amalgam`) gives
  `Y_{i+1}`; the mark type is kept (`infra_78s_el_galois`), (5) by transitivity (`infra_79s_tied_trans`) and
  right congruence, and the nonfreeness transfers to the new pair by left/right congruence. With no failing
  list the stage is kept (identity step; the dichotomy holds vacuously). Not a repair.
- `infra_78s_sc_close` pre-decomposed and assembled (Dec 8), sorry-free: `infra_78s_scc_pair` (2969 "Mixed
  Löwenheim--Skolem supplies the requested level-λ pairs": a level-λ pair inside the level-κ pair covering two
  sets of size ≤ λ) and `infra_78s_scc_copy` (2969 "Lemma 6.9 supplies copies of each top list in the current
  base ... with the displayed exception estimate": λ copies of one list). Assembly (2969 "There are at most
  ρ^λ = ρ of them ... Their total number of coordinates is at most ρ"): the pair requests are indexed by
  pairs of subsets of size ≤ λ of R_i, S_i (≤ ρ^λ = ρ); the list requests by one representative per
  (subset U of λ, values U → S_i) (≤ 2^λ·ρ^λ = ρ), any list d : J → S_i being a reindexing of its
  representative (`diagram_reindex`). The new stage keeps the pair and enlarges R, S only, so the dichotomy
  is kept. Interpretation (representatives for the list types J), not a repair.
- `infra_78s_scc_pair` proved (Dec 8): Definition 5.2(2) mixed downward closure gives A ≤ X covering A_0, then V ≤ Y
  covering B_0 and the image of A; the arrow A → V comes from factorization through the image
  (`infra_79s_factorImage`); occurrence counts by `General.cardOcc`. Not a repair.
- `infra_78s_scc_copy` proved (Dec 8): Lemma 6.9 (`infra_69s_exists_seq`) at κ with test size λ gives τ = λ and more
  than λ indices; λ of them are kept, and the exception estimate passes to the subfamily. Not a repair.
- **REPAIR OF STUB DECOMPOSITION (Dec 8): the 7.13 witness/uniqueness stubs take the level closure `Cl`.**
  aec.tex 3062 (Lemma 7.12 proof) "Theorem 7.9 supplies an all-dominated realization over M_i + b_i. Primeness
  embeds it into a compatible actual ambient over this tuple". The general Theorem 7.9
  (`general_theorem_7_9_scheme`) is stated relative to a level closure `Cl` (its Definition 7.7 clause), so
  `infra_713s_witness`, `infra_713s_unique`, `infra_713s_lift_det` and `infra_713s_lift` now take
  `(Cl : General.LevelClosure W T5)`, as `infra_713s_continuity`, `infra_713s_cont_whole` and
  `general_theorem_7_13_scheme` already do. No statement is otherwise changed.
- `infra_713s_witness` pre-decomposed and assembled (Dec 8), sorry-free, following the single-model split
  (`infra_712_existence_at_of_parts`): `infra_713s_wt_prechain` (aec.tex 3062, the chain in a common ambient with
  the list; itself to come from `infra_713s_wt_succ`, Theorem 7.9 existence plus its primeness clause, and
  `infra_713s_wt_limit`, coherent unions) and `infra_713s_wt_free` (3062 "finite domination makes the actual
  b_i free over M_i from A"; Lemma 7.11 for the scheme with the products from product independence; to be split
  further). New definitions `General.TiedListPreChain` (the witnessing chain without its `free` field),
  `AllDominatedIncrement`, `FreeAt`, `toChain` in `infra_713s_wt_defs`, copied from the single-model
  `TiedListPreChain`. Interpretation, not a repair.
- `infra_713s_wt_succ` proved (Dec 8): port of `infra_712_succ`; Theorem 7.9 existence for the finite mark read in
  the ambient, then its same-level primeness clause with the identity type (`general_theorem_7_9_scheme`). Not a repair.
- `infra_713s_wt_limit` proved (Dec 8): port of `infra_712_limit`; `general_54_directed_union` (identity law from
  injectivity of the idempotent self-steps; size μ·μ = μ), the arrow into the ambient by its universal property. Not a repair.

- `infra_713s_wt_limit` restated (Dec 8 evening) — REPAIR OF STUB DECOMPOSITION: the hypothesis `#ι ≤ μ` is
  dropped. The union's size bound now comes from the maps `g i` into the common ambient `N` (each vertex of the
  union is covered by one chosen preimage per point of `N`, so the covering set has size ≤ `#N = μ`); aec.tex 3062
  "maintain a common ambient containing the original list and the already constructed witnessing chain". Reason:
  the pre-chain stub only assumes `#(Σ i, L.indexAt i) < μ` (Theorem 7.13 "bounded ... list"), and empty entries
  `L.indexAt i` make `|δ| ≤ μ` (line 3049) not derivable from it; the strengthened step avoids adding a hypothesis.

- `infra_713s_wt_prechain` proved (Dec 8 evening): port of `Lemma712Recursion.lean` (aec.tex 3062 "maintain a common
  ambient containing the original list and the already constructed witnessing chain ... At limits take the coherent
  unions"). Code sharing: the transfinite recursion reuses the model-independent `infra_78_coherent_chain_engine`
  unchanged (stages `General.WtRec.Over L.host`, maps `Unit`, arrow relation `Le` = "factors over the host").
  Design decision (not a bridge): the single-model `Infra712Rec.StrongSub` represents stages as *subsets* of the
  host and cannot be reused for a multi-vertex scheme; `Over` replaces the subset by a permitted arrow into the host,
  and the factorizations are unique because vertex maps are embeddings, which gives the identity/composition laws.
  The single-model file is left as is (rewriting it as a corollary would need a StrongSub↔Over bridge for every
  statement and removes no sorry). interpretation: the pre-chain's `top` is the host `L.host` with `listToTop = id`
  (the "common ambient"), as in the single-model proof. No size hypothesis is used (see the `wt_limit` repair).

- `infra_713s_wt_free` pre-decomposed (Dec 8 evening) and assembled by well-founded induction from `infra_713s_wf_step`
  (single-model `infra_712_free_marks_of_step`). Stubs, each mirroring a single-model piece: `infra_713s_wf_first`
  (`claim_first`), `infra_713s_wf_limit` (`claim_limit`, via `infra_613s_local` + `infra_613s_trans`), `infra_713s_wf_sc_prod`
  (`infra_711_succ_product`), `infra_713s_wf_succ` (`infra_711_successor_of_product`, via
  `general_proposition_7_5_scheme_product_free` + `infra_613s_trans`), `infra_713s_wf_claim` (`claim_all`/`infra_711_at_level`),
  `infra_713s_wf_products` (`infra_712_products`), `infra_713s_wf_step` (`infra_712_free_step_of_products`); vocabulary
  (`selectionOver`, `jointWith`, `prodBelow`, `freeAt`, `Claim`, `markTuple`) in `infra_713s_wf_defs`, copied onto
  `General.TiedListPreChain`.
  interpretation: Lemma 7.11 (aec.tex 3058, "Suppose (M_i)_{i ≤ δ} is an all-dominated-increment chain ... Induct on the
  stage") is stated on the *pre-chain* at stage `k`, and the freeness of the marks below `k` (a field of a witnessing
  chain, line 3053) enters the successor step as the hypothesis `C.FreeAt i0`. This replaces the single-model truncation
  `TupleList.below`/`truncate`/`free_pull` (≈170 lines) that turned the pre-chain below `i` into a full witnessing chain;
  the paper's claim at stage `k` only uses the stages `≤ k`, so nothing is lost. `wf_products` needs no freeness: the
  products are over `A` (3062 "its products with finite selections of previous marks are still the original ones,
  since arrows preserve types").

- `infra_713s_wf_first` proved (Dec 8 evening): `infra_713s_tiedFree_of_bijective` is the single-model
  `infra_711_tiedFree_of_bijective` ported verbatim to any scheme (its proof never used the one-vertex shape). Code
  sharing: the single-model lemma could become a one-line corollary (`S = oneVertexShape`); left in place to avoid an
  import reshuffle of proved files. Not a repair.

- `infra_713s_wf_sc_prod` pre-decomposed and assembled (Dec 8 evening), as `infra_711_succ_product_of_parts`:
  `infra_713s_wf_sc_pair` (finite product rules for `(x, bᵢ)`, counterpart of `infra_711_succ_pair`) and
  `infra_713s_wf_sc_bc` (free base change, counterpart of `infra_711_succ_base_change`); `infra_713s_pairUp` as
  `infra_711_pairUp`. `infra_713s_wf_products` split into `infra_713s_wp_list` (counterpart of `infra_712_products_L`)
  and `infra_713s_wp_transfer` (counterpart of `infra_712_productTied_transfer`); its own glue (counterpart of
  `infra_712_products_of_L`, ≈40 lines, no truncation needed) is still a sorry. Code sharing: `General.consJoint` is
  stated for any scheme; the single-model `TupleList.consJoint` is its `oneVertexShape` instance (not rewired, to keep
  proved files untouched). Not a repair.

- **infra_713s_wp_transfer (Dec 8, proved). interpretation.** The single-model proof (`infra_712_productTied_transfer`) composes Galois identifications across levels (`infra_612_galois_trans_cross_level_of_base_end`, recursion-closed levels), which has no general-scheme counterpart (amalgamation `infra_79s_amalgam_subclass` is same-level). Instead the product witness is first moved to the level of `A` (`infra_713s_productTied_level`: level copies of the realization and of the lift, Definition 5.2(2); identifications pulled back in one amalgam via `infra_713s_sameGalois_pull`; tied freeness restricted along the copy arrow by the new mixed-level `infra_713s_tiedFreeMixed_restrict` and carried to the lift's copy by `diagram_preserved`). Then only same-level transitivity `infra_79s_galois_trans` is used. Justification: Section 7 preamble (aec.tex 2802) "All objects and extensions in a displayed type are at one eligible level". No new hypotheses.

- **infra_713s_wp_list (Dec 8, proved).** Verbatim port of `infra_712_products_L` / `infra_712_products_L_snoc`: level copies `infra_713s_level_copy` / `infra_713s_finite_to_level`, Proposition 6.12 `infra_612s_exist` / `infra_612s_symm` / `infra_612s_perm` (applied with the level joints themselves as copies), transfer `infra_713s_wp_transfer`. The single-model cross-level `infra_712_gtrans` becomes `infra_713s_gtrans` on same-level `infra_79s_galois_trans`: every middle and end is at the level of `A`. Not a repair.

- **infra_713s_wf_sc_pair (Dec 8, proved).** Verbatim port of `infra_711_succ_pair`. Freeness of `b_{i₀}` is the pre-chain hypothesis `C.FreeAt i0` (Definition 7.10, as in `wf_succ`); `infra_711_tiedFree_base_equiv` is `infra_79s_tiedFreeMixed_left_congr`; level-joint 6.12 via `infra_612s_symm` / `infra_612s_assoc` (joints taken as their own copies); `infra_711_product_exists_level` ported as `infra_713s_product_exists_level` (Theorem 6.10 `infra_610s_exist`); cross-level transitivity and `infra_711_product_joint_transfer` replaced by same-level `infra_79s_galois_trans` (`infra_713s_trans_base`) and `infra_713s_wp_transfer` (all joints at the level of `A`); size bounds `≤ ℵ₀` replaced by finiteness `< μ`. Model-independent equivalences `infra_711_consEquiv`, `infra_711_equiv_aux(2)` reused unchanged (import of `Lemma711Successor`). Not a repair.

- **infra_713s_wf_sc_bc (Dec 8, proved).** Verbatim port of `infra_711_succ_base_change`: freeness of `b_{i₀}` is the pre-chain hypothesis `C.FreeAt i0`; the tied free lift is Theorem 6.10 `infra_610s_exist`; Proposition 6.12 "(p ⊗ q)^B = p_B ⊗ q^B" (aec.tex 2733) is `infra_612s_base_change` with the joints as their own copies; `infra_711_tiedFree_base_equiv` is `infra_79s_tiedFreeMixed_left_congr`; `infra_711_isProductTied_incl_congr` ported as `infra_713s_isProductTied_incl_congr`. Not a repair.

- **`infra_82_mixed_preserve_compute_type` pre-decomposed and assembled (Dec 8 night). REPAIR OF STUB DECOMPOSITION, not of the
  English proof.** English (3329): "Matched small approximation lists can be matched in the two large bases by underlying
  homogeneity. Those lists compute the transported types". Route = the single-model `infra_82_comparison_preservation_single`:
  the image joint `tp(f₁ t₁, b₁/N₁.X)` is isolated relative to the mark by the pushed fragment `f₁ Z` (Lemma 7.2, 2827-2830
  "Moreover this type is isolated relative to u, using the same isolating fragment as q. The second assertion also holds when A
  is at a smaller eligible level than B"); the competitor `(f₂ t₂, b₂)` read over `N₁.X` along `e` has the same mark marginal
  and the same diagram over `f₁ Z`, so it has the same type. New stubs: Section 7 `infra_72s_mixed_isolated` (any-scheme
  mixed "Moreover" clause; single-model form is the second conjunct of `infra_72_mixed_level`), Section 8
  `infra_82_mixed_compute_marg` (port of `infra_82_mark_transport_cross_single`, Definition 8.1 at 3303) and
  `infra_82_mixed_compute_diag` (port of `infra_82_orbit_diagram_cross_single`). Stub repairs: `compute_type` and
  `infra_82_mixed_preserve_compute` return an eligible subclass of `R` instead of a threshold `θ` (Lemma 7.2's closure
  refinement, 2816 "at sufficiently closed eligible levels"), and take `[CategoricalUnbounded K]` and
  `hTA : P.TiedAlongGeneral` (Definition 8.1, as `lemma_8_2` already does); `infra_82_mixed_preserve_above` now refines
  `R` by `lift` then `compute` before `test`.

- **`infra_72s_mixed_isolated` assembled (Dec 8 night), not a repair.** Lemma 7.2 "Moreover" (2827-2830) for any scheme,
  mixed levels: (d) the competitor's marginal is tied free (`infra_79s_tiedFreeMixed_right_congr`), (e) the competitor and
  `qB` are both tied free lifts of `q` (`infra_72s_tied_of_isolated_mixed`) and Theorem 6.10 uniqueness
  (`infra_610s_unique`) identifies them. Steps (a)-(c) (the competitor read over `A` is `q`, 2812 "tp(u'/A) = p and
  D(u', c', Z) = D(u, c, Z) ⇒ q' = q") are the new stub `infra_72s_mi_over_A`; plan in its docstring: cross-level
  transitivity `infra_79s_galois_trans`, a level-ν copy `infra_713s_level_copy`, and the testing theorem across levels
  `infra_79s_id_testing` instead of the single-model realization route.

- **Lemma 8.2 reflection and same-level image test re-decomposed (Dec 8 night). REPAIR OF STUB DECOMPOSITION, not of
  the English proof.** English (3331): "Inside the second small base, realize a copy of this list over the second small
  approximation list and the required base entries"; (3333) "Match that test upstairs over both approximation lists. Each
  list computes the free extension of its small type there, and the large pair isomorphism identifies the answers.
  Transport back to the small bases. The answers agree on all tests up to the bound, and Theorem 6.6 identifies the whole
  types. Apply the small pair isomorphism test." The old stubs realized the copy `Wcopy` of `β f₁ Z₁` alone, so nothing
  tied it to `(b₂, t₂)` and `infra_82_mixed_reflect_types` was unprovable. Changes: (1) `infra_82_mixed_reflect_realize`
  now realizes `Wcopy` jointly with the second approximation list `Z₂` (diagram of `(Z₂, Wcopy)` in `M₂.X` = diagram of
  `(f₂ Z₂, β f₁ Z₁)` in `N₂.X`); `infra_82_mixed_reflect_above` takes `Z₂` from all-domination of the second pair.
  (2) New stub `infra_82_reflect_large_swap` ("each list computes": `f₂ Z₂` isolates the image joint `f₂(b₂, t₂)` over
  `N₂.X`, Lemma 7.2 "Moreover" mixed, so two lists with one diagram over `f₂ Z₂` have one diagram with the image joint).
  (3) New stub `infra_82_reflect_small_type` (the small-level type match `tp(t₁, b₁/M₁.X)` ↦ `tp(t₂, b₂/M₂.X)` along `e`).
  (4) `infra_82_mixed_reflect_types` is now: small type match, base entries, small pair isomorphism test.
  (5) `infra_82_orbit_same_level_image_test` returns an eligible subclass and takes the mark marginal `hFree` (3327 "The
  prescribed type of the mark in the second base is the free extension of its type in the first base"), which
  `infra_82_orbit_same_level_above` already derives; `image_vertex`, `image_pos`, `image` change from a threshold to an
  eligible subclass accordingly (Lemma 7.2's closure refinement, 2816 "at sufficiently closed eligible levels").
  (6) `hord : IsOrdinaryScheme W` and `hElig : EligibleSubclass W.eligible W.eligible`, needed by the pair test
  `infra_82_mixed_preserve_test` / `infra_82_pointed_eligible`, are threaded through `reflect_types`, `reflect_above`,
  `reflect_general`, `image_test` … `orbit_same_level_general`. They are standing assumptions of Section 8, already
  hypotheses of `lemma_8_2`, `Lemma82Steps` and `infra_82_remaining`: aec.tex 3301 "Throughout this Section, C is a working
  scheme whose arrows are precisely the componentwise strong embeddings preserving its specified maps and distinguished
  data. In particular, there is no additional condition on intersections or on bases" (no extra isomorphism condition:
  `IsOrdinaryScheme`, Definition 5.2) and "An unbounded output class is asserted under the eligible-subclass hypothesis
  of Convention 5.3" (`hElig`). Stale `todo/infra_82_mixed_preserve_compute_type.lean` removed (that hole was closed
  in 7dd17489/a656083c).

- **infra_82_mixed_reflect_realize (Dec 8 night, proved), not a repair.** 3331 'the diagram of the second list is unchanged under its mixed embedding, and mixed saturation in the underlying scheme realizes the joint diagram': `f₂` preserves the diagram of `Z₂`, `IsSaturated` realizes `(f₂ Z₂, β f₁ Z₁)` over `Z₂` in an extension, and same-level homogeneity pulls it back into `M₂.X` (the argument of `general_615_saturated_in_object`).

- **infra_82_reflect_large_swap (Dec 8 night, proved), not a repair.** `f Z₂` isolates the image joint `(b∘f, f t)` over `N.X` (`infra_72s_mixed_isolated` with `infra_82_joint_ext` and the mark marginal `infra_82_mark_tied_general`); homogeneity of `N.X` gives an automorphism fixing `f Z₂` and moving `L` to `L'`; it preserves the mark type (`infra_82_mark_type_iso_general`, Definition 8.1 3303 'commutes with isomorphisms') and the diagram over `f Z₂`, so isolation identifies the joint types and `infra_79s_diagramEq_of_sameGalois` gives the diagrams.

- **infra_82_reflect_small_type (Dec 8 night, proved), not a repair.** The test is the isolating list `Z₁` itself (3333 'Match that test upstairs over both approximation lists'): the diagram of `(b₁, t₁, Z₁)` goes to `(f₂ b₂σ, f₂ t₂, β f₁ Z₁)` along `β ∘ f₁`, that of `(b₂σ, t₂, Wcopy = e Z₁)` to `(f₂ b₂σ, f₂ t₂, f₂ Wcopy)` along `f₂`; `infra_82_reflect_large_swap` (with the joint copy) identifies the two upstairs diagrams ('the large pair isomorphism identifies the answers'); the mark marginal is `infra_82_mark_reflect_general`; isolation by `Z₁` (Theorem 6.6 / Definition 7.4) gives the whole type. The uniform testing bound (`infra_79s_id_testing`) is not needed: the isolating list already bounds the test.

- **infra_82_mixed_reflect_types (Dec 8 night, proved), not a repair.** `infra_82_reflect_small_type`, then the base entries from the type match (as at the end of `infra_82_mixed_preserve_compute`), then `infra_82_mixed_preserve_test` at the small level. todo file removed. **interpretation** (for `infra_82_reflect_small_type`): 3333 tests 'a parameter tuple of the size required by the uniform testing bound'; the Lean proof tests the isolating list `Z₁` itself, whose isolation (Definition 7.4 all-domination, Lemma 7.2) already identifies the whole type, so Theorem 6.6's role is played by `IsIsolatingFragment` rather than `infra_79s_id_testing`.

- **infra_82_orbit_same_level_image_test (Dec 8 night, proved), not a repair.** `f Z` isolates the image joint (`infra_72s_mixed_isolated` with `htied`'s premise `infra_82_joint_ext` and the mark marginal `hFree`); `eα` preserves the mark type (`infra_82_mark_type_iso_general`) and the diagram over `f Z` (`hD`), so the joint types agree (3327 'The approximation calculation and the testing bound show that it transports the whole joint type'); base entries follow, and `infra_82_mixed_preserve_test` at the level of `N` gives the pair isomorphism ('The first part of the Lemma gives an isomorphism of the pairs taking the old tuple to its image'). todo file removed.

### Item 3, minimal data with the product clauses (Dec 15): the paper constructs them

aec.tex 3961 (Definition 10.3): "For $ M\_0 \le\_K M $ with $\textbar M\textbar{} \ge \lambda\_0 $, let $ P(M) $ be the set of realizations of $ p\_0 $ in $ M $. ... A finite ordered list of distinct points in $ P(M) $ is independent if its type over $ M\_0 $, computed in such a section, is the product of the corresponding copies of $ p\_0 $." 3963: "These definitions do not depend on the section. ... Products are permutation invariant, so independence is a property of the underlying finite set. Strong embeddings over $ M_{0}$ preserve and reflect both membership in P and finite independence." 2688 (Proposition 6.12): "realize $ p $ in an extension $ B \ge A $ and then realize $ q^{B} $ in a further extension. The joint type of $ (x, y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices. ... Finite products associate, are permutation invariant, and commute with coordinate projections." 3941 (Proposition 10.2): "over every $ M_{0} \leq_K A ∈ K $ of size \(λ_{0},\) there is exactly one nonalgebraic extension of $ p_{0}.$ This extension is its free lift."

Decision: the products are constructed by the paper (Definition 10.3 on top of Propositions 6.12 and 10.2), not assumed, so they are built here as new nodes. Finding: the products that `infra_10_2_product` put into Proposition 10.2's data are a placeholder (lists of length at most one), the `noPairs` predicate of `AEC.Audit.lemma_10_4_false`, which violates the `step` clause; Proposition 10.2's statement does not mention products, so it is untouched, but Theorem 14.5 cannot use that data as it is.
- INTERPRETATION: `MinimalData.SemProduct` (AEC/Section10/SemProduct.lean, Definition 10.3) builds `tp(xs/M₀) ⊗ p₀` as Proposition 6.12 builds `p ⊗ q`: the earlier entries lie in a model `B ≥ M₀` of size λ₀ and the new entry realizes `p₀` outside `B` (the free lift `p₀^B`, the unique nonalgebraic extension by Proposition 10.2), with the configuration placed in an amalgam (3967 "an identification of two copies of that type is witnessed in an amalgam"). A singleton product is a realization of `p₀` (`singleton_iff`, proved).
- REPAIR OF STUB DECOMPOSITION: `infra_14_5_point_data` is now an assembly: Proposition 10.2's data with its products replaced by `SemProduct`, and the six clauses of `MinimalData.ProductAxioms` as Section 10 stubs `infra_10_3_sem_nodup`, `infra_10_3_sem_perm`, `infra_10_3_sem_sublist`, `infra_10_3_sem_map_strong`, `infra_10_3_sem_step`, `infra_10_3_sem_tower`.
- No paper-result statement changes. Once the clauses are proved, the `hD : D.ProductAxioms` hypotheses on Section 10–14 results remain as they are (they are hypotheses on the data, discharged at Theorem 14.5); removing them from intermediate paper results is a separate cleanup.
- infra_10_3_sem_nodup proved (Dec 15): by induction on SemProduct; the new entry lies outside the model B that holds the earlier entries. sorryAx-free.
- infra_10_3_sem_step proved (Dec 15): the extension of a product by a realization outside a size-λ₀ section is the snoc constructor with B the section and W the extension; the earlier entries are carried by infra_10_3_sem_map_strong (open), so the node is provisional until that clause is proved.
- REPAIR OF STUB DECOMPOSITION (Dec 15): the clauses perm, sublist, map_strong, step and tower are false for arbitrary minimal data, whose `realizes` field is unconstrained (e.g. map_strong on singletons is exactly invariance of `realizes`). They now take `hreal : D.RealizesStrong` (strong maps over M₀ preserve and reflect realization of p₀; aec.tex 3963 "These definitions do not depend on the section. ... Strong embeddings over $ M_{0}$ preserve and reflect both membership in P and finite independence"), and the new stub `infra_10_3_data` (Section 10) rebuilds Proposition 10.2's data with that property (`infra_10_2_transport` defines `realizes` through a size-λ₀ strong section carrying a type equal to p₀: forward invariance composes the section with the strong map; reflection takes an LS section of the smaller model and uses coherence). `infra_14_5_point_data` uses it in place of `proposition_10_2`. Nothing about a paper-result statement changes.

### Dec 15 (continued, after cef1fc15)

* `infra_10_3_data` proved. REPAIR OF STUB DECOMPOSITION: `infra_10_2_transport` and `infra_10_2_type` now also export that realization of p₀ is preserved and reflected by strong maps over M₀ (aec.tex 3963 "These definitions do not depend on the section. ... Strong embeddings over $ M_{0}$ preserve and reflect both membership in P and finite independence"). Forward composes the section with the strong map; backward takes a Löwenheim-Skolem section of the smaller model around M₀ and the point (`exists_strong_hull_exact_card`) and identifies the two types in the larger model. `infra_10_3_data` rebuilds Proposition 10.2's data exactly as `infra_10_2_remaining` does.
* Definition 10.3 independence repaired (INTERPRETATION, repair of the definition): `MinimalData.SemProduct` is now "computed in such a section" (aec.tex 3961 "A finite ordered list of distinct points in $ P(M) $ is independent if its type over $ M\_0 $, computed in such a section, is the product of the corresponding copies of $ p\_0 $"): some strong section of size λ₀ containing M₀ and the entries carries the Proposition 6.12 product `SemProductIn` (the old inductive). The old version put the amalgam over all of M, which is not the paper's definition and left map_strong needing amalgamation over models of arbitrary size. New `MinimalData.RealizesLocal` (3961: a realization is witnessed in a strong section of size λ₀), exported by `infra_10_2_transport`/`infra_10_2_type`/`infra_10_3_data`, gives the singleton clause. New stubs (REPAIR OF STUB DECOMPOSITION, aec.tex 3963 "These definitions do not depend on the section"): `infra_10_3_sem_transfer_fwd`, `infra_10_3_sem_transfer_bwd`. `infra_10_3_sem_nodup` re-proved; `infra_10_3_sem_step` reopened (its old proof used the old definition).
* Proved `infra_10_3_sem_transfer_bwd`, `infra_10_3_sem_transfer_fwd` (forward: cut the witness amalgam to λ₀ with `exists_section_two`, amalgamate at λ₀), `infra_10_3_sem_map_strong` (reflection: LS section of the smaller model, a third section of size λ₀ holding both, aec.tex 3963), `infra_10_3_sem_step`, `infra_10_3_sem_tower`, `infra_10_3_sem_sublist`.
* `infra_10_3_sem_perm` split (REPAIR OF STUB DECOMPOSITION): assembled from `infra_10_3_sem_perm_swap` (exchange of the last two entries inside a size-λ₀ section). STUCK: this is Proposition 6.12's "Binary products are symmetric" (aec.tex 2688) for products of p₀. The repo proves that clause only for `IsProductTied` over general single-model scheme objects (`proposition_6_12`, Section6/ProductTied.lean); no bridge from `SemProductIn` (size-λ₀ models, free lift = unique nonalgebraic extension) to it exists. A direct proof from `unique_ext`/amalgamation alone does not go through (symmetry of the free-lift product is the substantive content). Next step for it: write the bridge at level λ₀.
* `infra_12_2_succ_inactive` split (REPAIR OF STUB DECOMPOSITION) and assembled: stubs `infra_12_2_inactive_points` (P(X_t) is the image of P(X_{a(t)}), a(t) the largest active lower label) and `infra_12_2_inactive_bij` (Corollary 10.10 no growth: X_{a(t)} → X_t is bijective above its threshold; aec.tex 5196 "It also shows that an inactive vertex equals $ X\_{a\_L(t)}$"). The lift at every t is the prescribed map at a(t) (a proper face, since the top label is inactive) carried along the identifications (aec.tex 4680 "Every vertex is the vertex at its largest active lower label, which is contained in u. Thus the map at u already gives all the comparisons in question").

### Handoff (Dec 15, after 139cc075)

Done this session (from cef1fc15): Section 10.3 product clauses all proved except the binary swap; Definition 10.3 independence repaired to be computed in a size-λ₀ section (INTERPRETATION, aec.tex 3961); `infra_12_2_succ_inactive` proved via Corollary 10.10's identification of a vertex with its largest active lower vertex.

Open leaves (6 sorry), in paper order:
* `infra_10_3_sem_perm_swap`: binary symmetry of products of p₀ inside a size-λ₀ section (aec.tex 2688 "Binary products are symmetric"; 3963 "Products are permutation invariant"). STUCK: needs a bridge from `SemProductIn` (free lift = unique nonalgebraic extension over size-λ₀ models) to `IsProductTied` of `proposition_6_12` (Section6/ProductTied.lean) over `(singleModelData_of_categorical K).scheme` objects at level λ₀, whose symmetry clause is proved. Blocks `infra_10_3_sem_perm` → `infra_14_5_point_data`.
* `infra_12_2_succ_active`, `infra_12_3_above`, `infra_12_5_raw`, `infra_12_6_above`: still need the Section 12 definitions (occurrence-tagged boundary lists and bounded K-diagrams, aec.tex 4670/4678; tiled presentations with a top-only tile, 4770; parameter layouts, Lemma 12.5) written from the quoted text, then each node split.
* `infra_14_3_step`: Lemma 14.3's induction step (aec.tex 5254–5266): continuous chains of subsystems and compatible isomorphisms built with Lemma 14.2's extension part; split it first (inactive top, initial stage, successor stage, limit stage, union).

### Item: `infra_10_3_swap_tail` split into the bridge (a)–(e) (Dec 15)

Quotes: aec.tex 2688 (Proposition 6.12) "For bounded types $ p(x) $, $ q(y) $ over $ A $, realize $ p $ in an extension $ B \ge A $ and then realize $ q^{B} $ in a further extension. The joint type of $ (x, y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices. ... Binary products are symmetric, with the indicated permutation of coordinates. Finite products associate, are permutation invariant, and commute with coordinate projections."; 3963 "These definitions do not depend on the section. ... Products are permutation invariant, so independence is a property of the underlying finite set."; 3941 (Proposition 10.2) "there is exactly one nonalgebraic extension of $ p_{0}.$ This extension is its free lift."; 3967 "an identification of two copies of that type is witnessed in an amalgam".

REPAIR OF STUB DECOMPOSITION: `infra_10_3_swap_tail` is now a proved assembly (modulo the stubs) of six Section 10 nodes, all with coded size-λ₀ models (`SMObject.ofModel`) over the coded copy of M₀ in `(singleModelData_of_categorical K).scheme` at level λ₀ (eligible by `D.LamClosed`), tuples by `pointsOver` indexed by `ULift (Fin k)`:
* (a) `infra_10_3_swap_code`: strong maps of size-λ₀ models are scheme arrows between the codes.
* (b) `infra_10_3_swap_free`: a realization of p₀ outside a size-λ₀ model A ≥ M₀ is the tied free lift (`IsTiedFreeMixed`) of p₀ along the coded copy of M₀ in A (Proposition 10.2's "This extension is its free lift").
* (b') `infra_10_3_swap_free_out`: a tied free lift of p₀ to any object is outside that object.
* (c) `infra_10_3_swap_product`: a Definition 10.3 configuration (entries in a size-λ₀ B ≥ M₀ of an amalgam, new entry outside B) is `IsProductTied tp(v) p₀ tp(v, x)`.
* (d) `infra_10_3_swap_symm`: for `(tp(v) ⊗ p) ⊗ p` at level λ₀, exchanging the last two coordinates keeps the Galois type (Proposition 6.12 clauses 2–4; `proposition_6_12` hides its tail, so the fill uses its level form, λ₀ being above `infra_75_wide P ℵ₀` by `lamClosed_wide_lt`).
* (e) `infra_10_3_swap_realize`: a coded tuple with the Galois type of a tied product `t ⊗ p₀` (last coordinate on the p₀ factor) is a Definition 10.3 configuration.
Assembly: (c) twice gives `(tp(l) ⊗ p₀) ⊗ p₀` for (l, y, z); (d) exchanges y, z; (e) reads (l, z, y) back. For l = [] the first witness is the copy of M₀ itself (nonalgebraicity with `RealizesStrong`). No paper statement changes.
* (a) `infra_10_3_swap_code` proved: the transported map eN ∘ g ∘ eM⁻¹ (transport_strong, strong_trans).

### Handoff (Dec 15, after d67ba33e)

Done this session (from a1f5f629): `infra_10_3_swap_tail` split into the bridge (a)–(e) with the assembly proved (ea716488, board regen 567b1587); (a) `infra_10_3_swap_code` proved (d67ba33e).

Open leaves (10 sorry: 6 open, 4 blocked), in paper order:
* `infra_10_3_swap_free_out` (b'), open. Plan: suppose the free lift's value is `qB.incl x`; take an approximation sequence of p₀ (`SingleModelData.exists_approximationSequence`, AEC/Section6/UniformApproximations.lean:3141; level facts: `lamClosed_rec0`, `lamClosed_wide_lt`), a move `Z0` of the one-point query `[x]` into the coded M₀ (moves are built as in AEC/Section9/infra_9_3_zero.lean:459 / AEC/Section8/TiedAlong.lean:95), and read off `DiagramEq (typeJoint Z0) (infra_612_anchored …)`: the right list has two equal entries, so p₀'s point equals a point of M₀ (needs equality preservation of `D.same`), contradicting `D.nonalgebraic` with `RealizesStrong`.
* `infra_10_3_swap_free` (b), open: existence of the tied free lift of p₀ to the coded A (Theorem 6.10 / `infra_613s_local` chain), it restricts to p₀ and is outside A (b'), so it realizes p₀ (`RealizesStrong` through the Galois amalgam over M₀) and `unique_ext` identifies it with the given point; then transfer `IsTiedFreeMixed` along the same Galois type.
* `infra_10_3_swap_symm` (d), open: level forms `infra_612_tied_symm_copies` (ProductTied.lean:893) and `infra_612_tied_assoc_copies` (:1483) with σ = ℵ₀, `hrec := lamClosed_rec0 K D hD0`, `Order.succ ℵ₀ ≤ λ₀` from `hD0.1`. Route: take `pp = p ⊗ p` (existence clause), use symmetry to make `pp` a product also with the swapped coordinate map, apply associativity twice (once per coordinate map) to get `t2 ~ t2 ∘ swap`, then reindex to `t_vzy` (same host and inclusion, values composed with the swap).
* `infra_10_3_swap_product` (c), `infra_10_3_swap_realize` (e): blocked on (b) / (b').
* `infra_12_2_succ_active`, `infra_12_3_active`, `infra_12_5_raw` (open), `infra_12_6_above`, `infra_14_3_step` (blocked): unchanged from the previous handoff; the Section 12 step machinery (steps of shape Q in G_L 4682, branch worlds with boundary maps 4700–4706 (14), reference chain, tiled presentations with a top-only tile 4770) is still to be written.
* (b') `infra_10_3_swap_free_out` proved: p₀ coded over M₀ is nonalgebraic (RealizesStrong along fH with D.nonalgebraic), and Lemma 10.1 (`infra_10_1_remaining`) carries nonalgebraicity to the tied free lift. No paper statement changes.
* (d) `infra_10_3_swap_symm` proved: Prop 6.12 symmetry of p ⊗ p (level form, σ = ℵ₀) plus associativity applied once for each coordinate map of p ⊗ p, joined by `SameGaloisType.trans_via`. No paper statement changes.
* (b) `infra_10_3_swap_free` proved: the `infra_10_7_free_point` argument with `RealizesStrong` instead of `ProductAxioms` (existence by Theorem 6.10, outside by Lemma 10.1, realization through the Galois amalgam, `unique_ext`, transfer by `infra_612_tiedFreeMixed_copy`). No paper statement changes.
* (c) `infra_10_3_swap_product` proved: section W′ of the amalgam over S and B, B-preimages of v as the realization of tp(v), (b) for the last entry, W′ as the common amalgam. No paper statement changes.
* (e) `infra_10_3_swap_realize` proved. REPAIR OF STUB DECOMPOSITION: the stub now also assumes `t.ν = λ₀`, `j.ν = λ₀`, `#t.idx ≤ ℵ₀` (true at its only use in `infra_10_3_swap_tail`, updated), because Galois types compose only at the amalgamation level λ₀. Proof: level-λ₀ product t ⊗ p₀ over t's host, independence of choices to identify it with j, `trans_via`; B = host of t, last entry outside B by (b′). No paper statement changes. With (a)–(e) proved, `infra_10_3_swap_tail` and hence Definition 10.3 have no sorry left.
* Section 12 machinery, first definition: `GeometricArrow.IsStepOfShape` (AEC/Section12/StepOfShape.lean), aec.tex 4684 "The arrows add rank µ at the labels in a fixed upward closed Q ⊆ L and add no rank at the other labels. Call such a step a step of shape Q." INTERPRETATION: "adds rank µ" = complementary rank µ (`GeometricArrow.complementaryRank`, Prop 11.6(4), cf. 4362), "adds no rank" = complementary rank 0. Imported by `infra_12_2_succ_active` and `infra_12_3_active`.

### Handoff (Dec 15, after 7419d2b1)

Done this session (from aec9c5e5): Definition 10.3 is fully proved. Bridge (b′) `infra_10_3_swap_free_out` 118411ee, (d) `infra_10_3_swap_symm` b47650bf, (b) `infra_10_3_swap_free` 136e141f, (c) `infra_10_3_swap_product` 5ab81889, (e) `infra_10_3_swap_realize` 729e1e0a (REPAIR OF STUB DECOMPOSITION: stub gained t.ν = λ₀, j.ν = λ₀, #t.idx ≤ ℵ₀, supplied by the assembly). That closed `infra_10_3_swap_tail` and also `infra_14_5_point_data`. Section 12 machinery started: `GeometricArrow.IsStepOfShape` (7419d2b1, INTERPRETATION, aec.tex 4684).

Open leaves (5 sorry: 3 open, 2 blocked), in paper order:
* `infra_12_2_succ_active`, `infra_12_3_active` (open): still need the rest of the Section 12 machinery as definitions, each in its own file in AEC/Section12 with quotes: (i) splitting off the last axis k of an n-axis system into the two systems X⁻ → Y⁻, X⁺ → Y⁺ of G_L on a (4684; use `GLSchemeData`/`GeometricSystem` from Section 11 and `Admissible`'s last-axis recursion in AdmissibleFamily.lean); (ii) branch worlds C_η (η ∈ ≤ϵ2) with copies f_η and boundary maps b_η : ∂C_η ≃ ∂R_i commuting with the inclusions (4700–4706, eq. (14)); (iii) the increasing reference chain (R_i : i ≤ ϵ), all at level µ, reference steps of shape Q (4708); (iv) tiled presentations with a top-only tile (4770). Then split the two active cases along the paper: failing lists (13), the tree construction (successor/limit), the orbit-count contradiction via Lemma 6.1 (χ^σ = χ, ϵ least with 2^ϵ > χ).
* `infra_12_5_raw` (open), `infra_12_6_above`, `infra_14_3_step` (blocked): unchanged; split first, then fill.


### Session log (Dec 15, from a2d16c53)

* Section 12 machinery as definitions (each with quotes in its header):
  * `GeometricSystem.splitArrow`, `splitArrow_isStepOfShape`, `PrescribedBoundaryIso.splitLower`/`splitUpper` (AEC/Section12/SplitLastAxis.lean), aec.tex 4682–4688 and 4364. INTERPRETATION: the layers are Lemma 11.5's `lowerLayer`/`upperLayer`; the split arrow is the layer inclusion Z_s ≤ Z_{s∪{k}}.
  * `BranchTree` (AEC/Section12/BranchTree.lean), aec.tex 4698–4706, invariant (14). INTERPRETATION: nodes of length i ≤ ϵ are functions Set.Iio i → Bool; ∂C ≃ ∂R is a `PrescribedBoundaryIso`; the start C_∅ = R_0 = X⁻ with f_∅ = f and identity b_∅ is recorded by equalities and HEq.
  * `TiledOrders.IsRationallyTiledAt`, `TiledOrders.HasTopOnlyTile` (AEC/Section12/TopOnlyTile.lean), aec.tex 4770, 4728. INTERPRETATION: H_i × Q is `Lex (H × ℚ)`; order type µ·µ is `Ordinal.type (· < ·) = µ.ord * µ.ord`.
* Split `infra_12_3_active` (REPAIR OF STUB DECOMPOSITION): assembly proved by cases on `Admissible`: `infra_12_3_act_zero` (zero axes, aec.tex 4676), `infra_12_3_act_lower` (no occurrence on a face containing the last axis, 4694 "the base isomorphism and the strong arrows already give equality"), `infra_12_3_act_upper` (upper test present, the tree argument 4682–4720; its next split (a)–(h) is in its file note). New definition `PrescribedBoundaryIso.JointDiagramAt` (AEC/Section12/JointDiagram.lean, 4678, INTERPRETATION: per-list form of the unchanged 12.3 conclusion). Paper order note: Lemma 12.3's active case is split before 12.2's active case because the 12.2 active case uses 12.3 (4768 "Refine the uniform levels for Lemma 12.3").
* `infra_12_3_act_lower` proved from the new stub `infra_12_3_vertex_card` (REPAIR OF STUB DECOMPOSITION: at a uniform level above the Corollary 10.10 threshold every vertex has size µ, generalizing `infra_11_10_zero_card`; needed so the comparison can pass through the lower top, aec.tex 4694).
* `infra_12_3_vertex_card` proved (Corollary 10.10 rank = size on the span `GeometricSystem.lower t` of the piece images below t, which has size µ; threshold max(lam, ℵ₀)). This closes `infra_12_3_act_lower`.
* `infra_12_3_act_zero` proved from `infra_12_2_step_zero` (zero-axis Theorem 12.2 = pointed categoricity, aec.tex 4676): the strong top isomorphism compares the empty boundary lists.
* Split `infra_12_3_act_upper` (REPAIR OF STUB DECOMPOSITION, Dec 15): assembly proved from (a) `infra_12_3_up_scale` (G_L working scheme, levels, TreeScale; 4692/4696), (b) `infra_12_3_up_failing` (failing lists (13), children Y⁻/Y⁺ of X⁻; 4690), the recursion `infra_12_3_up_tree` (4698–4716) which takes (c) `infra_12_3_up_return` (return isomorphism + transport; 4708–4710), (d) `infra_12_3_up_plus` (plus-child boundary extension; 4714), (e) `infra_12_3_up_limit` (chain unions; 4716) as hypotheses, (f) `infra_12_3_up_leaf` (4718), (g) `infra_12_3_up_separate` (orbits over A; 4720), (h) `infra_12_3_up_count` (Lemma 6.1 bound; 4720). New definitions in Section12/UpperTree.lean (INTERPRETATION): `TopListsDiffer`/`topTestList` (comparisons (13) = bounded K-diagrams in the tops, 4678/4690), `BranchChildren` (4710), `BranchTree.Splits`, `BranchTree.LeafIsoAt` (4718), `ReturnTransport`, `PlusBoundaryExt`, `ChainUnionAt`. The reference step R_i → R_{i+1} (4706) is the minus child of the return transport over R_i. "Different orbits over A" (4720) read as negated `W.DiagramEq` over A (as Claim 11.10). No paper-result statement changed.
* `infra_12_3_up_count` proved: `orbitFamily_overflow` against `infra_11_10_orbit_bound` (Lemma 6.1 bound, aec.tex 4696/4720).
* `infra_12_3_up_leaf` proved: one application of `ExactBoundaryLiftingAt` (induction hypothesis, aec.tex 4718) to C_η, R_ϵ, b_η.
* `infra_12_3_up_scale` proved: Theorem 11.9 (`infra_11_9_remaining`) + root isomorphisms (`infra_11_9_sc_root_iso`) give `GLCategoricalAt`; `proposition_11_7` gives W, the working package and `GLSchemeBase`; levels = strong limits of W.eligible above the template labels; scale by `exists_treeScale_of_strongLimit`.
* `infra_12_3_up_limit` proved (stage (e), 4716): union of Lemma 11.5 (`infra_11_5_union_system_inf`) with cocone arrows made geometric (`PointedSystemEmb.toGeometricArrow`), as in `infra_11_10_tb_limit`. `ChainUnionAt` (INTERPRETATION) now ranges over any well-ordered index type of size < µ (the tree reindexes its stages by `ℓ.ToType`).

### Handoff (Dec 15, after bc8b634e)

Done this session (from a2d16c53): Section 12 machinery as definitions fc725cae (`GeometricSystem.splitArrow` + `splitArrow_isStepOfShape` + `PrescribedBoundaryIso.splitLower/splitUpper` in SplitLastAxis.lean; `BranchTree` in BranchTree.lean; `TiledOrders.IsRationallyTiledAt/HasTopOnlyTile` in TopOnlyTile.lean); `infra_12_3_active` split 5b75566b/84e289b2 (assembly proved; new def `PrescribedBoundaryIso.JointDiagramAt`); `infra_12_3_act_lower` e126a924 (via new `infra_12_3_vertex_card`); `infra_12_3_vertex_card` 9692aed8; `infra_12_3_act_zero` bc8b634e.

Open leaves (5 sorry: 3 open, 2 blocked), in paper order:
* `infra_12_3_act_upper` (open, next): split per its file note (a)–(h). Reuse Claim 11.10's machinery for the scale and the count: `TreeScale` (Section11/Claim1110.lean, with an existence lemma below a strong limit right after it), `OrbitFamily`/`infra_11_10_orbit_bound` (`general_lemma_6_1_scheme`). The split arrow and the upper boundary prescription are `splitArrow` and `splitUpper`; pointedness of the layers is built inside `infra_11_5_split` (extract it as a def if a stub needs it). The tree data is `BranchTree` (C, R, b, incC/incR, copyF, testFace/test/test_same).
* `infra_12_2_succ_active` (open): split after 12.3's upper case, along 4768–4786: boundary union h from Lemma 12.3 specialized to `ih` (level refinement), tiled presentations with a top-only tile (`HasTopOnlyTile`, Prop 11.6 `tsysPres`), invariant (15), forward step (Lemma 6.4 placement + Lemma 12.5 bound + Lemma 12.6 strip realization), backward step by symmetry, union along a countable alternating chain (cf(µ) = ℵ₀).
* `infra_12_5_raw` (open), `infra_12_6_above`, `infra_14_3_step` (blocked): unchanged; split first, then fill.

### Handoff (Dec 15, after 1652e017)

Done this session (from 6304ead3): `infra_12_3_act_upper` split 908e0be2 (assembly proved; definitions in Section12/UpperTree.lean: `TopListsDiffer`, `topTestList`, `BranchChildren`, `BranchTree.Splits`, `BranchTree.LeafIsoAt`, `ReturnTransport`, `PlusBoundaryExt`, `ChainUnionAt`); proved `infra_12_3_up_count` 5ba56e98, `infra_12_3_up_leaf` 19628799, `infra_12_3_up_scale` 9ff952ff, `infra_12_3_up_limit` 1652e017.

Open leaves (9 sorry: 7 open, 2 blocked). Lemma 12.3 upper case, in paper order:
* `infra_12_3_up_failing` (b, 4690): reindex the failing `occ` list (from ¬`JointDiagramAt`, σ < µ because SD.t σ ≤ card top = µ and σ < t σ) into f on the lower top (all lower-face occurrences pushed to X_a) and the upper test (faces containing k, read as faces of the upper layer via withLast). Minus child: `Lemma115Split` (`infra_11_5_split`) gives PX⁻, PY⁻, uniformity and the layer arrow; `splitArrow_isStepOfShape` the step. Plus child: Y's upper layer, reached by `splitLower` e then Y's layer map; e need not carry the chosen pieces of X⁻ to those of Y⁻, so re-piece Y⁺ (Repiece.lean / `GeometricArrow.toRepiece`) or choose the plus child's pieces as e-images plus `upperComplement`; ident = `h.splitUpper` (`splitUpper_layerMap` gives `ident_inc`). Opposite = the failure, after rewriting the tops (Y⁻ top = X top).
* `infra_12_3_up_return` (c, 4708): needs "equality of bounded diagrams in the working scheme is implemented by an isomorphism" (G_L homogeneity at the level): realize X, C as objects (`Gb.realize`), arrows preserve diagrams, saturation of the package; then transport ch0 along the iso (children, tests, ident, opposite via SD.of_strong/isomorphism invariance). Levels: may need the scheme W of `infra_12_3_up_scale`; if so restate (c) to take W, hpack, Gb like (g) (REPAIR OF STUB DECOMPOSITION).
* `infra_12_3_up_plus` (d, 4714): induction over s ⊊ a by cardinality; restrict the plus step and r to the axes s ∪ {k} (`IsPointed.restrictAxes`, infra_11_5_restrict_systems.lean), glue each into an (|s|+1)-axis system (`Lemma115Glue`), apply the hypothesis ExactBoundaryLiftingAt on |s|+1 ≤ m axes; minus map = plus map ∘ ident.
* `infra_12_3_up_tree` (4698–4716): transfinite recursion with (c), (d), (e) as hypotheses; model on `infra_11_10_tb_engine`/`infra_11_10_tb_branch`; reference step at i = minus child of `ReturnTransport` over R_i (arrow from X = incR from the root, cast along `R_root`); limits reindex Iio ℓ by `ℓ.ToType` for `ChainUnionAt`; the limit boundary maps are the unions (well defined by `b_comm` and injectivity, onto by the cover clause).
* `infra_12_3_up_separate` (g, 4718–4720): A = reference images of all splitting tests (≤ χ: nodes below sc.ε.ord number ≤ Σ 2^|i| ≤ χ by `sc.short`, tests ≤ σ); realize R_ϵ as an object U (`Gb.realize`); first splitting node of two leaves: equal A-part (`test_same` + `b_comm`), opposite comparisons (`Splits`) carried to the leaf tops by SD.of_strong and to R_ϵ by j_η; needs a bridge "W.DiagramEq in U ⇒ SD.same of the top lists" (Gb faces; cf. `infra_11_10_sep_bridge` for the converse).
Then, unchanged and still unsplit: `infra_12_2_succ_active` (split along 4768–4786 as in the previous handoff), `infra_12_5_raw`, `infra_12_6_above` (blocked), `infra_14_3_step` (blocked, 5254–5266).

### Session log (Dec 15, from a75272a1)

* Split `infra_12_3_up_failing` (REPAIR OF STUB DECOMPOSITION, Dec 15): assembly proved from `infra_12_3_fail_minus` (minus child X⁻ → Y⁻ by Lemma 11.5 split, step of shape Q; 4682–4684), `infra_12_3_fail_plus` (plus child X⁻ →e X⁺ → Y⁺; 4684, 4710), `infra_12_3_fail_lists` (failing lists (13) at σ < µ; 4690, 4694) and `infra_12_3_vertex_card`; supporting stubs `infra_12_3_fail_image_witness` (pointed isomorphisms carry witnessing partitions; 4360) and `infra_12_3_fail_reindex` (diagram differences survive bijective reindexing). INTERPRETATION (fail_plus): e need not carry the named pieces of X⁻ onto those of Y's lower layer (4710 "using e on the plus base"), so the plus child is Y⁺ re-pieced by the e-images of X⁻'s pieces together with Y's upper pieces (Lemma 11.4 exchange, 4360 "Replacing H_s by any basis of the same flat over its lower span"); vertices and inclusions are Y⁺'s. The identification of proper upper vertices is h.splitUpper (4684–4688). No paper-result statement changed.
* `infra_12_3_fail_minus` proved from `infra_11_5_split` (Lemma 11.5 split of X): layers pointed and uniform, layer arrow a step of shape Q since its complementary pieces are the upper pieces (4684).
* `infra_12_3_fail_image_witness` proved: `GLObjectCode.imageWitness` restated for pointed system embeddings as `imageWitnessEmb` (its proof never used `extends_witness`); `imageWitness` is now its one-line corollary.
* `infra_12_3_fail_reindex` proved from `StableDiagram.same_relevel` along the inverse reindexing.
* `infra_12_3_fail_plus` proved: Lemma 11.5 split of Y; the e-images of X⁻'s pieces form a witnessing partition of Y's lower layer (`infra_12_3_fail_image_witness`); Lemma 11.4 exchange (`infra_11_10_tb_exchange`) along the layer arrow of Y gives the re-pieced Y⁺; rank µ = µ + µ at each label (µ infinite).
* `infra_12_3_fail_lists` proved: f = lower-face occurrences pushed to X⁻'s top, test = the remaining occurrences as faces `toOld s` of the upper layer; comparison carried to the upper-layer tops by `SD.of_strong`/`trans` and through the reindexing `infra_12_3_fail_reindex`; σ < µ from σ < t(σ) ≤ |X_a| = µ. With this `infra_12_3_up_failing` (b) is sorry-free.
* Split `infra_12_3_up_return` (REPAIR OF STUB DECOMPOSITION, Dec 15): restated to take the working scheme W, its package and the G_L base Gb of `infra_12_3_up_scale` and an eligible level (the return isomorphism is "equality of bounded diagrams in the working scheme is implemented by an isomorphism", 4708); `infra_12_3_act_upper` passes them (still matches its use). Assembly proved from `infra_12_3_ret_iso` (pointed bijective ψ : C ≃ X with ψ(g(f)) = f, via `infra_11_10_tb_return_iso`) and `infra_12_3_ret_transport` (children of X for f become children of C for g(f) by precomposing with ψ; INTERPRETATION: each child re-pieced by the exchanged pieces, Lemma 11.4, 4360).
* `infra_12_3_ret_transport` proved: ψ-images of C's pieces are a witnessing partition of X (`imageWitnessEmb`); each child re-pieced by `infra_11_10_tb_exchange`; child arrows precomposed with ψ; ψ(g(f)) = f keeps tests, identification and opposite comparisons. Statement completed with `C.UniformAt µ` (REPAIR OF STUB DECOMPOSITION; available at its use in `infra_12_3_up_return`, needed for rank µ off Q).
* `infra_12_3_ret_iso` proved: X, C realized as G_L objects (`Gb.realize`, inverse by `GeometricArrow.exists_inverse`); g induces a scheme arrow (`Gb.arrow_exists`); `infra_11_10_tb_return_iso` (bounded-tuple homogeneity, 4708 "equality of bounded diagrams in the working scheme is implemented by an isomorphism") fixes the occurrences of f at the top vertex; read back as a pointed vertex-bijective map C → X. With this (c) `infra_12_3_up_return` is sorry-free.
* Split `infra_12_3_up_plus` (REPAIR OF STUB DECOMPOSITION, Dec 15): assembly proved from `infra_12_3_plus_family` (the plus boundary map ∂Y⁺ ≃ ∂R' extending b, by induction over faces in increasing cardinality) and its single-face step `infra_12_3_plus_face` (restrict both steps to the axes of s, glue to |s|+1 axes, lift by the induction hypothesis); minus map = plus map ∘ identification (4714). Restated (REPAIR OF STUB DECOMPOSITION): the branch world C is asked to be uniform at µ (4702 "All these objects have level µ"), needed to restrict and glue; `infra_12_3_up_tree`'s `hplus` hypothesis and the call in `infra_12_3_act_upper` restated to match (the tree's worlds are uniform).

### Handoff (Dec 15, after 0c3f5d7b)

Done this session (from a75272a1): split `infra_12_3_up_failing` cb1c3921 (assembly proved) and proved all its pieces (`fail_minus` 92bc53bd, `fail_image_witness` 8582538e, `fail_reindex` 4e39e617, `fail_plus` ae79677c, `fail_lists` 9def42f8), so (b) is sorry-free; restated and split `infra_12_3_up_return` 61992076 (takes W, hpack, Gb and µ ∈ W.eligible), proved `ret_transport` 69966e17 and `ret_iso` b6994d97, so (c) is sorry-free; split `infra_12_3_up_plus` 0c3f5d7b (assembly proved; C uniform added to (d) and to the tree's `hplus`).

Open leaves (8 sorry: 5 open, 3 blocked), in paper order:
* `infra_12_3_plus_face` (d1, 4714) — frontier. Plan (split first, it is coarse): with k = |s| < m and ι := s.orderEmbOfFin rfl : Fin k ↪o Fin m,
  (i) restriction of a pointed uniform step of shape Q to the axes ι: `GeometricSystem.restrictAxes` (vertices definitional, `X.vertex (s.map ι)`), `IsPointed.restrictAxes` (needs λ₀ ≤ |vertex|), the restricted arrow (onVertex t := i.onVertex (t.map ι)) is a step of shape `restrictFamily ι Q` (complementary piece at t = the one at t.map ι); `Admissible k (restrictFamily ι L)` is part of `Lemma115Restrict` (Results);
  (ii) glue each restricted step by `Lemma115Glue` (Results, via `infra_11_5_glue_system`) with C = complementary pieces (sizes µ on Q', ∅ off Q') into (k+1)-axis systems Z (from C|ι → Y|ι) and Z' (from R|ι → R'|ι), with isos a, b of the layers;
  (iii) boundary prescription Z ⇢ Z': on castUp t: a' ∘ b_{t.map ι} ∘ a⁻¹; on withLast t (t ≠ univ): b' ∘ β_{t.map ι} ∘ b⁻¹ (t.map ι ⊊ s); comm from b.comm, β coherence and the extension hypothesis (layerMap relation of Glue); pointed from copies;
  (iv) lift by the hypothesis at k+1 ≤ m axes (`ExactBoundaryLiftingAt`), read off βs := b'⁻¹ ∘ e_{withLast univ} ∘ b at univ.map ι = s (equal, not definitionally: move along Y.le of the equality, never rfl on casts).
* `infra_12_3_plus_family` (d2, blocked on d1): prove ∀ n, ∃ coherent family on faces of card ≤ n (s ≠ univ) by induction on n using d1 at each face of card n+1 (faces of equal card do not interact); n = m gives the PrescribedBoundaryIso.
* `infra_12_3_up_separate` (g, 4718–4720) and `infra_12_3_up_tree` (4698–4716): plans unchanged from the previous handoff (tree's `hplus` now also takes `C.UniformAt µ`).
* Then `infra_12_2_succ_active` (split along 4768–4786), `infra_12_5_raw`, `infra_12_6_above` (blocked), `infra_14_3_step` (blocked, 5254–5266).
Board at 0c3f5d7b: 8 sorry, 1892 done, 5 open, 3 blocked, 35 provisional, 0 problems.

### Session log (Dec 15, from 6fb62d49)

* Split `infra_12_3_plus_face` (REPAIR OF STUB DECOMPOSITION, Dec 15): assembly proved from `infra_12_3_pf_restrict` (restriction of a pointed uniform step of shape Q to the axes ι = s.orderEmbOfFin of s is a step of shape restrictFamily ι Q), `infra_12_3_pf_glue` (Lemma 11.5 glue to |s|+1 axes, aec.tex 4372), `infra_12_3_pf_boundary` (prescription a₂∘α∘a₁⁻¹ on castUp t, b₂∘β∘b₁⁻¹ on withLast t, t ≠ univ) and `infra_12_3_pf_readoff` (b₂⁻¹∘e∘b₁ at withLast univ); lift by the hypothesis at |s|+1 ≤ m axes; the upper vertex univ.map ι = s is identified along the system's own inclusions (new helper `GeometricSystem.leEquiv`, Section12/FaceTransport.lean), never a cast. Threshold set: eligibleTail univ λ₀. No hypothesis beyond the face lemma's own; quote aec.tex 4714 "Consider the restriction of the plus step to the axes s ∪ {k} … the induction hypothesis lifts this boundary prescription onto its upper vertex."
* `infra_12_3_pf_restrict` proved: the restricted arrow is vertexwise the old one (restrictAxes vertices, pieces and independence are the old ones at t.map ι), so pointedness and the complementary ranks carry over; restrictFamily ι Q is upward closed in restrictFamily ι L.
* `infra_12_3_pf_glue` proved: `infra_11_5_glue_system` and `infra_11_5_glue_pointed` with the complementary pieces of the step (a piece extension; sizes µ on Q, empty off Q by the step's shape); the upper copies follow from the arrow relation b∘f = layerMap∘a and copy_comm.
* `infra_12_3_pf_readoff` proved: βt := b₂⁻¹ ∘ e_{withLast univ} ∘ b₁; copies by he, the arrow relation via castUp univ ⊆ withLast univ and hcast, the β extension via withLast_mono and hwith.
* `infra_12_3_pf_boundary` proved: the prescription is defined by cases on whether the last axis is in the face (u = castUp (toOld u) or withLast (toOld u), transported by leEquiv); its values on castUp t and withLast t are computed through ha/hb (no casts); commutation by the three possible face inclusions (withLast ⊄ castUp), using the layer relation b∘f = le∘a, hαc, hβc and hβα; copies by hpa/hpb. With it `infra_12_3_plus_face` is sorry-free.
* `infra_12_3_plus_family` proved: by induction on n, a coherent pointed family on the proper faces of card < n extending b along the two steps; at stage n+1 the faces of card n get the single-face lift (`infra_12_3_plus_face`, Classical.choose) over the earlier maps; faces of equal card t ⊆ t' coincide (aec.tex 4714 "Process all proper subsets s ⊊ a in increasing cardinality"); n = m+1 gives the PrescribedBoundaryIso.
* Split `infra_12_3_up_separate` (g) (REPAIR OF STUB DECOMPOSITION, Dec 15): assembly proved from `sep_count`, `sep_params`, `sep_first`, `sep_transfer`, `sep_bridge`, `sep_node_arrow`. U presents R_ϵ (Gb.realize); leaves are functions on ϵ.ToType (2^ϵ of them); A is the set of top occurrences of the reference images of the splitting tests (at most χ); at the first splitting node the two leaves' lists, carried to the top of U by φ ∘ j_η ∘ incC, keep the opposite comparison (Splits) and have the same A-part (test_same, b_comm); a working-scheme diagram equality would give a strong self-embedding of the top matching them (diagram_iso), contradicting SD.of_strong. INTERPRETATION (as in the file note): orbits over A are working-scheme diagrams with the parameter list A.
* `infra_12_3_sep_count` proved: #(ϵ.ToType → Bool) = 2^#ϵ.ToType = 2^ε (mk_arrow, mk_toType, card_ord).
* `infra_12_3_sep_first` proved: the least index of Iio ϵ where the leaves differ (well-founded), below which they agree.
* `infra_12_3_sep_transfer` proved: SD.of_strong along both maps, then symm and trans; the size bound of N from injectivity of g₀.
* `infra_12_3_sep_node_arrow` proved: after substituting the node (κ is a variable), g is the branch inclusion at the top; copyF_inc, the inclusion's commutation, the leaf isomorphism's commutation and extension of b_η, and b_comm.
* `infra_12_3_sep_params` proved: each node of length i < ϵ carries at most 2^|i|·|β| ≤ χ·χ = χ tests (sc.short, |β| ≤ σ < χ); ϵ ≤ χ nodes levels give ε·χ ≤ χ (mk_sigma, sum_const').
* `infra_12_3_sep_bridge` proved: diagram_iso gives a structural isomorphism d of U matching the occurrence lists; structural isomorphisms are permitted, so permitted_iff gives a pointed system map φ agreeing with d on the faces; at the vertex presenting the top, the face cast is moved along a variable equality (subst), and castCarrier is injective. With it `infra_12_3_up_separate` is sorry-free.

### Handoff (Dec 15, after 289beef2)

Done this session (from 6fb62d49): split `infra_12_3_plus_face` 9e5ad727 (assembly proved; new helper `GeometricSystem.leEquiv`, Section12/FaceTransport.lean) and proved `pf_restrict` 66a7f81a, `pf_glue` e5dbde96, `pf_readoff` f981dd45, `pf_boundary` 198a98a4 (so (d1) is sorry-free); proved `infra_12_3_plus_family` 1d871088 (so (d) `up_plus` is sorry-free); split `infra_12_3_up_separate` ea52fc77 (assembly proved) and proved `sep_count` 990c6437, `sep_first` 012ad5c9, `sep_transfer` c953afc9, `sep_node_arrow` 75450d2c, `sep_params` b8bc3351, `sep_bridge` 289beef2 (so (g) is sorry-free). No paper-result statement changed; no departure from the English proof.

Open leaves (5 sorry: 3 open, 2 blocked), in paper order:
* `infra_12_3_up_tree` (4698–4716) — frontier, the last sorry under Lemma 12.3; NOT yet split (it is coarse). It is a transfinite construction of a whole `BranchTree` of height ϵ. Ingredients: reference step at i = minus child of `hret` over R_i (arrow X → R_i = incR from the root, transported along `R_root` by congrArg, never rfl on casts); children of C_η = `hret` over C_η with g = incC from the root; boundary maps onto R_{i+1} = `hplus` (worlds are uniform); limits = `hlim` over Iio ℓ reindexed by ℓ.ToType (Ordinal.ToType.mk), limit boundary maps = unions (well defined by b_comm and injectivity, onto by the cover clause). Suggested split: (t0) a definition `BranchTree.Coherent` (incC/incR compose and are the identity at i = j), needed for the chain-union hypotheses; (t1) successor: a coherent tree of height i that splits extends to height succ i agreeing below i; (t2) limit: a compatible family of coherent trees of heights < ℓ has a union tree of height ℓ; (t3) the recursion (Ordinal.limitRecOn on a Σ-type of histories, or a single global recursion on stage data), with "agreeing below i" phrased by restriction maps BranchTree ϵ → BranchTree i for i ≤ ϵ (restrict every field along hij.trans); (t4) assembly. The main design risk is dependent equality between the restricted tree and the earlier stage; state agreement as existence of pointed vertexwise isomorphisms commuting with everything rather than equality of systems.
* Then `infra_12_2_succ_active` (split along 4768–4786; it should now reuse the Lemma 12.3 machinery), `infra_12_5_raw`, `infra_12_6_above` (blocked), `infra_14_3_step` (blocked, 5254–5266).
Board at 289beef2: 5 sorry, 1906 done, 3 open, 2 blocked, 34 provisional, 0 problems.


### Session log (Dec 15, from a8ae36af)

* Split `infra_12_3_up_tree` (REPAIR OF STUB DECOMPOSITION; assembly proved): (t0) definitions in Section12/StrictTree.lean — `StrictTree` (a coherent stage of strict height ℓ: levels i < ℓ, inclusions with identity and composition laws, the invariant (14), reference steps, tests and splitting at successor levels below ℓ, and the root X⁻ with its given pointing PX), `StrictTree.restrict` (restriction composes by rfl), `StrictTree.Agrees` (equality after restriction), `StrictTree.TopData` (a new top level), `nodeCast`; stubs `infra_12_3_tree_out` (t4, strict height succ ϵ → BranchTree ϵ), `infra_12_3_tree_root`, `infra_12_3_tree_extend` (adding a top level), `infra_12_3_tree_succ` (t1), `infra_12_3_tree_limit` (t2), `infra_12_3_tree_union` (chains of stages), `infra_12_3_tree_zorn` (t3, the recursion by Zorn on stages of heights in [1, succ ϵ]). Quotes: aec.tex 4698, 4706, 4710, 4714, 4716. Design: strict heights so that the union of a chain needs no top-level case split; agreement as equality after restriction so that union levels are taken from any longer member (substituting the restriction). The root pointing is part of the stage because the return transport hret is stated over PX. No paper-result statement changed.
* Proved `infra_12_3_tree_out`: bounds i ≤ ϵ read as i < succ ϵ (Order.lt_succ_of_le), field by field.
* Proved `infra_12_3_tree_root`: the constant stage at X⁻ (identity arrows, PX, f, the identity boundary map `PrescribedBoundaryIso.refl`, new helper in that file; no successor level below 1).
* Proved `infra_12_3_tree_zorn` (from root, union, extend, succ, limit): exists_maximal_of_chains_bounded on stages of strict height in [1, succ ϵ]; the empty chain is bounded by the root, a nonempty one by its union cut to height ≤ succ ϵ; a maximal stage of height ℓ ≤ ϵ extends (Ordinal.zero_or_succ_or_isSuccLimit), so the maximal height is succ ϵ.
* Proved `infra_12_3_tree_union`: if the supremum height is attained the top member bounds the chain; otherwise level i of the union is level i of a chosen member of height > i, and the inclusions are cast along the agreement of members (eC/eR); every coherence clause and the agreement with each member reduce, by substituting restrictions of a common upper member, to that member's own clause. New helper `StrictTree.ext_pt` (pointwise extensionality) in StrictTree.lean.
* Proved `infra_12_3_tree_extend`: each level below succ ℓ is classified as `PSum (i < ℓ) (i = ℓ)` (`topCase`), and every field of the extended stage is a match on these classes (helpers extC, extR, extPC, extPR, extIncC, extIncR, extCopy, extB, extTF, extTest in that file), so each clause and the restriction equality are a case split closed by the clause of the stage, of the top data, or by the identity at the top; no casts.
* Split `infra_12_3_tree_succ` (REPAIR OF STUB DECOMPOSITION; assembly proved): stubs `infra_12_3_tree_succ_ref` (aec.tex 4706) and `infra_12_3_tree_succ_children` (4710). The assembly composes the stage's inclusions with the reference step and with the children's steps, takes the boundary maps from `hplus` (4714), and transports the children's tests and opposite comparisons along the node identity ((η⌢c)↾i, (η⌢c)(i)) = (η, c) by congrArg (helpers `GeometricArrow.ext_onVertex'`, `GeometricArrow.IsPointed.compArrow'` in that file).
* Proved `infra_12_3_tree_succ_ref`: the root arrow X = R_0 → R_i (the stage's inclusion read along R_root/PR_root), the return transport over R_i, its minus child.
* Proved `infra_12_3_tree_succ_children`: the root arrow X = C_∅ → C_η carries f to f_η (copyF_root, copyF_inc), so the return transport over C_η gives children for f_η. `infra_12_3_tree_succ` is now sorry-free.

### Handoff (Dec 15, after b5f7ffd5)

Done this session (from a8ae36af): split `infra_12_3_up_tree` c28688d8 (assembly proved; t0 definitions in Section12/StrictTree.lean); proved `infra_12_3_tree_out` 99299685, `infra_12_3_tree_root` dc1934f6, `infra_12_3_tree_zorn` 9c489d05, `infra_12_3_tree_union` 47f31f5d (+ `StrictTree.ext_pt`), `infra_12_3_tree_extend` f8db39a1; split `infra_12_3_tree_succ` f86ee983 (assembly proved) and proved `infra_12_3_tree_succ_ref` 38b63bea, `infra_12_3_tree_succ_children` b5f7ffd5 (so t1 is sorry-free). No paper-result statement changed; no departure from the English proof.

Open leaves (5 sorry: 3 open, 2 blocked), in paper order:
* `infra_12_3_tree_limit` (4716) — frontier, the LAST sorry under Lemma 12.3; not yet split. Plan: split off (t2a) `infra_12_3_tree_limit_bunion`, a general lemma: for a well-ordered index I (Type u, linear, nonempty), systems U, V with families gC k : GeometricArrow (Z k) U, gR k : GeometricArrow (W k) V (compatible with coherent inclusions incZ, incW, and covering: every vertex element is some gC k x / gR k y) and boundary isos b k : PrescribedBoundaryIso (Z k) (W k) with b_comm, there is b : PrescribedBoundaryIso U V with b.onFace s hs (gC k x) = gR k ((b k).onFace s hs x). Construction: send y = gC k x to gR k (b_k x) (well defined by injectivity + b_comm; inverse from b_k⁻¹ the same way); function/relation symbols via a common index for a finite tuple (I linear); strongness via the isomorphism lemma used in Section11/infra_11_5_glue_pointed.lean line 98 (`strong_of_equiv K e hM`); comm from the arrows' comm. The assembly then: index I = ℓ.ToType (NOT Set.Iio ℓ, which lives in Type (u+1)), via `Ordinal.ToType.mk : Iio ℓ ≃o ℓ.ToType`, #ℓ.ToType = ℓ.card < μ, nonempty since ℓ is a limit (≠ 0); per branch η the chain k ↦ T.C k _ (branchRestrict _ η) with T.incC (coherent by incC_refl/incC_comp), hlim gives U_η; the reference chain likewise gives U_R; top.incC hi η := g (ToType.mk ⟨i, hi⟩) (domain matches T.C i hi (branchRestrict hi.le η) up to the order iso round trip — use the simp lemmas for ToType.mk/symm and congrArg, never rfl on casts); copyF η a := g_0 (T.copyF 0 _ _ a) with copyF_inc from copyF_inc + the compatibility clause; b from bunion, b_pointed from pointed g's; R_step/testFace/test/test_same/splits are vacuous (`hℓ.succ_ne k h`).
* Then `infra_12_2_succ_active` (split along 4768–4786; reuse Lemma 12.3), `infra_12_5_raw`, `infra_12_6_above` (blocked), `infra_14_3_step` (blocked, 5254–5266).
Board at b5f7ffd5: 5 sorry, 1913 done, 3 open, 2 blocked, 36 provisional, 0 problems.
