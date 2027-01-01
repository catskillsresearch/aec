# Deviations and Terminology Alignment Ledger

This ledger tracks every change in the `grossberg-language` branch of `catskillsresearch/aec` that moves away from the terminology, notation, or identifier conventions of the source preprint — *Eventual categoricity for abstract elementary classes* (OpenAI, September 24, 2026) — toward the standard conventions of the abstract elementary classes (AEC) literature (Shelah, Baldwin, Grossberg, Grossberg–VanDieren, Boney, and Vasey).

It also records every construct where a standard AEC notion is **close but not mathematically identical** to the preprint's construct, and where we therefore **kept the preprint's notion** rather than forcing a false identification, as well as preprint-specific constructs with **no standard AEC counterpart**.

Every change in this branch preserves the exact mathematical content of Theorems 1.2 and 1.3. Both theorems remain verified by Lean's kernel, `nanoda`, and `con-ron` using only the three standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

---

## Summary Counts

- **Part I — Adopted terminology alignments (exact mathematical identity):** 19 Lean declaration renames and 10 Lean file renames across 372 Lean files (6,373 textual replacements), plus docstring updates across core modules and `AECAudit`.
- **Part II — Standard AEC terms already matching the preprint (documented and aligned in prose):** 7 core notions.
- **Part III — Close-but-distinct notions (flagged; preprint's notion retained to avoid false identification):** 9 constructs.
- **Part IV — Preprint-specific constructs with no standard AEC counterpart (retained with descriptive names):** 8 construct families.

---

## Part I. Adopted Terminology Alignments (Exact Mathematical Identity)

Each entry below records an exact mathematical identity where replacing the preprint's or earlier formalization's ad hoc name with the standard AEC term is a **pure renaming** (definitional identity in Lean's type theory).

| # | Preprint Term & Location | Standard AEC Replacement & Literature Source | Affected Lean Declarations & Files | Correctness Preservation |
|---|---|---|---|---|
| 1 | Language `τ` (§1.1, Def. 1.1) | **Vocabulary** `τ(K)` — Shelah (Sh 88, *Classification Theory for AECs*), Grossberg (*Classification Theory for AECs*), Baldwin (*Categoricity*, Ch. 4). Distinguishes a first-order signature/vocabulary from an infinitary language `L_{∞,ω}(τ)`. | `AEC.Tau` → `AEC.Vocabulary`; `AEC/Section1/Language.lean` → `AEC/Section1/Vocabulary.lean`; `Challenge.lean` | Pure renaming (definitional identity `abbrev Vocabulary := FirstOrder.Language.{u, u}`). |
| 2 | Löwenheim–Skolem bound `ℓ` (§1.1, Def. 1.1) | **Löwenheim–Skolem–Tarski (LST) bound** — Grossberg, Baldwin (Ch. 4), Vasey. | `AEC.isLSBound` → `AEC.HasLSTBound`; `AEC.isLSBound_ls` → `AEC.hasLSTBound_lsNumber`; `Challenge.lean` | Pure renaming (identical `Prop` definition). |
| 3 | Löwenheim–Skolem number `LS(K)` (§1.1, Def. 1.1) | **Löwenheim–Skolem–Tarski number** `LS(K)` / `LST(K)` — Shelah, Grossberg, Baldwin. | `AEC.ls` → `AEC.lsNumber` | Pure renaming (identical `sInf` definition). |
| 4 | Arbitrarily large models (§1.1, §2.2) | **Has arbitrarily large models** — Grossberg, Baldwin (Ch. 5). | `AEC.ArbitrarilyLarge` → `AEC.HasArbitrarilyLargeModels`; `AEC/Section1/ArbitrarilyLarge.lean` → `AEC/Section1/ArbitrarilyLargeModels.lean` | Pure renaming (identical `class` definition). |
| 5 | Categorical on a tail of the cardinals (§1.1, Thm. 1.3) | **Eventually categorical** — Shelah (Sh 394, N.4.2), Grossberg (Conj. 1.1), Baldwin (Ch. 1), Vasey. | `AEC.CategoricalOnTail` → `AEC.EventuallyCategorical`; `AEC/Section1/CategoricalTail.lean` → `AEC/Section1/EventuallyCategorical.lean`; `Challenge.lean` | Pure renaming (identical `class` definition). |
| 6 | Categorical in unboundedly many cardinals (§1.1, Thm. 1.3) | **Categorical in unboundedly many cardinals** — Shelah, Grossberg. | `AEC.CategoricalUnbounded` → `AEC.CategoricalInUnboundedlyMany`; `AEC/Section1/UnboundedCategoricity.lean` → `AEC/Section1/CategoricalInUnboundedlyMany.lean`; `Challenge.lean` | Pure renaming (identical `class` definition). |
| 7 | Uniform threshold `μ` (§1.1, Thm. 1.2) | **Uniform eventual categoricity threshold** (Shelah's Eventual Categoricity Conjecture threshold `μ(λ)`) — Shelah (N.4.2), Grossberg (Conj. 1.1), Baldwin (Ch. 1). | `AEC.IsUniformThreshold` → `AEC.IsEventualCategoricityThreshold`; `AEC/Section1/UniformThreshold.lean` → `AEC/Section1/EventualCategoricityThreshold.lean`; `Challenge.lean` | Pure renaming (identical `class` definition). |
| 8 | Theorem 1.2 (§1.1) | **Uniform eventual categoricity theorem** (Shelah's Eventual Categoricity Conjecture, uniform form) — Shelah, Grossberg. | `AEC.theorem_1_2` → `AEC.shelah_eventual_categoricity_uniform`; `Challenge.lean`; `comparator.json`; `AEC/Section1/Results.lean` | Pure renaming; unchanged statement verified by Lean, `nanoda`, and `con-ron` with only `[propext, Classical.choice, Quot.sound]`. |
| 9 | Theorem 1.3 (§1.1) | **Qualitative eventual categoricity theorem** — Shelah, Grossberg. | `AEC.theorem_1_3` → `AEC.eventually_categorical_of_unbounded`; `Challenge.lean`; `comparator.json`; `AEC/Section1/Results.lean` | Pure renaming; unchanged statement verified by Lean, `nanoda`, and `con-ron` with only `[propext, Classical.choice, Quot.sound]`. |
| 10 | Order presentation `E` (§2.2, Thm. 2.6) | **Ehrenfeucht–Mostowski (EM) blueprint** `Φ ∈ Υ[K]` — Shelah (Sh 88, Sh 394), Grossberg (*Classification Theory for AECs*, Ch. 4), Baldwin (*Categoricity*, Ch. 6). | `AEC.OrderPresentation` → `AEC.EMBlueprint`; `AEC/Section2/OrderPresentation.lean` → `AEC/Section2/EMBlueprint.lean`; `AECAudit/EqPattern.lean` | Pure renaming (identical `structure` with functoriality on linear orders, finite-arity labeled terms, order-indiscernibility `pattern_determines`, and natural skeleton). |
| 11 | Support term (§2.2) | **Ehrenfeucht–Mostowski (EM) term** — Shelah, Grossberg, Baldwin (Ch. 6). | `AEC.SupportTerm` → `AEC.EMTerm`; `AEC/Section2/SupportTerm.lean` → `AEC/Section2/EMTerm.lean` | Pure renaming (identical `structure`). |
| 12 | Bounded categoricity spectrum (§2) | **Bounded categoricity spectrum** — Shelah, Grossberg, Baldwin. | `AEC.SpectrumBounded` → `AEC.HasBoundedCategoricitySpectrum` | Pure renaming (identical `class`). |
| 13 | Same automorphism orbit (§3.3) | **Same automorphism orbit** (orbital type over `∅` inside a single model `M`, i.e. `ga-tp(a/∅; M) = ga-tp(b/∅; M)` via `Aut(M)`) — Grossberg. | `AEC.SameAutOrbit` → `AEC.SameAutomorphismOrbit` | Pure renaming (identical `def`). |
| 14 | Stable diagram (§4.1, Prop. 4.2) | **Stabilized (level-invariant) type-diagram system** — disambiguated from **Galois `λ`-stability** (`|gS(M)| ≤ λ`) in Shelah, Grossberg–VanDieren, Baldwin, and Vasey, where "stable" means bounded number of Galois types rather than level-stabilized canonical diagrams. | `AEC.StableDiagram` → `AEC.StabilizedTypeDiagram`; `AEC/Section4/StableDiagram.lean` → `AEC/Section4/StabilizedTypeDiagram.lean`; `AECAudit/EqPattern.lean` | Pure renaming (identical `structure`; eliminates false-friend collision with Galois stability). |
| 15 | Actual type `tp(v/A)` / tuple over a base (§6.1) | **Galois (orbital) type representative** `ga-tp(v/M; N)` prior to quotienting by orbital equivalence — Grossberg (*Classification Theory for AECs*, Def. 2.5), Grossberg–VanDieren (2006), Baldwin (Ch. 8). | `AEC.TupleOver` → `AEC.GaloisTypeRep`; `AEC/Section6/TupleOver.lean` → `AEC/Section6/GaloisTypeRep.lean` | Pure renaming (identical `structure`; generalizes single-model triples `(a, M, N)` to working-scheme objects). |
| 16 | Same-level chain (§6) | **`≤_K`-increasing chain at level `μ`** (chain in `K_μ`) — Grossberg, Baldwin. | `AEC.SameLevelChain` → `AEC.LevelKChain` | Pure renaming (identical `structure`). |
| 17 | `λ₀`-type (§10.1, Prop. 10.2) | **Nonalgebraic singleton Galois type** in `gS^{na}(A)` for `A ∈ K_{λ₀}` — Grossberg, Baldwin (Ch. 8, Ch. 15), Shelah (Sh 394). | `AEC.LamType` → `AEC.SingletonGaloisType` | Pure renaming (identical `structure`: a `K`-extension `g : A →_K N` with `N ∈ K_{λ₀}` and `c ∈ |N| \ g[|A|]`). |
| 18 | Chosen minimal type / minimal data (§10.1, Prop. 10.2 & Def. 10.3) | **Minimal Galois type package** `(M₀, p₀)` with `M₀ ∈ K_{λ₀}` and `p₀ ∈ gS^{na}(M₀)` having a unique nonalgebraic extension to every `N ∈ K_{λ₀}` with `M₀ ≤_K N` — Shelah (Sh 394), Baldwin (Ch. 15), Zilber (quasiminimal types). | `AEC.MinimalData` → `AEC.MinimalTypeData`; `AEC/Section10/MinimalData.lean` → `AEC/Section10/MinimalTypeData.lean`; `AECAudit/AllSetsMinimal.lean`; `AECAudit/NoPairs.lean` | Pure renaming (identical `structure`). |
| 19 | Docstring & prose terminology across Section 1 and `AECAudit` | Standard AEC terms: `K = (K, ≤_K)`, `K`-embedding, Coherence axiom, Tarski–Vaught chain axioms, LST axiom, Ehrenfeucht–Mostowski blueprint, minimal Galois type package. | Module headers and docstrings in `AEC/Section1/`, `AEC/Section2/`, `AEC/Section4/`, `AEC/Section6/`, `AEC/Section10/`, `AECAudit/` | Prose/documentation only; no change to any Lean term or proof. |

---

## Part II. Standard AEC Notions Already Matching the Preprint

These notions already use standard AEC names in both the preprint and the Lean formalization; their names are preserved and their literature provenance is recorded in the glossary.

| Preprint / Lean Term | Standard AEC Literature Notion | Literature Source |
|---|---|---|
| `AbstractElementaryClass` (`K = (K, ≤_K)`) | Abstract elementary class (AEC) | Shelah (Sh 88), Grossberg, Baldwin (Ch. 4) |
| `K.Strong f` | Strong embedding / `K`-embedding (`f : M →_K N`) | Baldwin (*Categoricity*, Ch. 4), Grossberg, Vasey |
| `K.coherence` | Coherence axiom | Grossberg (Axiom 4), Baldwin (Ch. 4) |
| `K.chain_union`, `K.chain_upper` | Tarski–Vaught chain axioms | Grossberg (Axiom 5), Baldwin (Ch. 4) |
| `Categorical K κ` | `κ`-categoricity (categoricity in `κ`) | Shelah, Grossberg, Baldwin |
| `SameGaloisType` | Equality of Galois (orbital) types `ga-tp(a/M; N₁) = ga-tp(b/M; N₂)` via amalgamation | Grossberg–VanDieren (2006), Baldwin (Ch. 8) |
| `FiniteIndependent` (§10) | Finite pregeometry independence in the realization set `P(M)` of a minimal type | Baldwin (Ch. 15), Zilber |

---

## Part III. Close-but-Distinct Notions (Flagged; Preprint's Notion Retained)

In each case below, the AEC literature contains a well-known concept that plays an analogous strategic role, **but the mathematical definition is not identical** to the preprint's construct. To avoid any false identification, we **kept the preprint's definition and name** and record the exact mathematical difference here.

| # | Preprint Construct & Location | Closest Standard AEC Notion | Why They Are NOT Identical (Preprint Notion Retained) |
|---|---|---|---|
| 1 | `SmallCode` / `SmallModel` / `SmallPair` (§2, Prop. 2.3) | **Shelah's Presentation Theorem** (`PC(T₁, Γ)` via Skolemization and omitting types, Shelah Sh 88 / Baldwin Ch. 4) | Proposition 2.3 does not pass to a first-order theory omitting types; it directly codes isomorphism types of `K_{≤λ}` and strong pairs as subsets of `λ` to deduce the uniform threshold (Thm. 1.2) from the qualitative theorem (Thm. 1.3). Kept `SmallCode`, `SmallModel`, `SmallPair`. |
| 2 | `WorkingScheme` (§5.1, Def. 5.2) | **Shelah's good `λ`-frame** (Shelah Sh 600, Vasey) or **`μ`-AEC** (Boney–Grossberg–Lieberman–Rosický–Vasey) | A `WorkingScheme` has no primitive nonforking relation, operates across a proper class of eligible cardinals `S` rather than a single cardinal `λ`, and its objects are finite diagrams (`SystemObject`) equipped with a level-invariant `DiagramEq`. Kept `WorkingScheme`. |
| 3 | Level-restricted amalgamation in a `WorkingScheme` (§6.1, Prop. 6.3) | **Amalgamation Property (AP), Joint Embedding Property (JEP), No Maximal Models (NMM)** (Grossberg, Baldwin Ch. 4) | The preprint never assumes AP, JEP, or NMM globally on `K`; instead it proves amalgamation and placement at sufficiently closed eligible levels of a `WorkingScheme` from categoricity and `EMBlueprint` stability. Kept as level-scoped theorems rather than global AP/JEP/NMM typeclasses. |
| 4 | `ApproximationSequence` & stationary free extension (§6.2, Def. 6.8, Thm. 6.10) | **Morley sequences / `μ`-splitting chains / nonforking extensions** (Grossberg–VanDieren 2006, Shelah Sh 394, Vasey) | Defined via padded order presentations and diagram approximations in a `WorkingScheme`, rather than `μ`-splitting or an axiomatic independence relation. Kept `ApproximationSequence`. |
| 5 | Type recovery & forgetting components (§9.1, Prop. 9.1, Cor. 9.2) | **Tameness and type-shortness** (Grossberg–VanDieren 2006, Boney 2014) | Plays a locality-of-types role analogous to `<`-tameness / type-shortness, but acts on finite diagram components (`SchemeProjection`) inside a `WorkingScheme` rather than asserting that distinct Galois types over `M` differ over a small `N ≤_K M`. Kept preprint's formulation. |
| 6 | Relative isolation & primeness (§7.1–7.2, Defs. 7.1, 7.4, Prop. 7.5) | **Shelah's `F^a`-isolation / `λ`-primeness** and **`(λ, α)`-limit models** (Shelah Sh 394, Grossberg–VanDieren, Baldwin Ch. 10) | Defined via `IsProductTied` and witnessing chains inside a `WorkingScheme` rather than universal extensions and `(λ, α)`-limit models. Kept `IsProductTied`, `TiedListWitnessingChain`, and Section 7's primeness definitions. |
| 7 | `OrbitNaming` (§3.3) | **Galois `λ`-stability** (`|gS(M)| ≤ λ`, Grossberg, Baldwin Ch. 10) | Bounds automorphism orbits of `θ`-tuples in categorical cardinals via cut-occupancy `OrbitRecord`s in EM models, rather than counting Galois types over a model `M ∈ K_λ`. Kept `OrbitNaming` and `OrbitRecord`. |
| 8 | `GeometricSystem` & `GeometricArrow` (§11.1, Def. 11.1) | **Shelah's good `λ`-systems / `n`-amalgamation / excellence** (Shelah Sh 87a, Sh 600, Zilber, Vasey) | Indexed by subsets of `Fin n` with piece partitions, piece ranks, and pregeometry independence derived from `MinimalTypeData`; shares the higher-dimensional amalgamation strategy of excellence but has a different axiomatization. Kept `GeometricSystem` and `GeometricArrow`. |
| 9 | `PrescribedBoundaryIso` (§12, Def. 12.1) & `CardinalAssignment` (§14, Def. 14.1) | **Uniqueness of `n`-amalgams / prime models over independent `n`-systems** (Shelah Sh 87a, Baldwin) | Specifically tailored to lifting isomorphisms from the boundary `𝒫(n) \ {n}` of a `GeometricSystem` to the top vertex and transferring categoricity upward across cardinal assignments. Kept `PrescribedBoundaryIso` and `CardinalAssignment`. |

---

## Part IV. Preprint-Specific Constructs with No Standard AEC Counterpart

These combinatorial and organizational constructs are specific to the September 2026 preprint's proof architecture and have no standard counterpart in the AEC literature. Their descriptive names are preserved.

1. **Cut-occupancy & orbit-record machinery (§3):** `OrbitRecord`, `CanonicalRecord`, `FlatRecord`, `Profile`, `SoftCarrier`, `SoftCopy`, `Cut.IsBalanced`, `Cut.IsInteriorNonprincipal`.
2. **Block-interchange & compact placement machinery (§4):** `BlockRegions`, `Interchange`, `Placement`, `FrozenData`, `Layout`, `CLayout`, `RelFingerprint`, `RelCode`.
3. **Padded orders & term templates (§5):** `IsPadded`, `Stage`, `PadIndex`, `OrderPattern`, `TermTemplate`, `SystemShape`, `SystemObject`, `SystemArrow`.
4. **Approximate retractions & off-hit copy interchange (§6):** `ApproximateRetraction`, `CopyInterchange`, `ChartSupport`, `StripTower`.
5. **Marked-pair schemes & stationary prescriptions (§8):** `MarkedPair`, `MarkedPairScheme`, `StationaryPrescription`, `DistinguishedData`.
6. **Cube schemes & iterated increments (§9):** `CubeScheme`, `CubeChain`, `IteratedIncrement`, `IncrementAtlas`, `AxisDeletion`, `DeletionSquare`, `SchemeProjection`.
7. **Named majority & named chains (§10):** `NamedChain.Seed`, `NamedChain.Descriptor`, `NamedMajority.Frame`, `PointedModel`, `PointedFaceSystem`.
8. **Tiled orders, GL pre-schemes, and branch trees (§11–12, §14):** `TiledOrders`, `TiledRecord`, `TiledPresentation`, `GLPreScheme`, `GLSchemeBase`, `StrictTree`, `BranchTree`, `LiftCube`, `LiftStage`.
