# Palomar registration: eventual categoricity

The two main theorems announced in Section 1, and proved at the
[conclusion of Section 14](AEC/Section14/text.md), are the only
[comparison targets](comparator.json):

| Declaration | Claim |
| --- | --- |
| `AEC.theorem_1_2` | Uniform eventual categoricity: for each infinite LS bound, one threshold works for every AEC with that bound. Categoricity anywhere at or above the threshold gives categoricity everywhere at or above it. |
| `AEC.theorem_1_3` | Qualitative eventual categoricity: an AEC categorical in unboundedly many cardinals is categorical on a tail. This includes existence, not just uniqueness, at each cardinal on the tail. |

The paper states Theorem 1.2 in [01-introduction.tex](source/openai-tex/build/sections/01-introduction.tex), lines 45–56, and Theorem 1.3 at lines 75–78.

## Files

- [Challenge.lean](Challenge.lean) (143 lines) is one self-contained file whose only imports are `Mathlib.ModelTheory.Basic` and `Mathlib.SetTheory.Ordinal.Basic`. It fixes the definitions used in the two statements: the language, bundled models and their cardinalities, ordinal chains and their unions, the AEC structure (Definition 1.1), LS bounds, categoricity, the uniform threshold, unbounded categoricity and categoricity on a tail. Each of these is a verbatim copy (docstrings aside) of the declaration in `AEC/Section1/`. The definitions are concrete, **not** fillable `definition_names`. Only the two theorem proofs are `sorry` in the Challenge.
- [Solution.lean](Solution.lean) imports [AEC/Section1/Results.lean](AEC/Section1/Results.lean), which supplies the real proofs under the same fully-qualified names, `AEC.theorem_1_2` and `AEC.theorem_1_3`. Theorem 14.5 supplies 1.3, and the route from 1.3 gives 1.2; neither is an additional registration target.
- [comparator.json](comparator.json): `theorem_names` = `AEC.theorem_1_2`, `AEC.theorem_1_3`; `definition_names` = `[]`; `permitted_axioms` = `propext`, `Classical.choice`, `Quot.sound`.
- [formalization.yaml](formalization.yaml): metadata and subject codes. The paper gives no MSC codes or keywords (`source/openai-tex/build/main.tex` has no `\subjclass` or `\keywords`), so the codes are proposed from the paper's subject: **03C48** (abstract elementary classes) and **03C35** (categoricity). arXiv class: math.LO.
- There is no `vendor/` directory; the development uses Mathlib only.

## Statement fidelity

The following entries record statement-level differences and explicit domain
restrictions in the Lean formalization:

| Result | Lean status relative to the paper |
| --- | --- |
| Theorem 9.3 | The [retained-object theorem](AEC/Section9/infra_9_3_retained.lean) proves the same-level object, face isomorphism and mark correspondences for every order-preserving choice of axes. Bounded diagram comparison, including mixed levels, is proved for each [elementary deletion](AEC/Section9/Infra_9_3_s0.lean); the object theorem does not state it for arbitrary composites. The [Section 9 proof note](AEC/Section9/text.md) distinguishes the isolating-fragment argument from the manuscript's approximation lists. |
| Lemma 9.5 and Theorem 9.6 | The explicit `IteratedIncrement` witness unpacks the paper's construction of `C_n`. The explicit `PreservesMarks` condition unpacks Definition 9.4, where boundary face maps are arrows in projected marked schemes. These are faithful encodings, not additional English hypotheses. |
| Lemma 9.7 and Theorem 9.8 | The same `C_n` witness and boundary-occurrence representation make the intended objects explicit. For Theorem 9.8, `PreservesMarks` is already part of the paper's boundary-isomorphism definition; Lean spells it out because `BoundaryMap` alone records only compatible strong face maps. |
| Proposition 10.6 | The named scheme represents exactly the strong pointed copies with one fixed full enumeration diagram (`PointedCopies.RealizesDiagram`). This restores the restriction already present in the English statement; the former unrestricted representation clause was too broad. The legacy `MinimalData.Delta` invariant, constructed as `True`, is not used as evidence of that full diagram. |
| Proposition 10.7 | Proved with no added hypothesis. The converse follows the paper: the copies and the test `Z` lie in a section of size λ₀, the Definition 7.10 witnessing chain is built for the points of the copies, and local character is applied to `tp(Z/A_θ)`. An earlier Lean statement also placed `Z` inside `A_θ`; that extra clause is removed. The final step uses symmetry, associativity and independence of choices of the product in Proposition 6.12 where the paper cites its base-change identity; the model-level product clauses of Definition 10.3 are connected to Section 6 free lifts by a proved bridge (`infra_10_7_free_point`). |
| Lemma 10.8 | Proved with no added hypothesis. The abstract prescription predicate of the earlier Lean statement, which could ignore the names, is replaced by the explicit majority rule `MajorityPrescribed` on queries of arity at most τ over a Lemma 6.9 approximation list; τ = g(ℵ₀) + LS(K) is part of the conclusion. Clause (1) now also asserts that every prescribed realization is nonalgebraic, and its uniqueness no longer assumes nonalgebraicity; the identifying maps are strong and land at `B`'s level. Clause (2)'s free lifting is stated as restriction along name-preserving maps together with query matching over the names. |

Earlier generic Lean formulations of Lemmas 9.5 and 9.7 and Theorem 9.8 used arbitrary `FaceFamily`s and are refuted by the repository's counterexamples; they were not faithful encodings of the paper's `C_n`. The former Theorem 9.6 formulation also omitted whole-cube arrow permission and admitted the degenerate completion `K* = K`; it has been replaced. These rejected formulations are not the current claims or the English paper statements.

## Proof fidelity

In the paired proof of Lemma 9.5 and Theorem 9.6, the deviation is in
**Lemma 9.5's type claim**.
The [paper](AEC/Section9/text.md) grows a single level-μ accumulator across
the return tree. In [the Lean proof](AEC/Section9/ReturnTreeBuild.lean),
`liftBase` supplies one fixed host at a larger eligible level ν. Corollary 6.7
embeds each enlarged level-μ piece there over its predecessor. The common
boundary test at the first split still separates any two distinct leaves;
Lemma 6.1 counts their orbits in the host at ν. The larger host is constructed,
not assumed. This changes the proof route, not the paper's statement, and is
not a verification of the paper's particular single-accumulator construction.
See the [note accompanying Lemma 9.5](AEC/Section9/Lemma_9.5.md).

Lemma 9.7 has a separate proof-route deviation. The Lean proof uses the
Lemma 9.5 boundary type claim with two level-`ν` sections over a common base
to obtain the fixing-list conclusion; it does not reconstruct the second
binary tree and support-closure argument in the manuscript. The statement
is faithful to the paper's `C_n` setting; the explicit construction witness
unpacks that setting rather than extending the claim to arbitrary face
families. This is a dependency-fidelity disclosure, not an additional
Palomar comparison target.

The [Proposition 10.6 construction](AEC/Section10/Infra_10_6_b.lean)
chooses a strong placement of the base enumeration and applies Proposition 5.7
with fixed supporting positions, as in the paper. Its Section 11 zero-axis
caller now uses the model-level product and bounded-testing arguments over
the actual pointed base; it does not assume that every strong copy belongs
to the one named-diagram class. See the
[Section 10 formalization note](AEC/Section10/text.md#102-pointed-levels-and-change-of-base).

Proposition 11.7 has a **step given by reference** in its reversal argument. It is
not a deviation from the paper's route. The
[English proof](AEC/Section11/text.md#113-obtaining-the-working-package-from-categoricity)
says to choose repeated profiles at eligible levels "exactly as in Theorem 3.11"
and to apply the shrinking of Proposition 3.9 "simultaneously to the finitely
many tiles and buffers." It then sketches "for completeness" the contradiction
from two orbit names `p → r` with `r ↛ p`. [Theorem 3.11](AEC/Section3/text.md#35-the-elimination-argument)
carries out this argument only for single models. That version defines
profiles as named arrow relations together with partial maps from records to
orbit names, bounds them, and chooses `P⁺` failing categoricity cardinals with
regular cofinalities by Lemma 3.10. For geometric systems, the text names the
parts of a profile: orbit names, the arrows between them, and the partial map
from support records to orbit names. It also asserts that these profiles form
a bounded palette. However, two parts are left to the single-model analogy or
sketched only:

- how two eligible categoricity levels `a < µ` with a common cofinally recurring
  profile are chosen inside the input class "closed sufficiently for the
  preceding constructions," with `a^θ ≤ µ` and large cofinalities for the
  orders of every tile and buffer;
- the system-level details of the two-union contradiction: chains of aligned
  small systems, their unions by Lemma 11.5, and categoricity of `G_L` at `a`.

Lean now writes out both parts at the system level. This is **new formalization
of an underspecified step**, and it does not deviate from the paper's route.
[`infra_11_7_common_profile`](AEC/Section11/Infra_11_7_Part1.lean) produces two
categorical levels `a < µ` with `θ⁺ ≤ a` and `a^θ ≤ µ`. These levels share a
cofinally recurring profile: orbit names, the named arrow relation, and the
partial map from tiled support records to names. They also come with the
profile ordinals that the alignment theorem consumes.
[`infra_11_7_reversal`](AEC/Section11/Infra_11_7_Part2.lean) carries out the
two-union contradiction and proves eventual reversal at each fixed arity for
Definition 11.1 arrows. Its sole hypotheses are those of Proposition 11.7, and it
assumes neither profile recurrence nor reversal. `infra_11_7_reversal_on` gives
the bound for all lists of size at most σ, which is the reversal input of
Proposition 5.8's first route. The step therefore checks out, and no
counterexample arose. Two points of route are disclosed.

- **No closure is needed here.** The pigeonhole uses only that failing
  categorical levels would be unbounded. This step uses no closure of the input
  class.
- **Each round restarts its large chain.** The text runs one large chain of
  `θ⁺ · a^θ` stages. Lean follows its own proof of Theorem 3.11 instead: each of
  the `θ⁺` rounds uses a separate large chain of at most `a^θ` stages, starting
  from a presentation over `H(β)`. Categoricity at `µ` makes every large stage a
  copy of that presentation. Orbits are isomorphism classes of tuples in
  uniform systems of the level; under categoricity these coincide with
  automorphism orbits.

[`infra_11_7_objects`](AEC/Section11/Infra_11_7_Part2.lean) is proved, as is
`proposition_11_7`.

Proposition 11.7 has two further points.

- **Steps written in English.** The text spells out the following steps; they
  are now formalized in Lean:
  - the term-presentation clause assembled from Proposition 11.6;
  - mixed downward closure;
  - the first route of Proposition 5.8, with its diagrams, saturation and
    naturality;
  - the exhaustion check.
- **A routine reduction, now formalized.** Lean's chain-union clause allows
  arbitrary linearly ordered index types. The paper's chains are ordinal-indexed
  (Section 1, axiom (3)), and Lemma 11.5's union is a transfinite recursion.
  Lean proves the coded union for well-ordered index orders. It then handles an
  arbitrary chain by restricting to a well-ordered cofinal subchain
  ([`GLPreScheme.chain_union_arrows_linear`](AEC/Section11/Infra_11_7_Part1.lean)).
  The text does not state this standard step, and no hypothesis is added.

## Local checks (Dec 15, 2026, on `main`)

- `lake env lean Challenge.lean`: compiles. It also compiles when copied to an empty directory outside the project, with `LEAN_PATH` limited to Mathlib and its dependencies (no project build directory). The only output is the two expected "declaration uses `sorry`" warnings for the statement stubs.
- `lake build Challenge Solution`: succeeds.
- `#print axioms AEC.theorem_1_2` and `#print axioms AEC.theorem_1_3` on the Solution: each depends only on `propext`, `Classical.choice` and `Quot.sound`.
- `../palomar-preflight/compare_challenge_solution_types.sh`: the Challenge and Solution names, universes and types match, and the compared and transitively locked definition values match, including the generated `AEC.OrdinalChain.map_comp_prop._proof_1`.
- Full `lake build`: succeeds with 0 errors and 0 warnings. `python3 scripts/check_board.py`: 0 problems, 1617 done.

## Running the preflight

From the repository root, with the toolkit checked out as the sibling `../palomar-preflight`:

```sh
../palomar-preflight/palomar_preflight.sh \
  --project-root "$PWD" \
  --sorry-paths "AEC Solution.lean" \
  --mechanical-only
```

Omit `--mechanical-only` to include the editorial audit. The Challenge's two `sorry` stubs are intended and are not in the `--sorry-paths`.

Local re-checks without the toolkit:

```sh
lake build
lake build Challenge Solution
printf 'import Solution\n#print axioms AEC.theorem_1_2\n#print axioms AEC.theorem_1_3\n' | lake env lean --stdin
python3 scripts/check_board.py
```
