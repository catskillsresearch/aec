module

public import AEC.Section12.ResultsSupport

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: AEC/Section12/text.md:74
- step: Two placements of tuples of length at most σ in arbitrary order enlargements of J have the same comparison over B together with the fixed tuple c if they agree on every parameter query from B of size at most $ g_{A} $ (σ, τ), with c retained as fixed data.
- excerpt: Let c be a fixed tuple in E(J) of length at most τ, with fixed term representations. Two placements of tuples of length at most σ in arbitrary order enlargements of J have the same comparison over B together with the fixed tuple c if they agree on every parameter query from B of size at most $ g_{A} $ (σ, τ), with c retained as fixed data. Here σ and τ may be increased to infinite cardinals. The bound is independent of the horizontal order lengths and of µ, and is uniform over a fixed set of descriptors of bounded hereditary size.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_5_raw (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) : Lemma125Conclusion K E D := by
  /- Proof notes for a later attempt:
     * Dec 11: the well-ordered (untiled) case is now proved: `exists_designatedTester`
       (`AEC/Section4/DesignatedTesting.lean`) handles a base with a monotone colouring and parts
       given by labels and colours, with the coloured frozen data `CFrozen`/`CLayout` and the
       colour-preserving configuration embedding `CLayout.exists_embedding`. Lemma 12.5 needs, on
       top of this, the rational fibres: freeze `J₀`, every exceptional fibre (one containing a
       position of `T` or split by one) with its tile label and rational coordinates, and take the
       lengths `α_{i,u}` of the horizontal positions of non-exceptional fibres of tile `i` in each
       strict cut `u` of the frozen order as the ordinal vector; the embedding must be the identity
       on every fibre. The retained tuple `c` is part of the tuples (`σ + τ`).
     * Re-assessed (Dec 11): a massive project. It needs a new tagged frozen-layout
       representation (rational fibers partitioned by the designated parts `J_A`) and a
       designated-part version of the bad-vector argument; the existing `PlacedTester`/`Layout`
       API cannot express it, and the statement was already corrected once
       (`AEC.Audit.lemma_12_5_original_false`).
     * The existing `PlacedTester` from Proposition 4.8 bounds tests by small
       sets of positions when agreement is known for every term supported
       there. Here the hypothesis only tests terms that each lie in one
       designated part `J_A`.
     * Replacing the designated parts by their union is not justified: a term
       supported across different parts need not be an allowed parameter, so
       the stronger `PlacedTester` premise is unavailable.
     * `PlacedTester` is stated for arbitrary tests supported on a small
       position set in one well-order; `Lemma125Conclusion` instead tests a
       tagged union of term sets, and a query may combine different part tags.
     * The missing step is a designated-part version of the frozen-data /
       bad-vector argument. It must preserve each query's part tag under the
       coordinatewise embeddings and bound small witnesses uniformly over the
       fixed descriptors and the retained tuple `c`.
     * The paper's reduction freezes `J₀`, the candidate and `c` supports, and
       every exceptional rational fiber; the remaining data are ordinal
       lengths indexed by tile label and strict cuts of the frozen order.
       Formalizing the valid-vector class and its coordinatewise embeddings is
       the core gap before applying the existing witness-set lemma.
     * Lemma 4.7 can bound a definable class of ordinal vectors once that class
       is built, but the current `Layout`/`PlacedTester` API has no representation
       of rational fibers partitioned by designated `J_A` tags. The first
       reusable step is a tagged frozen-layout type with embeddings that
       preserve each tag and the retained tuple `c`.
     * Keep the corrected `hquery` bound, which includes `ι`; the earlier
       statement omitting it is refuted by `AEC.Audit.lemma_12_5_original_false`.
  -/
  sorry

end
end AEC
