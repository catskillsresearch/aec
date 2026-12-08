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
  sorry

end
end AEC
