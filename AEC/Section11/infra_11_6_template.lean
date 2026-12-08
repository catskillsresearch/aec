module

public import AEC.Section11.Proposition116Clauses

/-!
- result: Proposition 11.6 (Tiled presentations)
- source: aec.tex 4388-4422
- step: the fixed pointed template.
- excerpt: 4388 'The order template E gives a presentation in G_L as follows. Choose a fixed initial order carrying the whole enumeration of M_0.'; 4406 'using the literal embeddings supplied by Theorem 2.6 ... The initial order was chosen to contain the supports of the fixed enumeration of M_0.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in `Proposition116Clauses.lean`, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The order template of Theorem 2.6 with a fixed initial order carrying a pointed copy of `M₀`. -/
theorem infra_11_6_template (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) :
    Nonempty (PointedOrderTemplate D) := by
  sorry

end
end AEC
