module

public import AEC.Section11.Proposition116Clauses

/-!
- result: Proposition 11.6 (Tiled presentations)
- source: aec.tex 4400, 4422
- step: clause (4), disjoint convex substrips of a tile.
- excerpt: 4400 '4. Tiles may be chosen with µ pairwise disjoint convex substrips, each of size µ.'; 4422 'Finally a lexicographic sum, indexed by a linear order of size µ, of dense endpoint-free orders of size µ is still dense and endpoint-free and has size µ. Its summands are the desired convex substrips.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in `Proposition116Clauses.lean`, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

/-- Proposition 11.6(4): a tile at `µ` with `µ` pairwise disjoint convex substrips of size `µ`. -/
theorem infra_11_6_strips (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) : Prop116Strips μ := by
  sorry

end
end AEC
