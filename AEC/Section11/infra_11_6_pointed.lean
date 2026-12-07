module

public import AEC.Section11.ResultsSupport

/-!
- result: Proposition 11.6 (Tiled presentations)
- source: AEC/Section11/text.md:76
- step: Let L be admissible and let µ be sufficiently large for the pointed pregeometry and the no-proper-pair conclusion.
- excerpt: Let L be admissible and let µ be sufficiently large for the pointed pregeometry and the no-proper-pair conclusion. The order template E gives a presentation in $ G_{L} $ as follows. Choose a fixed initial order carrying the whole enumeration of $ M_{0}. $ For each active label t, choose a tile $ T_{t}, $ preceded by a buffer $ B_{t}, $ and concatenate these finitely many pairs after the initial order, in any fixed order.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Existence of a pointed uniform system of level `μ`. The order template, tiles, and
buffers are not part of this statement. -/
theorem infra_11_6_pointed (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → aleph0 ≤ μ →
      ∃ (X : GeometricSystem K n L) (PX : X.IsPointed D), X.UniformAt μ ∧
        ∀ s (hs : s ∈ L), #(X.piece s hs) = μ := by
  sorry

end
end AEC
