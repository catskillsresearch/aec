module

public import AEC.Section11.Proposition116Clauses

/-!
- result: Proposition 11.6 (Tiled presentations)
- source: aec.tex 4388-4422
- step: clause (1), rank of the relative pieces.
- excerpt: 4396 '1. Each active relative piece has rank µ.'; 4414 'For an active t, omit T_t from I_t. ... By Corollary 10.10, each successor adds a point of P. ... There are µ choices, so the rank over the proper lower vertices is at least µ. It is at most µ by the size of X_t. This proves the first assertion, including the root case t = ∅.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in `Proposition116Clauses.lean`, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Proposition 11.6(1). -/
theorem infra_11_6_rank (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∀ T : PointedOrderTemplate D, ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → ℵ₀ ≤ μ →
      Prop116Rank T n L μ := by
  sorry

end
end AEC
