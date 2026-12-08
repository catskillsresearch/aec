module

public import AEC.Section11.Proposition116Clauses

/-!
- result: Proposition 11.6 (Tiled presentations)
- source: aec.tex 4388-4422
- step: clause (2), induced arrows.
- excerpt: 4397 '2. Order embeddings of the corresponding tiles and buffers, fixing the initial pointed data, induce arrows, including between different eligible levels.'; 4418 'Next consider componentwise order embeddings into enlarged tiles and buffers ... This contradicts independence of a over D_s(X). Lemma 11.4 therefore gives an arrow. The proof did not require equal source and target sizes.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in `Proposition116Clauses.lean`, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Proposition 11.6(2). -/
theorem infra_11_6_arrows (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∀ T : PointedOrderTemplate D, ∃ μ0 : Cardinal.{u}, ∀ μ ν, μ0 ≤ μ → ℵ₀ ≤ μ → μ0 ≤ ν → ℵ₀ ≤ ν →
      Prop116Arrows T n L μ ν := by
  sorry

end
end AEC
