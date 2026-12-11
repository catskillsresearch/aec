module

public import AEC.Section11.Proposition116Clauses

/-!
- result: Proposition 11.6 (Tiled presentations)
- source: aec.tex 4388-4422
- step: the tiled orders present objects of G_L at µ.
- excerpt: 4406 'Let I_s be the indicated suborder and set X_s = E(I_s) ... All I_s have size µ, since they contain all buffers. The models have size µ and are strongly included according to their labels. ... coherence gives the required strong inclusion of M_0.'; 4408 'Choose a relative basis H_s of P(X_s) over the union of its proper lower P-sets for every active s. We first prove that the indexed family of these choices is independent ... This proves the decomposition without first assuming the system axioms.'; 4410 'Theorem 10.5 preserves and reflects the independence relation.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in `Proposition116Clauses.lean`, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Every tiled datum at a sufficiently large `µ` presents a pointed system uniform at `µ`. -/
theorem infra_11_6_presents (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∀ T : PointedOrderTemplate D, ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → ℵ₀ ≤ μ →
      Prop116Presents T n L μ := by
  sorry

end
end AEC
