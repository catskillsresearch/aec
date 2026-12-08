module

public import AEC.Section11.Proposition116Clauses

/-!
- result: Proposition 11.6 (Tiled presentations)
- source: aec.tex 4388-4422
- step: clause (3), simultaneous rich extension.
- excerpt: 4399 '3. A presentation has an extension by an arrow gaining µ independent complementary coordinates at every active label simultaneously.'; 4420 'To obtain simultaneous gains, enlarge all tiles with µ fresh points and, if desired, enlarge the buffers. ... Hence the complementary rank at t is µ. The preceding arrow assertion allows any old pieces to extend, and Lemma 11.4 combines the relative choices into one partition. This proves the simultaneous assertion.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in `Proposition116Clauses.lean`, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Proposition 11.6(3). -/
theorem infra_11_6_rich (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∀ T : PointedOrderTemplate D, ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → ℵ₀ ≤ μ →
      Prop116Rich T n L μ := by
  sorry

end
end AEC
