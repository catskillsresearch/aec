module

public import AEC.Section14.ResultsSupport
public import AEC.Section1.LoewenheimSkolem
public import AEC.Section10.ResultsSupport

/-!
- result: Theorem 14.5 (Categoricity on a tail)
- source: AEC/Section14/text.md:111
- step: Fix a sufficiently large categorical cardinal ρ ≥ γ at which a pointed presentation with the chosen diagram of $ M_{0} $ exists and the stabilized K-diagrams on its enumeration are preserved by strong maps into larger models.
- excerpt: Proof. All preceding constructions were made for this fixed AEC under the hypothesis of unbounded categoricity. Choose γ as above. Fix a sufficiently large categorical cardinal ρ ≥ γ at which a pointed presentation with the chosen diagram of $ M_{0} $ exists and the stabilized K-diagrams on its enumeration are preserved by strong maps into larger models. Such a ρ is available from the single-model working levels and Proposition 10.6. We may take θ = ρ.

The minimal data `D` is that of Proposition 10.2, at "a sufficiently closed single-model level
`λ₀`", so the conclusion also records `LS(K) ≤ λ₀` (needed by Corollary 14.4 through Theorem
10.5 and Corollary 10.10).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_5_point (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    ∃ (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (θ : Cardinal.{u}),
      ls K ≤ D.lam0 ∧ ℵ₀ ≤ θ ∧ ls K ≤ θ ∧
      ∀ κ, θ ≤ κ → ∀ M : Model K.τ, K.Mem M → Model.card M = κ →
        ∃ P : PointedModel K D, P.M = M := by
  sorry

end
end AEC
