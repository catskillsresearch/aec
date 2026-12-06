module

public import AEC.Section14.ResultsSupport
public import AEC.Section1.LoewenheimSkolem

/-!
Fix a sufficiently large categorical cardinal ρ ≥ γ at which a pointed presentation with the chosen diagram of M₀ exists and the stabilized K-diagrams on its enumeration are preserved by strong maps into larger models.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_5_point (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    ∃ (D : MinimalData K) (hD : D.ProductAxioms) (θ : Cardinal.{u}),
      ℵ₀ ≤ θ ∧ ls K ≤ θ ∧
      ∀ κ, θ ≤ κ → ∀ M : Model K.τ, K.Mem M → Model.card M = κ →
        ∃ P : PointedModel K D, P.M = M := by
  sorry

end
end AEC
