module

public import AEC.Section14.ResultsSupport
public import AEC.Section1.LoewenheimSkolem

/-!
# Hole tip `infra_14_5_point`

Above a threshold every model carries the fixed point pattern: a strong copy of `M₀`
with diagram `Δ`. A model of size `κ` contains a strong submodel of a fixed categorical
size, and the pattern transports along that inclusion.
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
