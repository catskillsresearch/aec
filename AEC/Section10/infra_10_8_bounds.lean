module

public import AEC.Section10.ResultsSupport

/-!
# Hole tip `infra_10_8_bounds`

Lemma 10.8: one cardinal `β` bounding the approximation list, and a level above the stable-diagram
threshold for that length.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_8_bounds (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (SD : StableDiagram K) :
    ∃ β : Cardinal.{u}, aleph0 ≤ β ∧ D.lam0 ≤ β ∧ ∃ lam : Cardinal.{u}, SD.t β ≤ lam := by
  refine ⟨max ℵ₀ D.lam0, le_max_left _ _, le_max_right _ _, SD.t (max ℵ₀ D.lam0), le_rfl⟩

end
end AEC
