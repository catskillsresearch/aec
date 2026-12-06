module

public import AEC.Section11.ResultsSupport

/-!
# Hole tip `infra_11_10_remaining`

Single open tip: this module ends with the hole theorem.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_10_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_11_10_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → GLCategoricalAt D n L μ →
      ∀ (X Y0 Y1 : GeometricSystem K n L) (PX : X.IsPointed D) (P0 : Y0.IsPointed D)
        (P1 : Y1.IsPointed D),
        X.UniformAt μ → Y0.UniformAt μ → Y1.UniformAt μ →
        ∀ (f0 : GeometricArrow K X Y0) (f1 : GeometricArrow K X Y1),
          f0.IsPointed PX P0 → f1.IsPointed PX P1 →
          ∀ (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
            (b0 : ∀ i, (Y0.vertex (labs i)).carrier)
            (b1 : ∀ i, (Y1.vertex (labs i)).carrier),
            JointlyFreshIndexed f0 labs hlabs b0 →
            JointlyFreshIndexed f1 labs hlabs b1 →
            SamePointedGeometricType D P0 P1 f0 f1 labs b0 b1 := by
  sorry

end
end AEC
