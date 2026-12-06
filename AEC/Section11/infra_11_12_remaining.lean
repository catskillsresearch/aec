module

public import AEC.Section11.ResultsSupport

/-!
# Hole tip `infra_11_12_remaining`

Single open tip: this module ends with the hole theorem.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_12_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_11_12_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → aleph0 ≤ μ → GLCategoricalAt D n L μ →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ f : GeometricArrow K X Y, f.IsPointed PX PY →
          (∀ {ι : Type u} (d : ι → Σ t : Finset (Fin n), (Y.vertex t).carrier),
            #ι < aleph0 →
            ∃ (U : GeometricSystem K n L) (g : GeometricArrow K X U)
              (h : GeometricArrow K U Y)
              (extra : ∀ s, s ∈ L → Set (U.vertex s).carrier),
              U.UniformAt μ ∧ IsPointedSubextension D PX PY f g h extra ∧
              CoordinatesInImage h d ∧ ∀ s hs, #(↥(extra s hs)) < aleph0) ∧
          (∀ {ι : Type u} (d : ι → Σ t : Finset (Fin n), (Y.vertex t).carrier),
            #ι < μ →
            ∃ (U : GeometricSystem K n L) (g : GeometricArrow K X U)
              (h : GeometricArrow K U Y)
              (extra : ∀ s, s ∈ L → Set (U.vertex s).carrier),
              U.UniformAt μ ∧ IsPointedSubextension D PX PY f g h extra ∧
              CoordinatesInImage h d ∧ complementTotal extra ≤ max (#ι) aleph0) ∧
          (∀ (C : ∀ s, s ∈ L → Set (Y.vertex s).carrier), IsPieceExtension f C →
            ∀ {ι : Type u} (d : ι → Σ t : Finset (Fin n), (Y.vertex t).carrier),
              #ι < μ →
              ∃ (U : GeometricSystem K n L) (g : GeometricArrow K X U)
                (h : GeometricArrow K U Y)
                (extra : ∀ s, s ∈ L → Set (U.vertex s).carrier),
                U.UniformAt μ ∧ IsPointedSubextension D PX PY f g h extra ∧
                CoordinatesInImage h d ∧ complementTotal extra ≤ max (#ι) aleph0 ∧
                ∀ s hs, h.onVertex s '' extra s hs ⊆ C s hs) := by
  sorry

end
end AEC
