module

public import AEC.Section11.ResultsSupport

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates)
- source: AEC/Section11/text.md:206
- step: If specified pieces of Y extend those of X, the subextension containing a bounded d can be chosen with all its complementary pieces subsets of the specified complementary pieces of Y, still of bounded total size.
- excerpt: If specified pieces of Y extend those of X, the subextension containing a bounded d can be chosen with all its complementary pieces subsets of the specified complementary pieces of Y, still of bounded total size.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_12_chosen (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → aleph0 ≤ μ → GLCategoricalAt D n L μ →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ f : GeometricArrow K X Y, f.IsPointed PX PY →
          ∀ (C : ∀ s, s ∈ L → Set (Y.vertex s).carrier), IsPieceExtension f C →
            ∀ {ι : Type u} (d : ι → Σ t : Finset (Fin n), (Y.vertex t).carrier),
              #ι < μ →
              ∃ (U : GeometricSystem K n L) (g : GeometricArrow K X U)
                (h : GeometricArrow K U Y)
                (extra : ∀ s, s ∈ L → Set (U.vertex s).carrier),
                U.UniformAt μ ∧ IsPointedSubextension D PX PY f g h extra ∧
                CoordinatesInImage h d ∧ complementTotal extra ≤ max (#ι) aleph0 ∧
                ∀ s hs, h.onVertex s '' extra s hs ⊆ C s hs := by
  sorry

end
end AEC
