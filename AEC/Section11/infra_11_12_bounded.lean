module

public import AEC.Section11.ResultsSupport

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates)
- source: AEC/Section11/text.md:218
- step: For a bounded list of cardinality τ, include its entries successively by this finite construction, with the preceding subextension as base, and take unions at limit stages.
- excerpt: For a bounded list of cardinality τ, include its entries successively by this finite construction, with the preceding subextension as base, and take unions at limit stages. There are finitely many labels. At most τ finite increments therefore add at most κ = max(τ, $ ℵ_{0}) < $ µ coordinates in total. All objects continue to have size µ, and their unions have total size µ.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_12_bounded (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → aleph0 ≤ μ → GLCategoricalAt D n L μ →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ f : GeometricArrow K X Y, f.IsPointed PX PY →
          ∀ {ι : Type u} (d : ι → Σ t : Finset (Fin n), (Y.vertex t).carrier),
            #ι < μ →
            ∃ (U : GeometricSystem K n L) (g : GeometricArrow K X U)
              (h : GeometricArrow K U Y)
              (extra : ∀ s, s ∈ L → Set (U.vertex s).carrier),
              U.UniformAt μ ∧ IsPointedSubextension D PX PY f g h extra ∧
              CoordinatesInImage h d ∧ complementTotal extra ≤ max (#ι) aleph0 := by
  sorry

end
end AEC
