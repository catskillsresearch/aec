module

public import AEC.Section11.ResultsSupport

/-!
# Hole tip `infra_11_7_arrows`

Proposition 11.7: permitted scheme arrows are exactly the pointed geometric arrows, including
mixed arrows between eligible levels.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_7_arrows (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (S : SystemShape.{u}) (V : S.Vertex ≃ Finset (Fin n))
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) :
    ∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ) (Y : W.Object ν hν)
      (GX GY : GeometricSystem K n L) (PX : GX.IsPointed D) (PY : GY.IsPointed D)
      (FX : SchemeFace W hμ X GX) (FY : SchemeFace W hν Y GY)
      (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)),
      W.permitted (X := X) (Y := Y) sf ↔
        ∃ f : GeometricArrow K GX GY, f.IsPointed PX PY ∧ SchemeFacesAgree f sf FX FY := by
  sorry

end
end AEC
