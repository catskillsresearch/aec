module

public import AEC.Section10.ResultsSupport

/-!
Extensivity for `cl_M`: every `F ⊆ P(M)` satisfies `F ⊆ cl_M(F)`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_5_pregeom_ext (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M) :
    ∀ F : Set M.carrier, F ⊆ {x | InPointSet D M incl x} → F ⊆ pointClosure D M incl F := by
  sorry

end
end AEC
