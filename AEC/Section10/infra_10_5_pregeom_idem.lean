module

public import AEC.Section10.ResultsSupport

/-!
Idempotence for `cl_M`: `cl_M(cl_M(F)) ⊆ cl_M(F)` whenever `F ⊆ P(M)`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_5_pregeom_idem (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M) :
    ∀ F : Set M.carrier, F ⊆ {x | InPointSet D M incl x} →
      pointClosure D M incl (pointClosure D M incl F) ⊆ pointClosure D M incl F := by
  sorry

end
end AEC
