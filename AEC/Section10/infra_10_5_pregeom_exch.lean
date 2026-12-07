module

public import AEC.Section10.ResultsSupport

/-!
Exchange for `cl_M`: if `x ∈ cl_M(F ∪ {y})` and `x ∉ cl_M(F)`, then `y ∈ cl_M(F ∪ {x})`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_5_pregeom_exch (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M) :
    ∀ (F : Set M.carrier) (x y : M.carrier), F ⊆ {z | InPointSet D M incl z} →
      x ∈ pointClosure D M incl (insert y F) → x ∉ pointClosure D M incl F →
      y ∈ pointClosure D M incl (insert x F) := by
  sorry

end
end AEC
