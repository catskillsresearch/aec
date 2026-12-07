module

public import AEC.Section10.ResultsSupport

/-!
A subset of an independent set of points is independent.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_5_indep_subset (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    {A B : Set M.carrier} (hAB : A ⊆ B) (hB : pointIndep D M incl B) :
    pointIndep D M incl A := by
  sorry

end
end AEC
