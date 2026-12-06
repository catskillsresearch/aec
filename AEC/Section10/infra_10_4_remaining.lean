module

public import AEC.Section10.ResultsSupport

/-!
# Hole tip `infra_10_4_remaining`

Single open tip: this module ends with the hole theorem.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_10_4_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_10_4_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (D : MinimalData K)
    (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hincl : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hx : InPointSet D M incl x) :
    ¬ Forces D M incl {y | y ∈ xs} x ↔
      IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs} := by
  sorry

end
end AEC
