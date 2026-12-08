module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.infra_10_4_omit_to_indep
public import AEC.Section10.infra_10_4_indep_to_omit

/-!
# Lemma 10.4

The containment test is failure of independent extension, in both directions.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_10_4_assemble`. -/
theorem infra_10_4_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hincl : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hx : InPointSet D M incl x) :
    ¬ Forces D M incl {y | y ∈ xs} x ↔
      IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs} := by
  constructor
  · exact infra_10_4_omit_to_indep K D hD M incl hM hincl hcard xs x hI hx
  · exact infra_10_4_indep_to_omit K D hD M incl hM hincl hcard hls0 xs x hI hx

end
end AEC
