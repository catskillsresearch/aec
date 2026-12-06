module

public import AEC.Section10.ResultsSupport

/-!
# Hole tip `infra_10_4_omit_to_indep`

Lemma 10.4, left to right: a coupling that omits `x` yields an independent extension.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- If `S` does not force `x`, the type of `x` over a model containing `S` is the free lift of
`p₀` (Proposition 10.2), hence `x` has product type with `S` over `M₀` (Proposition 6.12). -/
theorem infra_10_4_omit_to_indep (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hincl : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hx : InPointSet D M incl x)
    (hnot : ¬ Forces D M incl {y | y ∈ xs} x) :
    IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs} := by
  sorry

end
end AEC
