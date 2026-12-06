module

public import AEC.Section10.ResultsSupport

/-!
# Hole tip `infra_10_4_indep_to_omit`

Lemma 10.4, right to left: an independent extension is omitted by some coupling.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- If `S ∪ {x}` is independent, Theorem 7.9 and Proposition 7.5 supply an all-dominated model
over `M₀ + S` that retains `S` and omits `x` (Lemma 10.1). -/
theorem infra_10_4_indep_to_omit (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hincl : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hx : InPointSet D M incl x)
    (hindep : IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs}) :
    ¬ Forces D M incl {y | y ∈ xs} x := by
  sorry

end
end AEC
