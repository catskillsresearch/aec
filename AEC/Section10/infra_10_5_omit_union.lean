module

public import AEC.Section10.ResultsSupport

/-!
An independent extension of `xs` has an avoiding model that contains `xs` together with a
finite set of points forced by `xs`, and still omits `x`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_5_omit_union (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hx : InPointSet D M incl x)
    (hindep : IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs})
    (G : Set M.carrier) (hG : G.Finite) (hGP : G ⊆ {z | InPointSet D M incl z})
    (hxG : x ∉ G) (hfor : ∀ y ∈ G, Forces D M incl {y | y ∈ xs} y) :
    ¬ Forces D M incl (G ∪ {y | y ∈ xs}) x := by
  sorry

end
end AEC
