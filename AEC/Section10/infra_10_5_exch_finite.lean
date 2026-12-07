module

public import AEC.Section10.ResultsSupport

/-!
Exchange for a finite set of points: if `x` lies in the closure of `F ∪ {y}` but not of `F`,
then `y` lies in the closure of `F ∪ {x}`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_5_exch_finite (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (F : Set M.carrier) (hFin : F.Finite) (hFP : F ⊆ {z | InPointSet D M incl z})
    (x y : M.carrier) (hx : InPointSet D M incl x) (hy : InPointSet D M incl y)
    (hyF : y ∉ F) (hxcl : x ∈ pointClosure D M incl (insert y F))
    (hnot : x ∉ pointClosure D M incl F) :
    y ∈ pointClosure D M incl (insert x F) := by
  sorry

end
end AEC
