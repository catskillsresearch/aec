module

public import AEC.Section10.ResultsSupport

/-!
On P(M), for every M₀ ≤_K M of size at least λ₀, the preceding finite independence is the independence relation of a finitary pregeometry.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_5_pregeom (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M) :
    let P := {x | InPointSet D M incl x}
    let cl := pointClosure D M incl
    (∀ F : Set M.carrier, F ⊆ P → F ⊆ cl F) ∧
    (∀ F G : Set M.carrier, F ⊆ G → cl F ⊆ cl G) ∧
    (∀ F : Set M.carrier, F ⊆ P → cl (cl F) ⊆ cl F) ∧
    (∀ (F : Set M.carrier) (x y : M.carrier), F ⊆ P →
      x ∈ cl (insert y F) → x ∉ cl F → y ∈ cl (insert x F)) := by
  sorry

end
end AEC
