module

public import AEC.Section10.ResultsSupport

/-!
# Hole tip `infra_10_4_pair_product`

Definition 10.3 (aec.tex 4008): "A finite ordered list of distinct points in P(M) is independent
if its type over M₀, computed in such a section, is the product of the corresponding copies of
p₀", and (4012) "Products are permutation invariant, so independence is a property of the
underlying finite set." If `S ∪ {x}` is independent with `x ∉ S`, then in any section `N`
containing `M₀`, `S` and `x`, the list `S, x` is a product of copies of `p₀`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_4_pair_product (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hindep : IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs})
    (N : Model K.τ) (g : Language.Embedding K.τ N.carrier M.carrier)
    (f0 : Language.Embedding K.τ D.M0.carrier N.carrier) (b : N.carrier)
    (hN : K.Mem N) (hg : K.Strong g) (hf0 : K.Strong f0) (hcardN : Model.card N = D.lam0)
    (hcomp : g.comp f0 = incl) (hb : g b = x) (hcov : ∀ a ∈ xs, ∃ c, g c = a) :
    ∃ ys : List N.carrier, ys.map g = xs ∧ D.productCopies N f0 (ys ++ [b]) := by
  sorry

end
end AEC
