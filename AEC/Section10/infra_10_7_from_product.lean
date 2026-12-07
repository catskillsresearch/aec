module

public import AEC.Section10.infra_10_7_image
public import AEC.Section10.infra_10_7_from_pos

/-!
A finite list of points in an extension of B is independent over the closed set P(B) in the
geometry of Theorem 10.5 if and only if its type over B is the product of the corresponding
copies of pᴮ. The empty list is the image of an independent list under the strong embedding.
The nonempty converse is a separate tip.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_7_from_product (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {lam : Cardinal.{u}} (hlam : D.lam0 < lam)
    (hls0 : ls K ≤ D.lam0)
    (hfwd : ∀ (B : PointedModel K D) (N : Model K.τ)
        (g : Language.Embedding K.τ B.M.carrier N.carrier),
        K.Mem B.M → K.Mem N → K.Strong g → lam ≤ Model.card B.M →
        ∀ xs : List N.carrier, (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
          (∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
              FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) →
            IsProductOverBase D B N g xs) :
    ∀ (B : PointedModel K D) (N : Model K.τ)
      (g : Language.Embedding K.τ B.M.carrier N.carrier),
      K.Mem B.M → K.Mem N → K.Strong g → lam ≤ Model.card B.M →
      ∀ xs : List N.carrier, (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
        IsProductOverBase D B N g xs →
          ∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
            FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs) := by
  intro B N g hB hN hg hcard xs hpts hprod F hF
  by_cases hxs : xs = []
  · subst hxs
    simpa using infra_10_7_image K D hD B.M N B.copy g hB hN B.copy_strong hg
      ((le_of_lt hlam).trans hcard) hls0 F hF
  · exact infra_10_7_from_pos K D hD hlam hls0 hfwd B N g hB hN hg hcard xs hxs hpts hprod F hF

end
end AEC
