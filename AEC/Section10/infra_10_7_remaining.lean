module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.infra_10_7_to_product
public import AEC.Section10.infra_10_7_from_product

/-!
# Proposition 10.7

Both directions of the change-of-base equivalence, at the closed level chosen for the forward
direction.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_10_7_assemble`. -/
theorem infra_10_7_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ (B : PointedModel K D) (N : Model K.τ)
        (g : Language.Embedding K.τ B.M.carrier N.carrier),
        K.Mem B.M → K.Mem N → K.Strong g → lam ≤ Model.card B.M →
        ∀ xs : List N.carrier, (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
          ((∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
              FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) ↔
            IsProductOverBase D B N g xs) := by
  obtain ⟨lam, hlam, hfwd⟩ := infra_10_7_to_product K D hD hls0
  have hrev := infra_10_7_from_product K D hD hlam hls0 hfwd
  refine ⟨lam, hlam, fun B N g hB hN hg hcard xs hxs => ?_⟩
  constructor
  · intro hindep
    exact hfwd B N g hB hN hg hcard xs hxs hindep
  · intro hprod
    exact hrev B N g hB hN hg hcard xs hxs hprod

end
end AEC
