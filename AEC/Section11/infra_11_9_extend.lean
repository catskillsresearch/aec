module

public import AEC.Section11.ResultsSupport

/-!
# Hole tip `infra_11_9_extend`

Theorem 11.9, first assertion: a pointed root isomorphism together with bijections of the
active pieces extends to an isomorphism of the systems. At zero axes this is Proposition 10.6.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_9_extend (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, (∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧ ∀ μ ∈ T,
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ (e0 : (X.vertex ∅).carrier ≃[K.τ] (Y.vertex ∅).carrier),
          (∀ a, e0 (PX.copy ∅ a) = PY.copy ∅ a) →
          ∀ (e : ∀ s (hs : s ∈ L), s ≠ ∅ → X.piece s hs ≃ Y.piece s hs),
            ∃ f : GeometricArrow K X Y, f.IsPointed PX PY ∧
              (∀ t, Function.Bijective (f.onVertex t)) ∧
              (∀ x, f.onVertex ∅ x = e0 x) ∧
              ∀ s (hs : s ∈ L) (hs0 : s ≠ ∅) (x : X.piece s hs),
                f.onVertex s x.1 = (e s hs hs0 x).1 := by
  sorry

end
end AEC
