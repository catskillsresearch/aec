module

public import AEC.Section11.ResultsSupport

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps)
- source: AEC/Section11/text.md:152
- step: If X, $ Y ∈ G_{L}, $ an isomorphism $ e_{∅}: X_{∅} ≃ Y_{∅} $ and arbitrary bijections between the chosen nonroot pieces of X and Y extend to a system isomorphism X ≃ Y.
- excerpt: If X, $ Y ∈ G_{L}, $ an isomorphism $ e_{∅}: X_{∅} ≃ Y_{∅} $ and arbitrary bijections between the chosen nonroot pieces of X and Y extend to a system isomorphism X ≃ Y. In particular $ G_{L} $ is categorical at these levels.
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
