module

public import AEC.Section11.ResultsSupport

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps)
- source: AEC/Section11/text.md:154
- step: Suppose X → Y and X → Z are arrows in $ G_{L}. $
- excerpt: Suppose X → Y and X → Z are arrows in $ G_{L}. $ Choose pieces of X, extend them to pieces of Y and Z, and prescribe a bijection $ C_{s^{Y}} ≃ C_{s^{Z}} $ for every active label s. Then there is a system isomorphism $ Y ≃_{X} Z $ realizing every prescribed bijection. The complementary cardinalities may be less than µ, and zero is allowed.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_9_amalgam (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (T : Set Cardinal.{u}) (hT : ∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) :
    ∀ μ ∈ T,
      ∀ (X Y Z : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
          (PZ : Z.IsPointed D), X.UniformAt μ → Y.UniformAt μ → Z.UniformAt μ →
        ∀ (fY : GeometricArrow K X Y) (fZ : GeometricArrow K X Z),
          fY.IsPointed PX PY → fZ.IsPointed PX PZ →
          ∀ (CY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
            (CZ : ∀ s, s ∈ L → Set (Z.vertex s).carrier),
            IsPieceExtension fY CY → IsPieceExtension fZ CZ →
            ∀ (e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs),
              ∃ g : GeometricArrow K Y Z, g.IsPointed PY PZ ∧
                (∀ t, Function.Bijective (g.onVertex t)) ∧
                (∀ t x, g.onVertex t (fY.onVertex t x) = fZ.onVertex t x) ∧
                ∀ s (hs : s ∈ L) (y : CY s hs), g.onVertex s y.1 = (e s hs y).1 := by
  sorry

end
end AEC
