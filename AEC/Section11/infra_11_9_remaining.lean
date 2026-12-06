module

public import AEC.Section11.ResultsSupport
public import AEC.Section11.infra_11_9_extend
public import AEC.Section11.infra_11_9_amalgam

/-!
# Theorem 11.9

The two classification assertions, in the order of the English proof: extension of prescribed
piece maps, then amalgamation of piece extensions, on one unbounded class of levels.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_9_assemble`. -/
theorem infra_11_9_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, (∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧ ∀ μ ∈ T,
      (∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ (e0 : (X.vertex ∅).carrier ≃[K.τ] (Y.vertex ∅).carrier),
          (∀ a, e0 (PX.copy ∅ a) = PY.copy ∅ a) →
          ∀ (e : ∀ s (hs : s ∈ L), s ≠ ∅ → X.piece s hs ≃ Y.piece s hs),
            ∃ f : GeometricArrow K X Y, f.IsPointed PX PY ∧
              (∀ t, Function.Bijective (f.onVertex t)) ∧
              (∀ x, f.onVertex ∅ x = e0 x) ∧
              ∀ s (hs : s ∈ L) (hs0 : s ≠ ∅) (x : X.piece s hs),
                f.onVertex s x.1 = (e s hs hs0 x).1) ∧
      (∀ (X Y Z : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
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
                ∀ s (hs : s ∈ L) (y : CY s hs), g.onVertex s y.1 = (e s hs y).1) := by
  obtain ⟨T, hT, hext⟩ := infra_11_9_extend K D hD hL
  refine ⟨T, hT, fun μ hμ => ⟨hext μ hμ, infra_11_9_amalgam K D hD hL T hT μ hμ⟩⟩

end
end AEC
