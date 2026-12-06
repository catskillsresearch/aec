module

public import AEC.Section11.ResultsSupport
public import AEC.Section11.infra_11_6_realize
public import AEC.Section11.infra_11_6_pointed

/-!
# Proposition 11.6

Realize the tiles, then read the common copy of `M₀` off the initial segment.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_6_assemble`. -/
theorem infra_11_6_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → aleph0 ≤ μ →
      ∃ (X : GeometricSystem K n L) (PX : X.IsPointed D), X.UniformAt μ ∧
        ∀ s (hs : s ∈ L), #(X.piece s hs) = μ := by
  obtain ⟨μ0, hX⟩ := infra_11_6_realize K D hD hL
  refine ⟨μ0, fun μ hμ hinf => ?_⟩
  obtain ⟨X, hU, hpiece⟩ := hX μ hμ hinf
  obtain ⟨PX, _⟩ := infra_11_6_pointed K D hD hL X hU hpiece
  exact ⟨X, PX, hU, hpiece⟩

end
end AEC
