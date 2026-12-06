module

public import AEC.Section10.ResultsSupport

/-!
# Hole tip `infra_10_10_chain`

Löwenheim–Skolem chain that cuts a bad pointed pair down to size `λ`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Löwenheim–Skolem chain for a bad pair. From a strong pointed map that misses some element,
with `‖A‖ ≥ λ > λ₀` and `P(B) = f⟦P(A)⟧`, build pointed submodels `A' ≤ A` and `B' ≤ B` of
size exactly `λ` such that the restricted map still misses an element and every point of `B'`
lies in the image of `A'`.

The chain is continuous of cofinality greater than `λ₀` (not merely length `ω`), so each
`λ₀`-witness sits in one stage. Successor stages put `P(B_i)` and one witness section for
each of its points into `A_{i+1}` by the Löwenheim–Skolem axiom; coherence makes the
inclusions strong; the unions have size `λ` and still omit the original external element. -/
theorem infra_10_10_chain {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {lam : Cardinal.{u}} (hlam : D.lam0 < lam) {A B : PointedModel K D}
    (f : Language.Embedding K.τ A.M.carrier B.M.carrier) (hf : K.Strong f)
    (hcopy : f.comp A.copy = B.copy) (hcard : lam ≤ Model.card A.M)
    (hP : ∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y)
    (hsurj : ¬ Function.Surjective f) :
    ∃ (A' B' : PointedModel K D) (f' : Language.Embedding K.τ A'.M.carrier B'.M.carrier),
      K.Strong f' ∧ f'.comp A'.copy = B'.copy ∧ Model.card A'.M = lam ∧
        Model.card B'.M = lam ∧ (∀ y, InPointSet D B'.M B'.copy y → ∃ x, f' x = y) ∧
          ¬ Function.Surjective f' := by
  sorry

end
end AEC
