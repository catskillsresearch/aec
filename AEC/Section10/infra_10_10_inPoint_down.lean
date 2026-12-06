module

public import AEC.Section10.ResultsSupport

/-!
# Hole tip `infra_10_10_inPoint_down`

Downward absoluteness of `P` for Corollary 10.10.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Downward absoluteness of `P`. If `y ∈ P(B)` lies in the image of a strong pointed map, a
`λ₀`-witness can be rebuilt inside the domain (Löwenheim–Skolem hull of `M₀ ∪ {x}`, keeping
the type equal to `p₀`). -/
theorem infra_10_10_inPoint_down {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {A B : PointedModel K D} (f : Language.Embedding K.τ A.M.carrier B.M.carrier)
    (hf : K.Strong f) (hcopy : f.comp A.copy = B.copy) {y : B.M.carrier}
    (hy : InPointSet D B.M B.copy y) (hx : ∃ x, f x = y) :
    ∃ x, f x = y ∧ InPointSet D A.M A.copy x := by
  sorry

end
end AEC
