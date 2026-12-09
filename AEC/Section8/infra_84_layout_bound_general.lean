module

public import AEC.Section7.infra_72_testing_tail
public import AEC.Section8.Lemma84Route

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3415
- step: The Proposition 6.3 bound depends only on the arity and the template.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3415): "The layout has two well-ordered horizontal
segments with designated term parts. Proposition 6.3 gives a bound depending on the
candidate arity and the fixed template, not on H, H' or V." aec.tex 3417: "Close ν under
the testing and placement costs for this fixed layout."

The bound is `g(max(σ, ℵ₀))` for the testing function `g` of a testing tail of `T5`
(`d4fe624b`). It does not take `H`, `H'`, or `V` as arguments. On that tail,
`g(max(σ, ℵ₀)) < ν` whenever `σ < ν`. -/
theorem infra_84_layout_bound_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ TT : Infra72TestingTail W T5, ∃ _hT : Tail W.eligible TT.T,
      TT.T ⊆ T5 ∧
      ∀ ν, ν ∈ TT.T → ∀ σ, σ < ν → TT.g (max σ ℵ₀) < ν := by
  sorry

end
end AEC
