module

public import AEC.Section11.Claim1112

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: aec.tex 4528
- step: "For finite d, take an all-dominated object over X + d and embed it into Y by Proposition 7.5.
  Call its image U."
- The all-dominated object over `X + d` is the hull of Theorem 7.9 / Proposition 7.5 for the scheme
  `G_L` (4482 "All the one-dimensional calculus and dominated-hull results are then available for
  G_L"); its image is a subextension `X → U → Y` of `G_L` whose `U → Y` reflects the chosen pieces.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The hull step of Claim 11.12: an all-dominated object over `X + d` embedded into `Y`. -/
theorem infra_11_12_finite_hull (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FiniteHullEmbeds K S W Gd T' hT' := by
  sorry

end
end AEC
