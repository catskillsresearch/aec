module

public import AEC.Section11.Claim1112

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: aec.tex 4534
- step: "Domination of U over X + d now makes tp(a_n/U) free from X."
- From the product of `a_k` and `d` over `X` and `U` all-dominated over `X + d` (Definition 7.4):
  the realized type of `a_k` over `U` is the tied free lift of its type over `X`.
- This is Proposition 7.5(3) (aec.tex 2888 "In an actual coupling, if a bounded tuple x has product with
  b over X, then tp(x/Y) is free from X") for the scheme `G_L`, with `Y = U`, `b = d`, `x = a_k`. The
  repo has 7.5(3) only for single-model schemes (`general_75_product_free`, `oneVertexShape`); the
  any-scheme form is a Section 7 general port.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Domination turns the product over `X` into freeness of `tp(a_k/U)` from `X`. -/
theorem infra_11_12_fb_dominated (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
    (hprod : FreshSequenceProduct K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FreshSequenceFree K S W Gd T' hT' := by
  sorry

end
end AEC
