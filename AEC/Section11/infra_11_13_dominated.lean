module

public import AEC.Section11.infra_11_13_dom_hull_embed
public import AEC.Section11.infra_11_13_dom_onto
public import AEC.Section11.infra_11_13_dom_transport

/-!
- result: Claim 11.13 (Primeness over bounded complementary pieces), first clause
- step: `U` is all-dominated over `X + b`.
- excerpt: aec.tex 4546 "The list b is product-independent by Claim 11.11. Take an all-dominated
  object over X + b and embed it into U over these data. Its image V contains in each vertex the
  old P-set and all the complementary coordinates with labels below that vertex. Relative
  closedness and the span identity imply P(V_t) = P(U_t) for every t. The no-proper-pair
  conclusion then gives V_t = U_t for every vertex. Thus V = U, proving the domination assertion."
- assembly: `infra_11_13_dom_hull_embed` (hull and embedding), `infra_11_13_dom_onto` (V = U),
  `infra_11_13_dom_transport` (all-domination carried to `U`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_13_dominated (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
    (hhull : BoundedFreshHull K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      ComplementsAllDominated K S W Gd T' hT' := by
  sorry

end
end AEC
