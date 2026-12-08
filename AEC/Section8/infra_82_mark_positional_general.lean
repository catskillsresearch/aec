module

public import AEC.Section8.MarkedPair
public import AEC.Section8.TiedAlongGeneral
public import AEC.Section8.infra_82_mark_tied_general
public import AEC.Section6.infra_610s_unique

/-!
- result: Lemma 8.2 (The pair isomorphism test), reflection step, mark marginal
- source: aec.tex 3323, 3303, 2710
- step: "Moreover, comparisons of bounded pair tuples are preserved and reflected when two pairs at
  one common small level are mapped to two pairs at a common larger eligible level." (3323)
- excerpt: Definition 8.1 (3303) "for every arrow X → X', including an arrow between eligible
  levels, p_{X'} is the free extension of p_X, after identifying the base by that arrow";
  Theorem 6.10 (2710) "There is a specified actual type p_B over B, called its free lift,
  extending p."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The mark map of a marked arrow is positional up to type (any scheme, `M.μ ≤ N.μ`).**
General-`W` port of `infra_82_mark_positional_mixed`. The image of the source mark read through
`f.markMap` and the target mark read through the positional matching
`M.realEq ∘ arity_M ∘ arity_N⁻¹ ∘ N.realEq⁻¹` have one type over `N.X`: both are tied free lifts of
`tp(b/M.X)` along `f.onX` (the first by `infra_82_mark_tied_general`, the second by Definition 8.1
"p_{X'} is the free extension of p_X", 3303, `TiedAlongGeneral`), and the free lift is "a specified
actual type" (Theorem 6.10, 2710), `infra_610s_unique`.
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): the levels are those of an eligible
subclass `T` of `R` on which `infra_610s_unique` holds ("at a sufficiently closed level", 2710). -/
theorem infra_82_mark_positional_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ T → N.μ ∈ T → M.μ ≤ N.μ →
        SameGaloisType (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k)))
          (asTuple N.incl N.incl_arrow N.b) (Equiv.refl M.bIdx)
          ((M.realEq.trans ((P.arity M.hμ M.X).trans (P.arity N.hμ N.X).symm)).trans
            N.realEq.symm).symm := by
  sorry

end
end AEC
