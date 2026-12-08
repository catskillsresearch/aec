module

public import AEC.Section7.GeneralPackage
public import AEC.Section6.infra_610s_ta_move
public import AEC.Section7.TiedDescent

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: transitivity of mixed tied freeness along `X → A → B` at levels `ν ≤ l ≤ μ`
- excerpt: aec.tex 2938 "At a limit, local character for the finite tuple gives freeness from some earlier stage, and transitivity gives freeness from X_0. This is a direct application of Proposition 6.13"
- note: piece of `infra_79s_lift_continuity`; scheme form of the single-model `infra_78_tiedFreeMixed_trans_gen2` (the pushed approximation sequence of `p` is one for `m`; one index outside two exception sets). Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Mixed transitivity of tied freeness (any scheme).** If `m` is the mixed tied free lift of
`p` along `g` and `r` that of `m` along `f`, then `r` is the mixed tied free lift of `p` along
`g ≫ f`. -/
theorem infra_79s_tied_trans {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {ν l μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hl : l ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {X : W.Object ν hν} {A : W.Object l hl} {B : W.Object μ hμ}
    (g : SystemArrow K S (W.asSystem hν X) (W.asSystem hl A))
    (hg : W.permitted (X := X) (Y := A) g)
    (f : SystemArrow K S (W.asSystem hl A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (p : TupleOver K S W hν X) (m : TupleOver K S W hl A) (r : TupleOver K S W hμ B)
    (e1 : p.idx ≃ m.idx) (e2 : m.idx ≃ r.idx) (hνl : ν ≤ l) (hlμ : l ≤ μ)
    (hXA : General.IsTiedFreeMixed g p m e1) (hAB : General.IsTiedFreeMixed f m r e2) :
    General.IsTiedFreeMixed (SystemArrow.comp g f) p r (e1.trans e2) := by
  sorry

end
end AEC
