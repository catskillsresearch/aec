module

public import AEC.Section7.GeneralPackage

/-!
- result: Proposition 6.13 (local character and continuity), arbitrary working scheme
- step: transitivity of tied freeness along `X → A → B` at one level
- excerpt: aec.tex 2938 "At a limit, local character for the finite tuple gives freeness from some earlier stage, and transitivity gives freeness from X_0. This is a direct application of Proposition 6.13"; aec.tex 2746 "If, in addition, every restriction tp(v/A_i) is free from a fixed base X ≤ A_0, then p is free from X."
- note: any-scheme port of `infra_78_tiedFree_trans` (single model, `AEC/Section7/TiedLocalCharacter.lean`); the move of a bounded query is `infra_610s_move_mixed` at `ν = μ`. Piece of `infra_713s_cont_finite`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Transitivity of tied freeness (any scheme).** If `q ↾ A` is tied free from `X` along
`g : X → A` and `q` is tied free from `A` along `f : A → B`, then `q` is tied free from `X`
along `g ≫ f`. -/
theorem infra_613s_trans {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X A B : W.Object μ hμ}
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (hg : W.permitted (X := X) (Y := A) g)
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : TupleOver K S W hμ B)
    (hXA : General.IsTiedFree g ((q.restrict f hf).restrict g hg) (q.restrict f hf)
      (Equiv.refl _))
    (hAB : General.IsTiedFree f (q.restrict f hf) q (Equiv.refl _)) :
    General.IsTiedFree (SystemArrow.comp g f)
      (q.restrict (SystemArrow.comp g f) (W.comp g f hg hf)) q (Equiv.refl _) := by
  sorry

end
end AEC
