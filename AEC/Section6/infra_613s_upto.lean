module

public import AEC.Section7.GeneralPackage
public import AEC.Section6.TiedFreeUpToScheme

/-!
- result: Proposition 6.13 (local character and continuity), arbitrary working scheme
- step: testing reduction: freeness on all queries up to the testing size is freeness
- excerpt: aec.tex 2710 "There is a specified actual type p_B over B, called its free lift, extending p. At every desired query size whose approximation and testing costs are bounded at the originating level, it is computed by transporting sufficiently long approximations in A. At one level this includes every bounded query size"
- note: any-scheme port of `infra_78_tiedFree_of_upTo` (`AEC/Section7/TiedLocalCharacter.lean`): compare with the tied free lift (`infra_610s_exist`); on tests up to the testing bound both answer as `q ↾ A`, so Theorem 6.6 (`infra_72_differing_test`) makes them one Galois type. The test size `τ₀` depends only on the level and the arity bound. Piece of `infra_613s_local`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Testing reduction for tied freeness (any scheme).** -/
theorem infra_613s_upto {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (κ : Cardinal.{u}), κ < μ →
        ∃ τ₀ : Cardinal.{u}, ℵ₀ ≤ τ₀ ∧ τ₀ < μ ∧
          ∀ {A B : W.Object μ hμ}
            (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
            (hf : W.permitted (X := A) (Y := B) f) (q : TupleOver K S W hμ B),
            q.ν = μ → #q.idx ≤ κ →
            General.IsTiedFreeUpTo f (q.restrict f hf) q (Equiv.refl _) τ₀ →
            General.IsTiedFree f (q.restrict f hf) q (Equiv.refl _) := by
  sorry

end
end AEC
