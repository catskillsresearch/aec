module

public import AEC.Section7.GeneralPackage
public import AEC.Section7.infra_610s_move_mixed
public import AEC.Section7.infra_610s_tied_at
public import AEC.Section7.infra_72_differing_test
public import AEC.Section7.infra_72_moves_agree_scheme
public import AEC.Section7.infra_79s_tied_congr

/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme, mixed levels
- step: existence of the tied free lift along a mixed-level arrow
- excerpt: aec.tex 2710 "Theorem 6.10 (Stationary free extension). Let A → B be an arrow at a sufficiently closed level and let p = tp(v/A), where |v| ≤ σ. There is a specified actual type p_B over B, called its free lift, extending p. At every desired query size whose approximation and testing costs are bounded at the originating level, it is computed by transporting sufficiently long approximations in A. At one level this includes every bounded query size; in a mixed-level use the costs must remain below the level of A."
- note: free lift = `General.IsTiedFreeMixed` (answers by transporting approximations, Def 6.8 / Lemma 6.9); "extending p" read as agreement of diagrams over queries in A below the level of A (2802 "A type over an object at a smaller eligible level is computed in a section of that level"); single-model sources `infra_78_tied_free_lift_mixed`, `theorem_6_10`. Interpretation, not a repair. Pre-decomposed along `infra_78_tied_free_lift_mixed`: `infra_610s_tied_at` (majority placement, Lemma 6.9 sequences) and `infra_610s_move_mixed` (moves of bounded queries into A); the differing test (`infra_72_differing_test`, Theorem 6.6) identifies two placements.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 6.10, existence (any scheme, mixed levels).** -/
theorem infra_610s_exist {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
      ∀ {A : W.Object ν hν} {B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f) (p : TupleOver K S W hν A),
        p.ν = ν → #p.idx < ν →
        ∃ (qB : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx), qB.ν = μ ∧
          (∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hν A)), #β < ν →
            W.DiagramEq (X := p.host) (Y := qB.host) (typeJoint (p := p) Z)
              (alignJoint eB.symm (typeJoint (p := qB.restrict f hf) Z))) ∧
          General.IsTiedFreeMixed f p qB eB := by
  sorry

end
end AEC
