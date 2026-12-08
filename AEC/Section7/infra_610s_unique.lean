module

public import AEC.Section7.GeneralPackage
public import AEC.Section7.infra_69s_exists_seq
public import AEC.Section7.infra_610s_move_mixed
public import AEC.Section7.infra_72_differing_test

/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme, mixed levels
- step: uniqueness: two tied free lifts of p have one type over B
- excerpt: aec.tex 2710 "Theorem 6.10 (Stationary free extension). Let A → B be an arrow at a sufficiently closed level and let p = tp(v/A), where |v| ≤ σ. There is a specified actual type p_B over B, called its free lift, extending p. At every desired query size whose approximation and testing costs are bounded at the originating level, it is computed by transporting sufficiently long approximations in A. At one level this includes every bounded query size; in a mixed-level use the costs must remain below the level of A."
- note: free lift = `General.IsTiedFreeMixed` (answers by transporting approximations, Def 6.8 / Lemma 6.9); "extending p" read as agreement of diagrams over queries in A below the level of A (2802 "A type over an object at a smaller eligible level is computed in a section of that level"); single-model sources `infra_78_tied_free_lift_mixed`, `theorem_6_10`. Interpretation, not a repair. The lift is "a specified actual type", so two tied free lifts have the same Galois type over B (Theorem 6.6 at the level of B).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 6.10, uniqueness (any scheme, mixed levels).** -/
theorem infra_610s_unique {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
      ∀ {A : W.Object ν hν} {B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f) (p : TupleOver K S W hν A)
        (qB qB' : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx) (eB' : p.idx ≃ qB'.idx),
        p.ν = ν → #p.idx < ν → qB.ν = μ → qB'.ν = μ →
        General.IsTiedFreeMixed f p qB eB → General.IsTiedFreeMixed f p qB' eB' →
        SameGaloisType qB qB' eB.symm eB'.symm := by
  sorry

end
end AEC
