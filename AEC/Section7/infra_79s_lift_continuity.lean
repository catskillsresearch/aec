module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: the free lift keeps the continuity condition (Definition 7.7)
- excerpt: aec.tex 2928 "A bounded marginal type p satisfies the continuity condition used here if the following holds at every sufficiently closed eligible level to which p is freely lifted."
- note: piece of `infra_79s_lift`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The continuity condition of Definition 7.7 passes from `p` to its tied-free lift at a larger level. -/
theorem infra_79s_lift_continuity {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν < l →
      ∀ {X : W.Object ν hν} {B Y : W.Object l hl}
        (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
        (hι : W.permitted (X := X) (Y := B) ι)
        (g : SystemArrow K S (W.asSystem hl B) (W.asSystem hl Y))
        (hg : W.permitted (X := B) (Y := Y) g)
        (p : TupleOver K S W hν X) (bq : p.idx → Occurrence K S (W.asSystem hl Y)),
        #p.idx < ν → General.SatisfiesContinuityTied Cl p →
        SameGaloisType p ((asTuple g hg bq).restrict ι hι) (Equiv.refl _) (Equiv.refl _) →
        General.IsTiedFreeMixed ι p (asTuple g hg bq) (Equiv.refl _) →
        General.SatisfiesContinuityTied Cl (asTuple g hg bq) := by
  sorry

end
end AEC
