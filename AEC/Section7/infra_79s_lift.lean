module

public import AEC.Section7.infra_79s_lift_base
public import AEC.Section7.infra_79s_lift_free
public import AEC.Section7.infra_79s_tied_congr
public import AEC.Section7.infra_79s_lift_continuity

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- source: aec.tex 3008 ("Choose a much larger eligible λ > ν and lift the type to a level-λ base
  by a presentation arrow.")
- step: the lift of the marginal to a level-λ base, realized at level λ and tied-free over the
  image of X (Theorem 6.10, mixed levels); Definition 7.7 is a condition "at every sufficiently
  closed eligible level to which p is freely lifted", so the lift keeps it.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 7.9, the lift step (arbitrary scheme).** -/
theorem infra_79s_lift {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν < l →
      ∀ (X : W.Object ν hν) (p : TupleOver K S W hν X),
        (Finite p.idx ∨ (#p.idx < ν ∧ General.SatisfiesContinuityTied Cl p)) →
        ∃ (B Y : W.Object l hl)
          (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
          (hι : W.permitted (X := X) (Y := B) ι)
          (g : SystemArrow K S (W.asSystem hl B) (W.asSystem hl Y))
          (hg : W.permitted (X := B) (Y := Y) g)
          (bq : p.idx → Occurrence K S (W.asSystem hl Y)),
          SameGaloisType p ((asTuple g hg bq).restrict ι hι) (Equiv.refl _) (Equiv.refl _) ∧
          General.IsTiedFreeMixed ι ((asTuple g hg bq).restrict ι hι) (asTuple g hg bq)
            (Equiv.refl _) ∧
          (Finite p.idx ∨ General.SatisfiesContinuityTied Cl (asTuple g hg bq)) := by
  sorry

end
end AEC
