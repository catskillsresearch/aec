module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: a bounded type over A is realized at the larger level, tied free over A (Theorem 6.10, mixed levels)
- excerpt: aec.tex 3010 "Choose a much larger eligible λ > ν and lift the type to a level-λ base by a presentation arrow."
- note: piece of `infra_79s_lift` and of `infra_79s_m76_free_lift` (aec.tex 2920 "Lift q_{A'} freely to B."); single-model source `infra_78_tied_free_lift_mixed`. Interpretation, not a repair: `qA` is hosted at the level of `A` (`qA.ν = ν`; aec.tex 2802 "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated"; 3008 "p = tp(b/X)"). Interpretation, not a repair: `qA` is hosted at the level of `A` (`qA.ν = ν`; aec.tex 2802 "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated"; 3008 "p = tp(b/X)").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Tied-free lifts across levels: a type over `A` with fewer than `ν` coordinates is realized over `B` (along `f : A → B`) by a tied-free lift. -/
theorem infra_79s_lift_free {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        (qA : TupleOver K S W hν A), qA.ν = ν → #qA.idx < ν →
        ∃ (Y : W.Object l hl) (g : SystemArrow K S (W.asSystem hl B) (W.asSystem hl Y))
          (hg : W.permitted (X := B) (Y := Y) g) (bq : qA.idx → Occurrence K S (W.asSystem hl Y)),
          SameGaloisType qA ((asTuple g hg bq).restrict f hf) (Equiv.refl _) (Equiv.refl _) ∧
          General.IsTiedFreeMixed f qA (asTuple g hg bq) (Equiv.refl _) := by
  sorry

end
end AEC
