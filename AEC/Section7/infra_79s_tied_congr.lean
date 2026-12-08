module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: tied freeness of a lift depends only on the type it lifts
- excerpt: aec.tex 3010 "Choose a much larger eligible λ > ν and lift the type to a level-λ base by a presentation arrow."
- note: piece of `infra_79s_lift`: the lift is tied free over the type `p`, read as the restriction of the realization.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Tied freeness over `A` is a property of the type over `A`: a lift tied free over `q` is tied free over its own restriction to `A`. -/
theorem infra_79s_tied_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        (q : TupleOver K S W hν A) (qB : TupleOver K S W hl B) (e : q.idx ≃ qB.idx),
        qB.ν = l → #q.idx < ν →
        SameGaloisType q (qB.restrict f hf) e (Equiv.refl _) →
        General.IsTiedFreeMixed f q qB e →
        General.IsTiedFreeMixed f (qB.restrict f hf) qB (Equiv.refl _) := by
  sorry

end
end AEC
