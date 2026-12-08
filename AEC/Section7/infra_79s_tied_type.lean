module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: tied freeness over X of a realization at the larger level depends only on its type over B
- excerpt: aec.tex 3010 "Apply Proposition 7.8 at level λ with θ = ν. We obtain a pair A ≤ U of level λ such that every tuple of length at most ν in U, jointly with b, has isolation relative to b over A." (Proposition 7.8 realizes the lifted type itself.)
- note: piece of `infra_79s_transport`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- If a tuple over `B` is tied free over its restriction to `X`, so is every tuple with the same
type over `B`. -/
theorem infra_79s_tied_type {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {X : W.Object ν hν} {B : W.Object l hl}
        (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
        (hι : W.permitted (X := X) (Y := B) ι)
        (t1 t2 : TupleOver K S W hl B) (e : t1.idx ≃ t2.idx),
        t1.ν = l → t2.ν = l → #t1.idx < ν →
        SameGaloisType t1 t2 e (Equiv.refl _) →
        General.IsTiedFreeMixed ι (t1.restrict ι hι) t1 (Equiv.refl _) →
        General.IsTiedFreeMixed ι (t2.restrict ι hι) t2 (Equiv.refl _) := by
  sorry

end
end AEC
