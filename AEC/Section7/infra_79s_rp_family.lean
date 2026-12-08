module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: ν approximate retractions U → B from Corollary 6.16
- excerpt: aec.tex 3013 "Choose ν distinct indices from the family in Corollary 6.16, and write the corresponding approximate retractions as r_j : U → A (j < ν) such that each a ∈ A is fixed by all but finitely many of them."
- note: piece of `infra_79s_retraction_pair`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Corollary 6.16 at the larger level, restricted to `ν` indices. -/
theorem infra_79s_rp_family {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ (B U : W.Object l hl)
        (f : SystemArrow K S (W.asSystem hl B) (W.asSystem hl U))
        (hf : W.permitted (X := B) (Y := U) f),
      ∃ (ιs : Type u) (r : ιs → SystemArrow K S (W.asSystem hl U) (W.asSystem hl B)),
        (∀ i, W.permitted (X := U) (Y := B) (r i)) ∧ #ιs = ν ∧
        ∀ a : Occurrence K S (W.asSystem hl B),
          Finite {i : ιs // (r i).onVertex a.1 (f.onVertex a.1 a.2) ≠ a.2} := by
  sorry

end
end AEC
