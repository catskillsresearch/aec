module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: equality of types over X composes through a tuple whose host is at the larger level
- excerpt: aec.tex 3010 "Apply Proposition 7.8 at level λ with θ = ν. We obtain a pair A ≤ U of level λ such that every tuple of length at most ν in U, jointly with b, has isolation relative to b over A." (Proposition 7.8 realizes the lifted type itself.)
- interpretation: the end hosts are at most the level of the middle one (`p.ν ≤ l`, `r2.ν ≤ l`). Interpretation, not a repair: the larger level λ (aec.tex 3010 "Choose a much larger eligible λ > ν") is chosen at least the level of the host of p, so that the Galois identifications are composed at λ, where Theorem 6.6 gives amalgamation (aec.tex 2643 "At sufficiently closed levels, C has amalgamation"; 2802 "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated").
- note: piece of `infra_79s_transport` and `infra_79s_identify`; only the middle host is required at the larger level (the last host may sit at the base level, as in the identification step).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Transitivity of types over `X` through a middle tuple hosted at a larger level of the tail. -/
theorem infra_79s_galois_trans {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ (X : W.Object ν hν) (p r1 r2 : TupleOver K S W hν X) {I : Type u}
        (e0 : p.idx ≃ I) (e1 : r1.idx ≃ I) (e2 : r2.idx ≃ I),
        r1.ν = l → p.ν ≤ l → r2.ν ≤ l → #I < ν →
        SameGaloisType p r1 e0 e1 → SameGaloisType r1 r2 e1 e2 → SameGaloisType p r2 e0 e2 := by
  sorry

end
end AEC
