module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: bounded diagram homogeneity: small tests decide the type over X
- excerpt: aec.tex 3026 "The retained anchors and bounded diagram homogeneity identify its marginal with the original p by an isomorphism A' ≃ X. Transport gives the required object over X."
- note: piece of `infra_79s_identify`; Theorem 6.6 (aec.tex 2643 "an amalgam over A identifying v_0 and v_1 exists if and only if their diagrams agree on all parameter queries in A of size at most g(|v_i| + ℵ₀)"), for hosts above the level of the base as in aec.tex 2916 "The type tp(w/A) is a small-level type, computed by taking a level-ν section containing A and w".
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 6.6 for mixed hosts.** At closed levels `ν ≤ l` of the tail and for each bounded
size `σ < ν` there is a bounded testing size `τ0 < ν`: two tuples over a level-`ν` object, both
hosted at level `l`, whose diagrams agree on every parameter query of size at most `τ0` have the
same type over the base. -/
theorem infra_79s_id_testing {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ σ, σ < ν → ∃ τ0, τ0 < ν ∧
      ∀ (X : W.Object ν hν) (r1 r2 : TupleOver K S W hν X) (e : r1.idx ≃ r2.idx),
        r1.ν = l → r2.ν = l → #r1.idx ≤ σ →
        (∀ {β : Type u} (Z0 : β → Occurrence K S (W.asSystem hν X)), #β ≤ τ0 →
          W.DiagramEq (X := r1.host) (Y := r2.host)
            (alignJoint e (typeJoint (p := r1) Z0)) (typeJoint (p := r2) Z0)) →
        SameGaloisType r1 r2 e (Equiv.refl _) := by
  sorry

end
end AEC
