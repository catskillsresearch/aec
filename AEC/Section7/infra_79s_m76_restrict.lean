module

public import AEC.Section7.GeneralPackage

/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: restriction to A of an identification of the lifts identifies the types over A
- excerpt: aec.tex 2922 "Isolation of q_B identifies the free lifts, and restriction identifies q_{A'} with q_A. Every approximation and comparison here has size below ν; no approximation to the whole of B is used."
- note: piece of `infra_79s_mixed_76`; single-model source `the closing block of infra_78_tied_descent_mixed (infra_78_sameGalois_of_diagramEq)`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- If two lifts along `f` have the same type over `B`, the types over `A` they extend are equal. -/
theorem infra_79s_m76_restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        (qA qA' : TupleOver K S W hν A) (qB qB' : TupleOver K S W hl B)
        (e : qA.idx ≃ qB.idx) (e' : qA'.idx ≃ qB'.idx) {uIdx cIdx : Type u}
        (eA : qA.idx ≃ uIdx ⊕ cIdx) (eA' : qA'.idx ≃ uIdx ⊕ cIdx),
        qA.ν = ν → qA'.ν = ν → qB.ν = l → qB'.ν = l → #qA.idx < ν →
        SameGaloisType qA (qB.restrict f hf) e (Equiv.refl qB.idx) →
        SameGaloisType qA' (qB'.restrict f hf) e' (Equiv.refl qB'.idx) →
        General.IsTiedFreeMixed f qA qB e → General.IsTiedFreeMixed f qA' qB' e' →
        SameGaloisType qB qB' (e.symm.trans eA) (e'.symm.trans eA') →
        SameGaloisType qA qA' eA eA' := by
  sorry

end
end AEC
