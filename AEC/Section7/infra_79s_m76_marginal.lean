module

public import AEC.Section7.GeneralPackage

/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: tied-free lifts of types with the same u-marginal have the same u-marginal
- excerpt: aec.tex 2920 "Lift q_{A'} freely to B. The marginal on u then agrees with the marginal of q_B."
- note: piece of `infra_79s_mixed_76`; single-model source `the marginal block of infra_78_tied_descent_mixed (infra_73_differing_test, infra_78_tied_majority_mixed)`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The `u`-marginals of two tied-free lifts along `f` agree when the `u`-marginals downstairs agree. -/
theorem infra_79s_m76_marginal {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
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
        SameGaloisType (qA.marginal eA) (qA'.marginal eA') (Equiv.refl uIdx) (Equiv.refl uIdx) →
        SameGaloisType (qB.marginal (e.symm.trans eA)) (qB'.marginal (e'.symm.trans eA'))
          (Equiv.refl uIdx) (Equiv.refl uIdx) := by
  sorry

end
end AEC
