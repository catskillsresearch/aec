module

public import AEC.Section7.GeneralPackage

/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: a bounded fragment Z of A controls the diagram of tied-free lifts with a bounded list of B
- excerpt: aec.tex 2916-2922 "Choose a sufficiently long bounded approximation list (w_i)_{i<τ} for this type inside A, where τ < ν. ... Put Z = ⋃_{i<τ} ran(w_i) ⊆ A. ... Thus all but the prescribed bounded number of i < τ give the diagram of that candidate with w. Choose one index outside the two exception sets. The candidates agree on w_i, because w_i lies in Z, so their free lifts agree on w."
- note: piece of `infra_79s_mixed_76`; single-model source `infra_78_sequence_mixed + infra_78_tied_majority_mixed + infra_76_two_good`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- For a list `w` from `B` of size below `ν`, a list `Z` from `A` of size below `ν` such that tied-free lifts of types agreeing over `Z` agree over `w`. -/
theorem infra_79s_m76_approx {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        {ιW : Type u} (w : ιW → Occurrence K S (W.asSystem hl B)), #ιW < ν →
        ∃ (ιZ : Type u) (Z : ιZ → Occurrence K S (W.asSystem hν A)), #ιZ < ν ∧
          ∀ (qA qA' : TupleOver K S W hν A) (qB qB' : TupleOver K S W hl B)
            (e : qA.idx ≃ qB.idx) (e' : qA'.idx ≃ qB'.idx) {uIdx cIdx : Type u}
            (eA : qA.idx ≃ uIdx ⊕ cIdx) (eA' : qA'.idx ≃ uIdx ⊕ cIdx),
            qA.ν = ν → qA'.ν = ν → qB.ν = l → qB'.ν = l → #qA.idx < ν →
            SameGaloisType qA (qB.restrict f hf) e (Equiv.refl qB.idx) →
            SameGaloisType qA' (qB'.restrict f hf) e' (Equiv.refl qB'.idx) →
            General.IsTiedFreeMixed f qA qB e → General.IsTiedFreeMixed f qA' qB' e' →
            W.DiagramEq (X := qA.host) (Y := qA'.host)
              (alignJoint eA (typeJoint (p := qA) Z)) (alignJoint eA' (typeJoint (p := qA') Z)) →
            W.DiagramEq (X := qB.host) (Y := qB'.host)
              (alignJoint (e.symm.trans eA) (typeJoint (p := qB) w))
              (alignJoint (e'.symm.trans eA') (typeJoint (p := qB') w)) := by
  sorry

end
end AEC
