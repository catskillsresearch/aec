module

public import AEC.Section7.GeneralPackage

/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: a bounded isolating fragment of q_B, of size below ν (Proposition 7.3)
- excerpt: aec.tex 2914 "By Proposition 7.3, choose a large-base isolating fragment W ⊆ B with |W| ≤ h(|u, c| + ℵ₀) < ν."
- note: piece of `infra_79s_mixed_76`; single-model source `infra_73_uniform_of_block`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Prop 7.3 at the larger level: a relatively isolated `q_B` with fewer than `ν` coordinates has an isolating fragment of size below `ν`. -/
theorem infra_79s_m76_fragment {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {B : W.Object l hl} (qB : TupleOver K S W hl B) {uIdx cIdx : Type u}
        (eb : qB.idx ≃ uIdx ⊕ cIdx),
        qB.ν = l → #qB.idx < ν →
        IsRelativelyIsolated qB eb →
        ∃ (ιW : Type u) (Wf : ιW → Occurrence K S (W.asSystem hl B)),
          #ιW < ν ∧ IsIsolatingFragment qB eb Wf := by
  sorry

end
end AEC
