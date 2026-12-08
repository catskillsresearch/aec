module

public import AEC.Section6.GeneralParameterOrbits

/-!
- result: Lemma 6.1 (parameter orbits for a scheme), general working scheme
- step: two term lists with one profile over P differ by an order embedding fixing P
- excerpt: aec.tex 2105 "On term lists diagrams are natural: they depend only on labels and the order and equality pattern of all positions used"; 3642 "A profile records the labels of v, its ordered supports, and their comparisons with the chosen representations of the projected parameters".
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_61s_profile_embed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {F : TermTemplate K S} (fs : F.FiniteSupport) {ι I : Type u} [LinearOrder I]
    [WellFoundedLT I] [Nonempty I] (P : Set I)
    (tx ty : ι → Σ v, SupportTerm (fs.Lab v) (fs.arity v) I)
    (h : orbTermProfile fs P tx = orbTermProfile fs P ty) :
    ∃ ρ : ↥(P ∪ orbTermPositions tx) ↪o I, (∀ p (hp : p ∈ P), ρ ⟨p, Or.inl hp⟩ = p) ∧
      ∀ i a, ρ ⟨(tx i).2.pos a, Or.inr ⟨i, a, rfl⟩⟩ = orbPosN fs (ty i) a.val := by
  sorry

end
end AEC
