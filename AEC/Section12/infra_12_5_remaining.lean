module

public import AEC.Section12.ResultsSupport

/-!
# Hole tip `infra_12_5_remaining`

Single open tip: this module ends with the hole theorem.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_12_5_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_12_5_remaining (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) :
    ∃ g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u},
      (∀ σ τ σ' τ', σ ≤ σ' → τ ≤ τ' → g σ τ ≤ g σ' τ') ∧
      ∀ {I Istar : Type u} [LinearOrder I] [Nonempty I] [LinearOrder Istar] [Nonempty Istar]
        (incl : I ↪o Istar) {α β : Type u}
        (σ τ : Cardinal.{u}) (hσ : #α ≤ σ) (hτ : #β ≤ τ)
        (t s : α → SupportTerm E.lab E.arity Istar) (c : β → SupportTerm E.lab E.arity I),
        (∀ (ι : Type u) (q : ι → SupportTerm E.lab E.arity I) (hq : #ι ≤ g σ τ)
            (hquery : #((α ⊕ β) ⊕ ι) ≤ σ + τ + g σ τ),
          SameNaturalDiagram K E D (σ + τ + g σ τ) hquery
            (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl (c b)))
              (fun i => SupportTerm.along incl (q i)))
            (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl (c b)))
              (fun i => SupportTerm.along incl (q i)))) →
        ∀ (κ : Cardinal.{u}) (ι : Type u) (q : ι → SupportTerm E.lab E.arity I)
          (hquery : #((α ⊕ β) ⊕ ι) ≤ σ + τ + κ),
          SameNaturalDiagram K E D (σ + τ + κ) hquery
            (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl (c b)))
              (fun i => SupportTerm.along incl (q i)))
            (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl (c b)))
              (fun i => SupportTerm.along incl (q i))) := by
  sorry

end
end AEC
