module

public import AEC.Section12.ResultsSupport

/-!
# Hole tip `infra_12_5_raw`

A testing bound depending on `σ ⊔ τ`. Two placements that agree on queries up to this bound
agree on every bounded query. Monotonicity in the two arguments is arranged by the caller.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_5_raw (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) :
    ∃ G : Cardinal.{u} → Cardinal.{u}, Monotone G ∧
      ∀ {I Istar : Type u} [LinearOrder I] [Nonempty I] [LinearOrder Istar] [Nonempty Istar]
        (incl : I ↪o Istar) {α β : Type u}
        (σ τ : Cardinal.{u}) (hσ : #α ≤ σ) (hτ : #β ≤ τ)
        (t s : α → SupportTerm E.lab E.arity Istar) (c : β → SupportTerm E.lab E.arity I),
        (∀ (ι : Type u) (q : ι → SupportTerm E.lab E.arity I) (hq : #ι ≤ G (σ ⊔ τ))
            (hquery : #((α ⊕ β) ⊕ ι) ≤ σ + τ + G (σ ⊔ τ)),
          SameNaturalDiagram K E D (σ + τ + G (σ ⊔ τ)) hquery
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
