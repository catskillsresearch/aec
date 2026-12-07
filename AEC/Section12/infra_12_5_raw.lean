module

public import AEC.Section12.ResultsSupport

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: AEC/Section12/text.md:74
- step: Two placements of tuples of length at most σ in arbitrary order enlargements of J have the same comparison over B together with the fixed tuple c if they agree on every parameter query from B of size at most $ g_{A} $ (σ, τ), with c retained as fixed data.
- excerpt: Let c be a fixed tuple in E(J) of length at most τ, with fixed term representations. Two placements of tuples of length at most σ in arbitrary order enlargements of J have the same comparison over B together with the fixed tuple c if they agree on every parameter query from B of size at most $ g_{A} $ (σ, τ), with c retained as fixed data. Here σ and τ may be increased to infinite cardinals. The bound is independent of the horizontal order lengths and of µ, and is uniform over a fixed set of descriptors of bounded hereditary size.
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
