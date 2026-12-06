module

public import AEC.Section7.Infra75Match

/-!
# Hole tip `infra_75_equiv_family_iso`

A family of language isomorphisms, one per vertex, coming from a covered chain of partial
matches, is a structural isomorphism of the two systems over the base and fixes the
bounded data. This is the working-package map criterion.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_75_equiv_family_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) (_hord : IsOrdinaryScheme W)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (_hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    (C : CoveredChain W incl incl₂ b b₂)
    (e : (v : S.Vertex) → ((W.asSystem hμ Y).obj v).carrier ≃[K.τ]
      ((W.asSystem hμ Y₂).obj v).carrier)
    (he : ∀ v n (p : ((W.asSystem hμ Y).obj v).carrier × ((W.asSystem hμ Y₂).obj v).carrier),
      p ∈ C.R v n → e v p.1 = p.2) :
    ∃ φ : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ Y₂),
      W.IsStructIso (X := Y) (Y := Y₂) φ ∧
      SystemArrow.comp incl φ = incl₂ ∧
      ∀ i, φ.mapOcc (b i) = b₂ i := by
  sorry

end
end AEC
