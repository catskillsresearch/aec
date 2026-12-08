module

public import AEC.Section7.infra_79s_rename

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: renaming U along the isomorphism X ≃ A keeps relative isolation
- excerpt: aec.tex 3001 "Renaming U along this isomorphism gives the asserted extension of the original X."
- note: piece of `general_proposition_7_8_scheme`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Relative isolation over `A` passes to `X` along a structural isomorphism `X ≃ A`. -/
theorem infra_78s_rename_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X A U : W.Object μ hμ}
    (φ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (hφ : W.IsStructIso (X := X) (Y := A) φ)
    (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
    (hincl : W.permitted (X := A) (Y := U) incl)
    {uIdx cIdx : Type u} (v : uIdx ⊕ cIdx → Occurrence K S (W.asSystem hμ U))
    (h : IsRelativelyIsolated (asTuple incl hincl v) (Equiv.refl _)) :
    IsRelativelyIsolated
      (asTuple (SystemArrow.comp φ incl) (W.comp φ incl (W.structural_iso X A φ hφ) hincl) v)
      (Equiv.refl _) := by
  sorry

end
end AEC
