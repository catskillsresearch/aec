module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- source: aec.tex:3026 ("Transport gives the required object over X.")
- step: Transport gives the required object over X.
- note: general-scheme version of the renaming `infra_78_iso_rename_asTuple` (single-model):
  all-domination over `A' + b'` (Definition 7.4, aec.tex 2886: "for every bounded tuple c from Y,
  the type tp(b, c/X) is isolated relative to b") is carried to the base `X` along a structural
  isomorphism `X ≅ A'`.
- excerpt: The retained anchors and bounded diagram homogeneity identify its marginal with the original p by an isomorphism A' ≃ X. Transport gives the required object over X.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 7.9, transport (arbitrary scheme).** All-domination over `A' + b` is preserved
when the base `A'` is renamed along a structural isomorphism `φ : X ≅ A'`. -/
theorem infra_79s_rename {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X A U : W.Object μ hμ}
    (φ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (hφ : W.IsStructIso (X := X) (Y := A) φ)
    (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
    (hincl : W.permitted (X := A) (Y := U) incl)
    {bIdx : Type u} (b : bIdx → Occurrence K S (W.asSystem hμ U))
    (h : AllDominated incl hincl bIdx b) :
    AllDominated (SystemArrow.comp φ incl)
      (W.comp φ incl (W.structural_iso X A φ hφ) hincl) bIdx b := by
  sorry

end
end AEC
