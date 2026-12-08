module

public import AEC.Section7.GeneralPackage

/-!
- result: Proposition 7.5 (1), arbitrary working scheme
- step: the target may be at a larger eligible level: pass to a level-μ section of the target containing the base image and b'
- excerpt: aec.tex 2103 "If ν ≤ µ are eligible and A is a set of at most ν vertex occurrences in an object of level µ, there is an arrow inclusion of an object of level ν containing A."; 2114 "If an already given small object is also to be included, put supports for all its occurrences into the request and use coherence."; 2900 "This proves the first assertion, also into a larger target because every saturation request is bounded at the source level."
- note: piece of `general_proposition_7_5_scheme_embed`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Mixed downward section.** A bounded tuple of an extension `N` of `X` at a level `ν ≥ μ`
lies in a level-`μ` object `N0 → N` through which the base arrow `X → N` factors. -/
theorem infra_75s_embed_section {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {ν : Cardinal.{u}} (hν : ν ∈ W.eligible), μ ≤ ν →
      ∀ (X : W.Object μ hμ) (N : W.Object ν hν)
        (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν N))
        (hg : W.permitted (X := X) (Y := N) g)
        {I : Type u} (b' : I → Occurrence K S (W.asSystem hν N)), #I < μ →
        ∃ (N0 : W.Object μ hμ) (k : SystemArrow K S (W.asSystem hμ N0) (W.asSystem hν N))
          (g0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N0))
          (b0 : I → Occurrence K S (W.asSystem hμ N0)),
          W.permitted (X := N0) (Y := N) k ∧ W.permitted (X := X) (Y := N0) g0 ∧
          SystemArrow.comp g0 k = g ∧ ∀ i, k.mapOcc (b0 i) = b' i := by
  sorry

end
end AEC
