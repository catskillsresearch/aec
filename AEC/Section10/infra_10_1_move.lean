module

public import AEC.Section10.ResultsSupport

/-!
- result: Lemma 10.1 (Preservation of nonalgebraicity)
- source: aec.tex 3988
- step: "To evaluate that test, the free-extension construction moves c into A, over enough of
  the chosen approximations for p." ... "The mixed-level construction uses the same rule with the
  bounds taken below the input level."
- The move for an arbitrary working scheme (Definition 5.2(3) saturation, then homogeneity at the
  level of `A`); the single-model form is `infra_78_move_mixed`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A list `Z` from `B`, bounded at the level `ν` of `A`, has a copy in `A` with the same joint
diagram over a bounded list `xs` of `A` pushed along the arrow `A → B` (`ν ≤ μ`). -/
theorem infra_10_1_move {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hsat : IsSaturated W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    {α ι : Type u}
    (xs : α → Occurrence K S (W.asSystem hν A))
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (hα : #α < ν) (hι : #ι < ν) :
    ∃ Z' : ι → Occurrence K S (W.asSystem hν A),
      W.DiagramEq (X := A) (Y := B) (Sum.elim xs Z')
        (Sum.elim (fun a => ⟨(xs a).1, f.onVertex (xs a).1 (xs a).2⟩) Z) := by
  sorry

end
end AEC
