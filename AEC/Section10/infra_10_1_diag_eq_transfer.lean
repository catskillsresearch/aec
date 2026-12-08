module

public import AEC.Section10.ResultsSupport

/-!
- result: Lemma 10.1 (Preservation of nonalgebraicity)
- source: aec.tex 3988
- step: "Its value is then the value of equality with an element of A. Every such equality has
  value false for p, whereas equality with its alleged realization c has value true."
- Equality between two entries of a bounded list is part of its diagram: equal diagrams of
  bounded lists agree on which entries coincide (Definition 5.2(3): homogeneity `diagram_iso`
  at one level, the mixed downward clause to reach one level).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Equal diagrams of lists bounded at both levels agree on equalities of entries. -/
theorem infra_10_1_diag_eq_transfer {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : HasMixedDownward W)
    {α : Type u} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    (X : W.Object μ hμ) (Y : W.Object ν hν)
    (xs : α → Occurrence K S (W.asSystem hμ X)) (ys : α → Occurrence K S (W.asSystem hν Y))
    (h : W.DiagramEq (X := X) (Y := Y) xs ys) (hαμ : #α < μ) (hαν : #α < ν) (a b : α) :
    xs a = xs b ↔ ys a = ys b := by
  sorry

end
end AEC
