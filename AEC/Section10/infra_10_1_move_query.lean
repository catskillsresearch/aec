module

public import AEC.Section10.infra_10_1_move
public import AEC.Section7.GeneralVocabulary

/-!
- result: Lemma 10.1 (Preservation of nonalgebraicity)
- source: aec.tex 3988
- step: "the free-extension construction moves c into A, over enough of the chosen
  approximations for p"
- One move of a bounded query over the whole concatenated approximation sequence is a
  sequence-move (`General.infra_78_isMoveMixed`); single-model form `infra_78_move_query_mixed`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Every query from `B` bounded below the level of `A` has a sequence-move into `A`. -/
theorem infra_10_1_move_query {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hsat : IsSaturated W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (hνμ : ν ≤ μ)
    {p : TupleOver K S W hν A} (seq : ApproximationSequence p) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B)) (hιν : #ι < ν) :
    ∃ Z0 : ι → Occurrence K S (W.asSystem hν A),
      General.infra_78_isMoveMixed f seq Z Z0 := by
  sorry

end
end AEC
