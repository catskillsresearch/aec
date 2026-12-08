module

public import AEC.Section7.GeneralPresentationF
public import AEC.Section7.GeneralPackage

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the presentation arrow `X → X_0` to a larger level
- excerpt: aec.tex 2942 "Extend X by a presentation arrow to a level-κ object X_0"; eventual.pdf
  p.30 (Definition 5.2(2)) "Substitution of positions along an order embedding induces an arrow,
  including when the source and target levels differ".
- proof (planned): chart `X ≅ G(λ)` (all level-`λ` objects are isomorphic: the empty diagram), followed by
  the presentation arrow of the initial-segment embedding `λ ↪ κ` of the level orders.
- note: piece of `infra_78s_en_seed`; general-scheme counterpart of `infra_78_presentation_arrow`.
  Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **A presentation arrow to a larger level.** -/
theorem infra_78s_es_present {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible) (hμκ : μ ≤ κ) (X : W.Object μ hμ) :
    ∃ (X0 : W.Object κ hκ) (ι0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ X0)),
      W.permitted (X := X) (Y := X0) ι0 := by
  sorry

end
end AEC
