module

public import AEC.Section7.infra_78s_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the seed (X_0, Y_0 and the mark b)
- excerpt: aec.tex 2942 "Extend X by a presentation arrow to a level-κ object X_0, and choose Y_0 ≥ X_0 containing a realization b of the free lift of p."
- note: piece of `infra_78s_engine` (input of `infra_78s_en_build`); general-scheme counterpart of SeedStage.lean. Interpretation: `p` is at `X`'s level (`p.ν = λ`, Section 7 preamble 2802 "All objects and extensions in a displayed type are at one eligible level"). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The seed.** At the levels of an eligible subclass, a level-`λ` `X` has a presentation arrow
`X → X_0` to a level-`κ` object and `X_0 ≤ Y_0` containing a realization `b` of the tied free lift
of `p`. -/
theorem infra_78s_en_seed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ, μ ∈ T → κ ∈ T → μ < κ → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible)
        (X : W.Object μ hμ) (p : TupleOver K S W hμ X), #p.idx < μ → p.ν = μ →
        ∃ (X0 Y0 : W.Object κ hκ)
          (ι0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ X0))
          (hι0 : W.permitted (X := X) (Y := X0) ι0)
          (j0 : SystemArrow K S (W.asSystem hκ X0) (W.asSystem hκ Y0))
          (hj0 : W.permitted (X := X0) (Y := Y0) j0)
          (b0 : p.idx → Occurrence K S (W.asSystem hκ Y0)),
          SameGaloisType p ((asTuple j0 hj0 b0).restrict ι0 hι0) (Equiv.refl _) (Equiv.refl _) ∧
          General.IsTiedFreeMixed ι0 p (asTuple j0 hj0 b0) (Equiv.refl _) := by
  sorry

end
end AEC
