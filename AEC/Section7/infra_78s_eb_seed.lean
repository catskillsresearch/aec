module

public import AEC.Section7.infra_78s_eb_engine

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the seed stage X_0 ≤ Y_0 with bookkeeping sets R_0 = I_p (moved to X_0) and S_0 = R_0 ∪ b
- excerpt: aec.tex 2944-2956 "Extend X by a presentation arrow to a level-κ object X_0, and choose Y_0 ≥ X_0 containing a realization b of the free lift of p. ... we also keep increasing continuous sets R_i ⊆ X_i, S_i ⊆ Y_i, R_i ⊆ S_i, |R_i|, |S_i| ≤ ρ, with I_p ⊆ R_i and b ⊆ S_i."
- note: piece of `infra_78s_eb_matrix`; counterpart of the single-model seed stage of `infra_78_pairMatrix`. Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **The seed stage.** -/
theorem infra_78s_eb_seed {W : WorkingScheme K S} {μ κ ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : TupleOver K S W hμ X}
    (hμρ : μ < ρ) (hpρ : #p.idx ≤ ρ) (seq : ApproximationSequence p) (X0 Y0 : W.Object κ hκ)
    (ι0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ X0))
    (hι0 : W.permitted (X := X) (Y := X0) ι0)
    (j0 : SystemArrow K S (W.asSystem hκ X0) (W.asSystem hκ Y0))
    (hj0 : W.permitted (X := X0) (Y := Y0) j0)
    (b0 : p.idx → Occurrence K S (W.asSystem hκ Y0))
    (hg : SameGaloisType p ((asTuple j0 hj0 b0).restrict ι0 hι0) (Equiv.refl _) (Equiv.refl _))
    (hf : General.IsTiedFreeMixed ι0 p (asTuple j0 hj0 b0) (Equiv.refl _)) :
    Nonempty (General.Stage78 W hμ hκ X p seq ρ) := by
  sorry

end
end AEC
