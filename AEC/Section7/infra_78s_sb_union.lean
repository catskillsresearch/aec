module

public import AEC.Section7.infra_78s_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the union of the θ⁺-chain of level-λ pairs inside X_i ≤ Y_i
- excerpt: aec.tex 2991-2993 "At proper limits take unions; the upper bound clause into X_i, Y_i keeps them strong there. ... Both unions are level-λ objects, and the common upper bound clause gives A ≤ U."
- note: piece of `infra_78s_sh_build`. The chain is given by level-λ pairs `A_α ≤ U_α` with arrows into `X_i ≤ Y_i` whose images increase; the chain arrows are the factorizations through the images (coherence), the union is Definition 5.2(1) (aec.tex 2383 "If all members of the chain map by the inclusions into one object Z at an eligible level ν ≥ µ, then the inclusion of the union into Z is an arrow"). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The union pair.** An increasing (by images) chain of level-`λ` pairs inside a level-`κ`
pair `X_i ≤ Y_i`, of length at most `λ`, has a level-`λ` union pair inside `X_i ≤ Y_i` whose
images are the unions of the images. -/
theorem infra_78s_sb_union {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} (hμκ : μ ≤ κ) {Xi Yi : W.Object κ hκ}
    (j : SystemArrow K S (W.asSystem hκ Xi) (W.asSystem hκ Yi))
    (hj : W.permitted (X := Xi) (Y := Yi) j)
    {ι : Type u} [LinearOrder ι] [Nonempty ι] (hι : #ι ≤ μ)
    (A U : ι → W.Object μ hμ)
    (fa : ∀ α, SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hκ Xi))
    (fu : ∀ α, SystemArrow K S (W.asSystem hμ (U α)) (W.asSystem hκ Yi))
    (incl : ∀ α, SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hμ (U α)))
    (hfa : ∀ α, W.permitted (X := A α) (Y := Xi) (fa α))
    (hfu : ∀ α, W.permitted (X := U α) (Y := Yi) (fu α))
    (hincl : ∀ α, W.permitted (X := A α) (Y := U α) (incl α))
    (hsq : ∀ α, SystemArrow.comp (incl α) (fu α) = SystemArrow.comp (fa α) j)
    (hmA : ∀ α β, α ≤ β → Set.range (fa α).mapOcc ⊆ Set.range (fa β).mapOcc)
    (hmU : ∀ α β, α ≤ β → Set.range (fu α).mapOcc ⊆ Set.range (fu β).mapOcc) :
    ∃ (A' U' : W.Object μ hμ)
      (incl' : SystemArrow K S (W.asSystem hμ A') (W.asSystem hμ U'))
      (fa' : SystemArrow K S (W.asSystem hμ A') (W.asSystem hκ Xi))
      (fu' : SystemArrow K S (W.asSystem hμ U') (W.asSystem hκ Yi)),
      W.permitted (X := A') (Y := U') incl' ∧ W.permitted (X := A') (Y := Xi) fa' ∧
      W.permitted (X := U') (Y := Yi) fu' ∧
      SystemArrow.comp incl' fu' = SystemArrow.comp fa' j ∧
      Set.range fa'.mapOcc = ⋃ α, Set.range (fa α).mapOcc ∧
      Set.range fu'.mapOcc = ⋃ α, Set.range (fu α).mapOcc := by
  sorry

end
end AEC
