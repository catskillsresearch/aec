module

public import AEC.Section7.GeneralPackage

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the matrix at a much larger level κ and the shrink to a level-λ pair A ≤ U, with an isomorphism X ≃ A carrying p to tp(b/A)
- excerpt: aec.tex 2948-3001 "Extend X by a presentation arrow to a level-κ object X_0, and choose Y_0 ≥ X_0 containing a realization b of the free lift of p. ... Fix a stage i at which all the required lists are isolated. ... tp(b, c/X_i) = tp(b, c/A)^fr_{X_i}. ... The large type is isolated by the choice of i. ... Bounded diagram homogeneity gives an isomorphism A ≃ X carrying these anchors to themselves. Transport of approximation evaluations carries tp(b/A) to p."
- note: piece of `general_proposition_7_8_scheme`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The output of the matrix and shrinking steps of Proposition 7.8: at a level `κ` of any given
unbounded class, `X_i ≤ Y_i`, and a level-`λ` pair `A ≤ U` inside it with `X ≃ A` carrying `p` to
`tp(b/A)`; every `(b, c)` with `|c| ≤ θ` from `U` has an isolated tied-free lift to `X_i`. -/
theorem infra_78s_pair {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ T' : Set Cardinal.{u}, (∀ α, ∃ κ, α ≤ κ ∧ κ ∈ T') →
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ) (p : TupleOver K S W hμ X)
        (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.SatisfiesContinuityTied Cl p)) →
        ∃ (κ : Cardinal.{u}) (hκ : κ ∈ W.eligible), κ ∈ T' ∧ μ ≤ κ ∧
        ∃ (A U : W.Object μ hμ) (Xi Yi : W.Object κ hκ)
          (φ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
          (hφ : W.IsStructIso (X := X) (Y := A) φ)
          (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
          (hincl : W.permitted (X := A) (Y := U) incl)
          (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ Xi))
          (hfa : W.permitted (X := A) (Y := Xi) fa)
          (fu : SystemArrow K S (W.asSystem hμ U) (W.asSystem hκ Yi))
          (j : SystemArrow K S (W.asSystem hκ Xi) (W.asSystem hκ Yi))
          (hj : W.permitted (X := Xi) (Y := Yi) j)
          (b : p.idx → Occurrence K S (W.asSystem hμ U)),
          SystemArrow.comp incl fu = SystemArrow.comp fa j ∧
          SameGaloisType p (asTuple (SystemArrow.comp φ incl)
            (W.comp φ incl (W.structural_iso X A φ hφ) hincl) b) (Equiv.refl _) (Equiv.refl _) ∧
          ∀ {J : Type u} (c : J → Occurrence K S (W.asSystem hμ U)), #J ≤ θ →
            SameGaloisType (asTuple incl hincl (seqJoint b c))
              ((asTuple j hj (fu.mapOcc ∘ seqJoint b c)).restrict fa hfa)
              (Equiv.refl _) (Equiv.refl _) ∧
            General.IsTiedFreeMixed fa (asTuple incl hincl (seqJoint b c))
              (asTuple j hj (fu.mapOcc ∘ seqJoint b c)) (Equiv.refl _) ∧
            IsRelativelyIsolated (uIdx := p.idx) (cIdx := J)
              (asTuple j hj (fu.mapOcc ∘ seqJoint b c)) (Equiv.refl _) := by
  sorry

end
end AEC
