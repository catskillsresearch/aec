module

public import AEC.Section7.infra_78s_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: homogeneity return — A ≃ X carrying tp(b/A) to p
- excerpt: aec.tex 2999-3001 "Finally, I_p still determines the marginal on b: it did so at X_0,
  the matrix preserved its free lift, and the same approximation answers hold on restriction to
  A. Bounded diagram homogeneity gives an isomorphism A ≃ X carrying these anchors to themselves.
  Transport of approximation evaluations carries tp(b/A) to p."
- note: piece of `infra_78s_pair`; general-scheme counterpart of
  `infra_78_marginal_identify_level` (MarginalAnchor.lean).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Homogeneity return.** -/
theorem infra_78s_return {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (κ ρ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible), μ ≤ κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        #p.idx ≤ θ → p.ν = μ →
        ∀ (seq : ApproximationSequence p), General.Determines78 seq →
        ∀ (M : General.Matrix78 W hμ hκ X p seq ρ) i (A U : W.Object μ hμ)
          (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
          (hincl : W.permitted (X := A) (Y := U) incl)
          (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ (M.Xs i)))
          (hfa : W.permitted (X := A) (Y := M.Xs i) fa)
          (fu : SystemArrow K S (W.asSystem hμ U) (W.asSystem hκ (M.Ys i)))
          (hfu : W.permitted (X := U) (Y := M.Ys i) fu)
          (b : p.idx → Occurrence K S (W.asSystem hμ U)),
          SystemArrow.comp incl fu = SystemArrow.comp fa (M.j i) →
          (∀ a k, ∃ y, fa.mapOcc y = (M.ι i).mapOcc (seq.family a k)) →
          (∀ a, fu.mapOcc (b a) = M.b i a) →
          ∃ (φ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
            (hφ : W.IsStructIso (X := X) (Y := A) φ),
            SameGaloisType p (asTuple (SystemArrow.comp φ incl)
              (W.comp φ incl (W.structural_iso X A φ hφ) hincl) b) (Equiv.refl _) (Equiv.refl _) := by
  sorry

end
end AEC
