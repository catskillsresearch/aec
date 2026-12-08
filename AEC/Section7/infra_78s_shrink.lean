module

public import AEC.Section7.infra_78s_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: shrink — level-λ pair A ≤ U inside X_i ≤ Y_i containing I_p and b, with freeness and
  isolation transferred to A
- excerpt: aec.tex 2985-2999 "We next shrink, and this step must preserve freeness for the tuples
  on which isolation will be transferred. Construct increasing pairs ... A = ⋃_{α<θ^+} A_α,
  U = ⋃_{α<θ^+} U_α. Because λ is strong limit and θ < λ, we have θ^+ < λ. Both unions are
  level-λ objects, and the common upper bound clause gives A ≤ U. Let c have length at most θ in
  U. ... The majority characterization of free extension now says that
  tp(b, c/X_i) = tp(b, c/A)^fr_{X_i}. ... The large type is isolated by the choice of i. Its
  uniform fragment has size at most h(|b,c| + ℵ_0) < λ, so Lemma 7.6 gives isolation over A."
- note: piece of `infra_78s_pair`; general-scheme counterpart of `infra_78_isolation_over_A`
  (ThetaShrink.lean, IsolationTransfer.lean).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Shrink.** -/
theorem infra_78s_shrink {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (κ ρ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        #p.idx ≤ θ →
        ∀ (seq : ApproximationSequence p) (M : General.Matrix78 W hμ hκ X p seq ρ) i,
          μ < General.stageCof78 i → M.Req1 i → M.Req2 i → M.Isolated i →
          ∃ (A U : W.Object μ hμ)
            (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
            (hincl : W.permitted (X := A) (Y := U) incl)
            (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ (M.Xs i)))
            (hfa : W.permitted (X := A) (Y := M.Xs i) fa)
            (fu : SystemArrow K S (W.asSystem hμ U) (W.asSystem hκ (M.Ys i)))
            (hfu : W.permitted (X := U) (Y := M.Ys i) fu)
            (b : p.idx → Occurrence K S (W.asSystem hμ U)),
            SystemArrow.comp incl fu = SystemArrow.comp fa (M.j i) ∧
            (∀ a k, ∃ y, fa.mapOcc y = (M.ι i).mapOcc (seq.family a k)) ∧
            (∀ a, fu.mapOcc (b a) = M.b i a) ∧
            ∀ {J : Type u} (c : J → Occurrence K S (W.asSystem hμ U)), #J ≤ θ →
              SameGaloisType (asTuple incl hincl (seqJoint b c))
                ((asTuple (M.j i) (M.j_arrow i) (fu.mapOcc ∘ seqJoint b c)).restrict fa hfa)
                (Equiv.refl _) (Equiv.refl _) ∧
              General.IsTiedFreeMixed fa (asTuple incl hincl (seqJoint b c))
                (asTuple (M.j i) (M.j_arrow i) (fu.mapOcc ∘ seqJoint b c)) (Equiv.refl _) ∧
              IsRelativelyIsolated (uIdx := p.idx) (cIdx := J)
                (asTuple (M.j i) (M.j_arrow i) (fu.mapOcc ∘ seqJoint b c)) (Equiv.refl _) := by
  sorry

end
end AEC
