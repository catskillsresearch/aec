module

public import AEC.Section7.infra_78s_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the recursion — continuous pairs X_i ≤ Y_i (i < ρ⁺) from the seed, with bookkeeping sets, invariant (5), closure requirements 1, 2 and the successor dichotomy at every stage of cofinality > λ
- excerpt: aec.tex 2948-2975 "We construct continuous pairs X_i ≤ Y_i (i ≤ ρ^+) at level κ, with a single fixed b in all the upper objects. ... At successor stages, process all at-most-λ lists in the current parameter sets. There are at most ρ^λ = ρ of them. Mixed Löwenheim--Skolem supplies the requested level-λ pairs. Lemma 6.9 supplies copies of each top list in the current base ... Close the sets under these operations for λ^+ steps ... At a limit i of cofinality greater than λ, every requested list was contained at an earlier stage. Local character ... This proves both requirements at the indicated limits. At any such stage, if some list d of length at most λ from S_i makes tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3. ... By type-identifying amalgamation, extend Y_i into a common Y_{i+1} ... Transitivity preserves (5). At other stages use compatible extensions and the bookkeeping closures. At limits use the working scheme's unions; Definition 7.7 preserves the marginal invariant."
- note: piece of `infra_78s_engine`; general-scheme counterpart of the single-model MatrixEngine / MatrixOperators / RnextClosure / RecursionOutputs / Bookkeeping / SuccessorStep / LimitStep. The level κ is drawn from an eligible subclass (Lemma 6.9, Proposition 7.3, local character and Definition 7.7 at κ). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The recursion.** From the seed, the matrix exists with closure requirements 1, 2 and the
successor dichotomy at every stage of cofinality `> λ`. -/
theorem infra_78s_en_build {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.SatisfiesContinuityTied Cl p)) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (X0 Y0 : W.Object κ hκ)
          (ι0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ X0))
          (hι0 : W.permitted (X := X) (Y := X0) ι0)
          (j0 : SystemArrow K S (W.asSystem hκ X0) (W.asSystem hκ Y0))
          (hj0 : W.permitted (X := X0) (Y := Y0) j0)
          (b0 : p.idx → Occurrence K S (W.asSystem hκ Y0)),
          SameGaloisType p ((asTuple j0 hj0 b0).restrict ι0 hι0) (Equiv.refl _) (Equiv.refl _) →
          General.IsTiedFreeMixed ι0 p (asTuple j0 hj0 b0) (Equiv.refl _) →
          ∃ M : General.Matrix78 W hμ hκ X p seq ρ,
            ∀ i, μ < General.stageCof78 i → M.Req1 i ∧ M.Req2 i ∧ M.Dich i := by
  sorry

end
end AEC
