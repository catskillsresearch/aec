module

public import AEC.Section7.infra_78s_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the θ⁺-chain of level-λ pairs A_α ≤ U_α inside R_i, S_i and its union A ≤ U, with bounded copies of every (b, c) inside A
- excerpt: aec.tex 2987-2995 "Construct increasing pairs A_α ≤ U_α (α < θ^+) of level-λ subobjects inside R_i, S_i. Keep I_p in every base and b in every top. At successor stage α + 1, take a tuple enumerating U_α. By the second closure requirement it has λ approximation copies in R_i. Include every coordinate of these copies in A_{α+1}, and include A_α, U_α in the next pair, using the first closure requirement. The requests have cardinality λ. At proper limits take unions; the upper bound clause into X_i, Y_i keeps them strong there. ... Both unions are level-λ objects, and the common upper bound clause gives A ≤ U. Let c have length at most θ in U. Regularity of θ^+ puts (b, c) inside some U_α. The next base contains λ copies of its type over X_i, with the exception estimates above. For any fixed sufficient testing arity below λ, select a bounded subsequence longer than that arity's exception bound."
- note: piece of `infra_78s_shrink`; general-scheme counterpart of the single-model ThetaShrink.lean. Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The θ⁺-chain of pairs and its union.** -/
theorem infra_78s_sh_build {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (κ ρ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        #p.idx ≤ θ →
        ∀ (seq : ApproximationSequence p) (M : General.Matrix78 W hμ hκ X p seq ρ) i,
          μ < General.stageCof78 i → M.Req1 i → M.Req2 i →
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
            Set.range fu.mapOcc ⊆ M.Sb i ∧
            ∀ {J : Type u} (c : J → Occurrence K S (W.asSystem hμ U)), #J ≤ θ →
              ∀ τ, τ < μ → ∃ (κI : Type u) (fam : κI → p.idx ⊕ J → Occurrence K S (W.asSystem hμ A)),
                τ + ℵ₀ < #κI ∧ #(κI × (p.idx ⊕ J)) < μ ∧
                ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ (M.Xs i))), #ι ≤ τ →
                  #{k : κI // ¬ W.DiagramEq (X := M.Ys i) (Y := M.Xs i)
                    (typeJoint (p := asTuple (M.j i) (M.j_arrow i) (fu.mapOcc ∘ seqJoint b c)) Z)
                    (seqJoint (fa.mapOcc ∘ fam k) Z)} ≤ #ι + ℵ₀ := by
  sorry

end
end AEC
