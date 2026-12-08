module

public import AEC.Section7.infra_78s_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the θ⁺-chain of level-λ pairs A_α ≤ U_α inside R_i, S_i, with copies of every bounded list from the chain inside the chain
- excerpt: aec.tex 2987-2995 "Construct increasing pairs A_α ≤ U_α (α < θ^+) of level-λ subobjects inside R_i, S_i. Keep I_p in every base and b in every top. At successor stage α + 1, take a tuple enumerating U_α. By the second closure requirement it has λ approximation copies in R_i. Include every coordinate of these copies in A_{α+1}, and include A_α, U_α in the next pair, using the first closure requirement. The requests have cardinality λ. ... Let c have length at most θ in U. Regularity of θ^+ puts (b, c) inside some U_α. The next base contains λ copies of its type over X_i, with the exception estimates above."
- note: piece of `infra_78s_sh_build`. The pairs are recorded with their arrows into X_i ≤ Y_i and increasing images (the union is taken in `infra_78s_sb_union`); the copies clause is stated for every list of length ≤ θ whose entries lie in the images of the chain ("Regularity of θ^+ puts (b, c) inside some U_α"). Interpretation (not a repair): lists with repeated entries are handled by enumerating `U_α × Θ` (`|Θ| = λ`), so that every bounded list is an injective sub-list of a requested one (the single-model repetition lists, `infra_78_bkRep`). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The θ⁺-chain of pairs.** -/
theorem infra_78s_sb_chain {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} {X : W.Object μ hμ}
    {p : TupleOver K S W hμ X} (θ : Cardinal.{u}) (hθ : ℵ₀ ≤ θ) (hθμ : θ < μ)
    (hidx : #p.idx ≤ θ) (seq : ApproximationSequence p) (M : General.Matrix78 W hμ hκ X p seq ρ)
    (i : (Order.succ ρ).ord.ToType) (h1 : M.Req1 i) (h2 : M.Req2 i) :
    ∃ (A U : (Order.succ θ).ord.ToType → W.Object μ hμ)
      (fa : ∀ α, SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hκ (M.Xs i)))
      (fu : ∀ α, SystemArrow K S (W.asSystem hμ (U α)) (W.asSystem hκ (M.Ys i)))
      (incl : ∀ α, SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hμ (U α))),
      (∀ α, W.permitted (X := A α) (Y := M.Xs i) (fa α)) ∧
      (∀ α, W.permitted (X := U α) (Y := M.Ys i) (fu α)) ∧
      (∀ α, W.permitted (X := A α) (Y := U α) (incl α)) ∧
      (∀ α, SystemArrow.comp (incl α) (fu α) = SystemArrow.comp (fa α) (M.j i)) ∧
      (∀ α β, α ≤ β → Set.range (fa α).mapOcc ⊆ Set.range (fa β).mapOcc) ∧
      (∀ α β, α ≤ β → Set.range (fu α).mapOcc ⊆ Set.range (fu β).mapOcc) ∧
      (∀ α, Set.range (fu α).mapOcc ⊆ M.Sb i) ∧
      (∀ α a k, ∃ y, (fa α).mapOcc y = (M.ι i).mapOcc (seq.family a k)) ∧
      (∀ α a, ∃ y, (fu α).mapOcc y = M.b i a) ∧
      ∀ {J : Type u} (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ θ →
        (∀ a, ∃ α y, (fu α).mapOcc y = d a) →
        ∃ (κI : Type u) (fam : κI → J → Occurrence K S (W.asSystem hκ (M.Xs i))),
          μ ≤ #κI ∧ (∀ k a, ∃ α y, (fa α).mapOcc y = fam k a) ∧
          ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ (M.Xs i))), #ι < μ →
            #{k : κI // ¬ W.DiagramEq (X := M.Ys i) (Y := M.Xs i)
              (typeJoint (p := asTuple (M.j i) (M.j_arrow i) d) Z) (seqJoint (fam k) Z)} ≤
              #ι + ℵ₀ := by
  sorry

end
end AEC
