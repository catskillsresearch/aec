module

public import AEC.Section7.infra_78s_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: one step of the θ⁺-chain: a level-λ pair inside R_i, S_i holding the requested sets, with λ copies in its base of every bounded list from the requested top set
- excerpt: aec.tex 2988-2990 "At successor stage α + 1, take a tuple enumerating U_α. By the second closure requirement it has λ approximation copies in R_i. Include every coordinate of these copies in A_{α+1}, and include A_α, U_α in the next pair, using the first closure requirement. The requests have cardinality λ."
- note: piece of `infra_78s_sb_chain`. Planned proof: closure requirement 2 on the list enumerating `B0 × Θ` (`|Θ| = λ`; every bounded list from `B0`, repetitions allowed, is an injective sub-list of it), cut to λ copies; closure requirement 1 on `A0 ∪` (their coordinates) and `B0`. Interpretation (not a repair): the requested sets are arbitrary at-most-λ subsets of R_i, S_i (at a successor they are A_α ∪ I_p and U_α ∪ b; the chain also applies the step at limits, to the union of the earlier images, which the paper's "At proper limits take unions" then contains). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- A level-`λ` pair `A ≤ V` inside a level-`κ` pair `X_i ≤ Y_i`, with images inside the
bookkeeping sets `R_i`, `S_i` ("level-λ subobjects inside R_i, S_i"). -/
structure General.SbPair78 (W : WorkingScheme K S) {μ κ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    {hκ : κ ∈ W.eligible} {Xi Yi : W.Object κ hκ}
    (j : SystemArrow K S (W.asSystem hκ Xi) (W.asSystem hκ Yi))
    (R : Set (Occurrence K S (W.asSystem hκ Xi))) (Sb : Set (Occurrence K S (W.asSystem hκ Yi))) where
  A : W.Object μ hμ
  V : W.Object μ hμ
  fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ Xi)
  fv : SystemArrow K S (W.asSystem hμ V) (W.asSystem hκ Yi)
  incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ V)
  hfa : W.permitted (X := A) (Y := Xi) fa
  hfv : W.permitted (X := V) (Y := Yi) fv
  hincl : W.permitted (X := A) (Y := V) incl
  sq : SystemArrow.comp incl fv = SystemArrow.comp fa j
  rA : Set.range fa.mapOcc ⊆ R
  rV : Set.range fv.mapOcc ⊆ Sb

/-- **One step of the θ⁺-chain.** -/
theorem infra_78s_sb_step {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} {X : W.Object μ hμ}
    {p : TupleOver K S W hμ X} (θ : Cardinal.{u}) (hθ : ℵ₀ ≤ θ) (hθμ : θ < μ)
    (seq : ApproximationSequence p) (M : General.Matrix78 W hμ hκ X p seq ρ)
    (i : (Order.succ ρ).ord.ToType) (h1 : M.Req1 i) (h2 : M.Req2 i)
    (A0 : Set (Occurrence K S (W.asSystem hκ (M.Xs i))))
    (B0 : Set (Occurrence K S (W.asSystem hκ (M.Ys i))))
    (hA : A0 ⊆ M.R i) (hB : B0 ⊆ M.Sb i) (hcA : #A0 ≤ μ) (hcB : #B0 ≤ μ) :
    ∃ P : General.SbPair78 W hμ (M.j i) (M.R i) (M.Sb i),
      A0 ⊆ Set.range P.fa.mapOcc ∧ B0 ⊆ Set.range P.fv.mapOcc ∧
      ∀ {J : Type u} (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ θ →
        (∀ a, d a ∈ B0) →
        ∃ (κI : Type u) (fam : κI → J → Occurrence K S (W.asSystem hκ (M.Xs i))),
          μ ≤ #κI ∧ (∀ k a, fam k a ∈ Set.range P.fa.mapOcc) ∧
          ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ (M.Xs i))), #ι < μ →
            #{k : κI // ¬ W.DiagramEq (X := M.Ys i) (Y := M.Xs i)
              (typeJoint (p := asTuple (M.j i) (M.j_arrow i) d) Z) (seqJoint (fam k) Z)} ≤
              #ι + ℵ₀ := by
  sorry

end
end AEC
