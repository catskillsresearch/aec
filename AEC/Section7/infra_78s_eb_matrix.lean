module

public import AEC.Section7.infra_78s_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the recursion proper — continuous pairs X_i ≤ Y_i (i < ρ⁺) from the seed, with bookkeeping sets and invariant (5), whose successor stages serve the at-most-λ requests of the preceding stage and carry the successor dichotomy
- excerpt: aec.tex 2948-2975 "We construct continuous pairs X_i ≤ Y_i (i ≤ ρ^+) at level κ, with a single fixed b in all the upper objects. ... At successor stages, process all at-most-λ lists in the current parameter sets. There are at most ρ^λ = ρ of them. Mixed Löwenheim--Skolem supplies the requested level-λ pairs. Lemma 6.9 supplies copies of each top list in the current base, at the test sizes below λ and with the displayed exception estimate. ... At any such stage, if some list d of length at most λ from S_i makes tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3. ... At other stages use compatible extensions and the bookkeeping closures. At limits use the working scheme's unions; Definition 7.7 preserves the marginal invariant."
- note: piece of `infra_78s_en_build`; general-scheme counterpart of the single-model MatrixEngine / MatrixOperators / RnextClosure / SuccessorStep / LimitStep. Interpretation (not a repair): "process all at-most-λ lists in the current parameter sets" is recorded as the successor clauses `BkSucc1` (Mixed Löwenheim–Skolem pairs) and `BkSucc2` (Lemma 6.9 copies over the new base) for the requests from `R_i, S_i`, served in `R_{i+1}, S_{i+1}`; this is all the cofinality argument (`infra_78s_eb_req1`, `infra_78s_eb_req2`) uses. Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

namespace General.Matrix78

variable {W : WorkingScheme K S} {μ κ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : TupleOver K S W hμ X}
  {seq : ApproximationSequence p} {ρ : Cardinal.{u}}

/-- **Successor bookkeeping, pairs** (aec.tex 2969 "At successor stages, process all at-most-λ lists
in the current parameter sets ... Mixed Löwenheim--Skolem supplies the requested level-λ pairs"):
at-most-λ sets from `R_i, S_i` are held, after moving to the successor `k`, by a level-λ pair
`A ≤ V` of `X_k ≤ Y_k` with `A ⊆ R_k`, `V ⊆ S_k`. -/
def BkSucc1 (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType) : Prop :=
  ∀ k (hk : i ⋖ k) (A0 : Set (Occurrence K S (W.asSystem hκ (M.Xs i))))
    (B0 : Set (Occurrence K S (W.asSystem hκ (M.Ys i)))),
    A0 ⊆ M.R i → B0 ⊆ M.Sb i → #A0 ≤ μ → #B0 ≤ μ →
    ∃ (A V : W.Object μ hμ)
      (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ (M.Xs k)))
      (fv : SystemArrow K S (W.asSystem hμ V) (W.asSystem hκ (M.Ys k)))
      (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ V)),
      W.permitted (X := A) (Y := M.Xs k) fa ∧ W.permitted (X := V) (Y := M.Ys k) fv ∧
      W.permitted (X := A) (Y := V) incl ∧
      SystemArrow.comp incl fv = SystemArrow.comp fa (M.j k) ∧
      (M.stX i k hk.le).mapOcc '' A0 ⊆ Set.range fa.mapOcc ∧
      (M.stY i k hk.le).mapOcc '' B0 ⊆ Set.range fv.mapOcc ∧
      Set.range fa.mapOcc ⊆ M.R k ∧ Set.range fv.mapOcc ⊆ M.Sb k

/-- **Successor bookkeeping, copies** (aec.tex 2969 "Lemma 6.9 supplies copies of each top list in
the current base, at the test sizes below λ and with the displayed exception estimate"): every list
of length at most `λ` from `S_i`, moved to the successor `k`, has at least `λ` copies inside `R_k`
computing its type over `X_k` on tests of size below `λ`, with the exception estimate. -/
def BkSucc2 (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType) : Prop :=
  ∀ k (hk : i ⋖ k) {J : Type u} (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ μ →
    (∀ a, d a ∈ M.Sb i) →
    ∃ (κI : Type u) (fam : κI → J → Occurrence K S (W.asSystem hκ (M.Xs k))),
      μ ≤ #κI ∧ #(κI × J) < κ ∧ (∀ l a, fam l a ∈ M.R k) ∧
      ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ (M.Xs k))), #ι < μ →
        #{l : κI // ¬ W.DiagramEq (X := M.Ys k) (Y := M.Xs k)
          (typeJoint (p := asTuple (M.j k) (M.j_arrow k) ((M.stY i k hk.le).mapOcc ∘ d)) Z)
          (seqJoint (fam l) Z)} ≤ #ι + ℵ₀

end General.Matrix78

/-- **The recursion proper.** From the seed, a matrix whose successor stages serve the requests of
the preceding stage and carry the successor dichotomy. -/
theorem infra_78s_eb_matrix {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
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
            ∀ i, M.BkSucc1 i ∧ M.BkSucc2 i ∧ M.Dich i := by
  sorry

end
end AEC
