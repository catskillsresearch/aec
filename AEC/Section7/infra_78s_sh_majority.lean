module

public import AEC.Section7.GeneralPackage

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the majority characterization of free extension, mixed level (tp(b, c/X_i) = tp(b, c/A)^fr_{X_i})
- excerpt: aec.tex 2995-2997 "These copies are inside A and compute the actual large-base type. The majority characterization of free extension now says that tp(b, c/X_i) = tp(b, c/A)^fr_{X_i}. Explicitly, move a large-base query into A over the selected copies and over canonical approximations for the small type. Choose an index outside the exception sets for the query and its moved copy. The actual answer therefore equals the small free evaluation. The testing theorem identifies the whole type. The bounds needed for this argument are below λ, since |b, c| ≤ θ."
- note: piece of `infra_78s_shrink`; general-scheme counterpart of `infra_78_isolation_over_A`'s freeness step (IsolationTransfer.lean). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Majority characterization (mixed level).** A tuple over `X_i` (level `κ`) whose type is
computed, on every test of each size `τ < λ`, by a bounded family of copies inside a level-`λ`
`A → X_i` (with `|Z| + ℵ₀` exceptions) is the tied free lift of its type over `A`. -/
theorem infra_78s_sh_majority {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} (hμκ : μ ≤ κ)
    {A U : W.Object μ hμ} {Xi Yi : W.Object κ hκ}
    (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
    (hincl : W.permitted (X := A) (Y := U) incl)
    (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ Xi))
    (hfa : W.permitted (X := A) (Y := Xi) fa)
    (fu : SystemArrow K S (W.asSystem hμ U) (W.asSystem hκ Yi))
    (hfu : W.permitted (X := U) (Y := Yi) fu)
    (j : SystemArrow K S (W.asSystem hκ Xi) (W.asSystem hκ Yi))
    (hj : W.permitted (X := Xi) (Y := Yi) j)
    (hsq : SystemArrow.comp incl fu = SystemArrow.comp fa j) {N : Type u}
    (v : N → Occurrence K S (W.asSystem hμ U)) (hN : #N < μ)
    (hcop : ∀ τ, τ < μ → ∃ (κI : Type u) (fam : κI → N → Occurrence K S (W.asSystem hμ A)),
      τ + ℵ₀ < #κI ∧ #(κI × N) < μ ∧
      ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ Xi)), #ι ≤ τ →
        #{k : κI // ¬ W.DiagramEq (X := Yi) (Y := Xi)
          (typeJoint (p := asTuple j hj (fu.mapOcc ∘ v)) Z)
          (seqJoint (fa.mapOcc ∘ fam k) Z)} ≤ #ι + ℵ₀) :
    General.IsTiedFreeMixed fa (asTuple incl hincl v) (asTuple j hj (fu.mapOcc ∘ v))
      (Equiv.refl _) := by
  sorry

end
end AEC
