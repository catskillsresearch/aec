module

public import AEC.Section7.infra_78s_matrix
public import AEC.Section7.GeneralPresentationF
public import AEC.Section7.GeneralIsolation

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the final union of the matrix ("In the final union, the tuple (b, d) has length at most λ < ρ^+")
- excerpt: aec.tex 2973-2983 "At limits use the working scheme's unions ... All these unions have size κ, since ρ^+ < κ. ... In the final union, the tuple (b, d) has length at most λ < ρ^+. Local character makes its type free from some X_j."
- note: piece of `infra_78s_stage`; general-scheme counterpart of `infra_78_limit_pair_gen` over the whole ρ⁺-chain (`infra_78_matrix_eventually_free`). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The final union of the matrix.** The `ρ⁺`-chains `X_i`, `Y_i` have unions `X_∞ ≤ Y_∞` at
level `κ` (working-scheme unions, `ρ⁺ < κ`), with the squares commuting and `X_∞` covered by the
stages. -/
theorem infra_78s_st_union {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} (hρ : ℵ₀ ≤ ρ) (hρκ : Order.succ ρ < κ)
    {X : W.Object μ hμ} {p : TupleOver K S W hμ X} {seq : ApproximationSequence p}
    (M : General.Matrix78 W hμ hκ X p seq ρ) :
    ∃ (Xu Yu : W.Object κ hκ)
      (lX : ∀ i, SystemArrow K S (W.asSystem hκ (M.Xs i)) (W.asSystem hκ Xu))
      (lY : ∀ i, SystemArrow K S (W.asSystem hκ (M.Ys i)) (W.asSystem hκ Yu))
      (ju : SystemArrow K S (W.asSystem hκ Xu) (W.asSystem hκ Yu)),
      (∀ i, W.permitted (X := M.Xs i) (Y := Xu) (lX i)) ∧
      (∀ i, W.permitted (X := M.Ys i) (Y := Yu) (lY i)) ∧
      W.permitted (X := Xu) (Y := Yu) ju ∧
      (∀ i k (h : i ≤ k), SystemArrow.comp (M.stX i k h) (lX k) = lX i) ∧
      (∀ i k (h : i ≤ k), SystemArrow.comp (M.stY i k h) (lY k) = lY i) ∧
      (∀ i, SystemArrow.comp (M.j i) (lY i) = SystemArrow.comp (lX i) ju) ∧
      (∀ x : Occurrence K S (W.asSystem hκ Xu), ∃ i y, (lX i).mapOcc y = x) := by
  sorry

end
end AEC
