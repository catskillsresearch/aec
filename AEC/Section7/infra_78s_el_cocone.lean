module

public import AEC.Section7.infra_78s_eb_engine
public import AEC.Section7.GeneralPresentationF

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the union pair at a limit stage — working-scheme unions of the chains X_a and Y_a (a below the limit) with compatible, jointly covering legs and the union arrow X_∞ → Y_∞
- excerpt: aec.tex 2973-2975 "At limits use the working scheme's unions ... All these unions have size κ, since ρ^+ < κ."
- note: piece of `infra_78s_eb_limit`; general-scheme counterpart of the single-model `infra_78_limit_pair` (LimitStep.lean). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {μ κ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : TupleOver K S W hμ X}
  {seq : ApproximationSequence p} {ρ : Cardinal.{u}}

/-- **The union pair at a limit stage.** -/
theorem infra_78s_el_cocone (hW : IsWorkingPackage W) (hρ : ℵ₀ ≤ ρ) (hρκ : Order.succ ρ < κ)
    {k : (Order.succ ρ).ord.ToType} (hk : Order.IsSuccLimit k)
    (C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k}) :
    ∃ (Xu Yu : W.Object κ hκ)
      (lX : ∀ a, SystemArrow K S (W.asSystem hκ (C.st a).Xo) (W.asSystem hκ Xu))
      (lY : ∀ a, SystemArrow K S (W.asSystem hκ (C.st a).Yo) (W.asSystem hκ Yu))
      (ju : SystemArrow K S (W.asSystem hκ Xu) (W.asSystem hκ Yu)),
      (∀ a, W.permitted (X := (C.st a).Xo) (Y := Xu) (lX a)) ∧
      (∀ a, W.permitted (X := (C.st a).Yo) (Y := Yu) (lY a)) ∧
      W.permitted (X := Xu) (Y := Yu) ju ∧
      (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fX (lX b) = lX a) ∧
      (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fY (lY b) = lY a) ∧
      (∀ a, SystemArrow.comp (C.st a).j (lY a) = SystemArrow.comp (lX a) ju) ∧
      (∀ x : Occurrence K S (W.asSystem hκ Xu), ∃ a y, (lX a).mapOcc y = x) ∧
      (∀ x : Occurrence K S (W.asSystem hκ Yu), ∃ a y, (lY a).mapOcc y = x) := by
  sorry

end
end AEC
