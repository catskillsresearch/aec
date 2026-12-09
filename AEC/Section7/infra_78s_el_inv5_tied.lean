module

public import AEC.Section7.infra_78s_eb_engine

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: invariant (5) at a limit stage for a bounded mark satisfying Definition 7.7
- excerpt: aec.tex 2973 "At limits use the working scheme's unions; Definition 7.7 preserves the marginal invariant."; 2928 "A bounded marginal type p satisfies the continuity condition used here if the following holds at every sufficiently closed eligible level to which p is freely lifted."
- note: piece of `infra_78s_el_inv5`; general-scheme counterpart of `infra_78_matrix_limit_step_def77` (Prop78General.lean). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Invariant (5) at a union, bounded mark with Definition 7.7.** -/
theorem infra_78s_el_inv5_tied (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (#p.idx ≤ θ ∧ General.SatisfiesContinuityTied Cl p) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (k : (Order.succ ρ).ord.ToType), Order.IsSuccLimit k →
        ∀ (C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k}) (Xu Yu : W.Object κ hκ)
          (lX : ∀ a, SystemArrow K S (W.asSystem hκ (C.st a).Xo) (W.asSystem hκ Xu))
          (lY : ∀ a, SystemArrow K S (W.asSystem hκ (C.st a).Yo) (W.asSystem hκ Yu))
          (ju : SystemArrow K S (W.asSystem hκ Xu) (W.asSystem hκ Yu))
          (hlX : ∀ a, W.permitted (X := (C.st a).Xo) (Y := Xu) (lX a))
          (hlY : ∀ a, W.permitted (X := (C.st a).Yo) (Y := Yu) (lY a))
          (hju : W.permitted (X := Xu) (Y := Yu) ju),
          (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fX (lX b) = lX a) →
          (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fY (lY b) = lY a) →
          (∀ a, SystemArrow.comp (C.st a).j (lY a) = SystemArrow.comp (lX a) ju) →
          (∀ x : Occurrence K S (W.asSystem hκ Xu), ∃ a y, (lX a).mapOcc y = x) →
          ∀ a0, General.IsTiedFreeMixed (SystemArrow.comp (C.st a0).ι (lX a0)) p
            (asTuple ju hju ((lY a0).mapOcc ∘ (C.st a0).b)) (Equiv.refl _) := by
  sorry

end
end AEC
