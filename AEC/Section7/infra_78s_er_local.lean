module

public import AEC.Section7.infra_78s_eb_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: local character at a matrix stage of cofinality > λ: a list of length at most λ from an earlier top has its actual type over X_i free from some earlier stage, and from every later stage up to i
- excerpt: aec.tex 2969 "At a limit i of cofinality greater than λ, every requested list was contained at an earlier stage. Local character applied to that list, whose length is at most λ < cf(i), says that its actual type over X_i is free from some earlier stage."
- note: piece of `infra_78s_eb_req2`; the stage-`i` counterpart of `infra_78s_st_free` (which works over the final union): Proposition 6.13 (`infra_613s_local`) on the chain below `i` (continuous by `contX`), then base monotonicity (`infra_78s_tied_base_mono`). The level κ is drawn from an eligible subclass (local character at κ). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Local character at a stage of cofinality `> λ`.** -/
theorem infra_78s_er_local {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → Order.succ ρ < κ →
        ∀ {X : W.Object μ hμ} {p : TupleOver K S W hμ X} {seq : ApproximationSequence p}
          (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType),
          μ < General.stageCof78 i → ∀ (j0 : (Order.succ ρ).ord.ToType) (hj0 : j0 < i)
          {J : Type u} (v : J → Occurrence K S (W.asSystem hκ (M.Ys j0))), #J ≤ μ →
          ∃ j1, j0 ≤ j1 ∧ j1 < i ∧ ∀ k (h1 : j1 ≤ k) (h2 : k ≤ i),
            General.IsTiedFree (M.stX k i h2)
              ((asTuple (M.j i) (M.j_arrow i) ((M.stY j0 i hj0.le).mapOcc ∘ v)).restrict
                (M.stX k i h2) (M.stX_arrow k i h2))
              (asTuple (M.j i) (M.j_arrow i) ((M.stY j0 i hj0.le).mapOcc ∘ v)) (Equiv.refl _) := by
  sorry

end
end AEC
