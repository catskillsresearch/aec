module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.infra_10_7_st_defs

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: AEC/Section10/text.md:82
- step: Their diagrams on Z are consequently equal. The bounded testing theorem gives equality over B.
- note: uniqueness clause of Proposition 10.6 (aec.tex 4070), last step: two singletons over the pointed base whose joint diagrams with every test Z ⊆ B of the uniform comparison size g(ℵ₀)+LS(K) (< λ₀) agree have the same type over B.
- excerpt: For a pointed model B at such a level, $ p_{0} $ has a unique nonalgebraic extension $ p^{B} $ over B; it is its free lift. This family lifts freely along pointed arrows, including the permitted mixed arrows. Naming further bounded data of a fixed diagram within the base does not change type computation over the whole base.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_6_pB_testing (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (W : WorkingScheme K oneVertexShape.{u}) (hW : IsWorkingPackage W)
    (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) (hPS : C.IsPointedScheme) :
    ∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
      (q₁ q₂ : TupleOver K oneVertexShape.{u} W hμ B) (e : q₁.idx ≃ q₂.idx),
      Nonempty (q₁.idx ≃ PUnit.{u + 1}) → q₁.ν = μ → q₂.ν = μ →
      q₁.NonAlg → q₂.NonAlg → q₁.ExtendsP0 D C → q₂.ExtendsP0 D C →
      (∀ (β : Type u), #β ≤ (singleModelData_of_categorical K).g aleph0 + ls K →
        ∀ (Z : β → ((W.asSystem hμ B).obj PUnit.unit).carrier) (i : q₁.idx),
          JointAgree (singleModelData_of_categorical K).D D.lam0
            (fun _ : Fin 1 => (q₁.val i).2) (fun _ : Fin 1 => (q₂.val (e i)).2)
            (q₁.incl.onVertex PUnit.unit ∘ Z) (q₂.incl.onVertex PUnit.unit ∘ Z)) →
      SameGaloisType q₁ q₂ e (Equiv.refl q₂.idx) := by
  sorry

end
end AEC
