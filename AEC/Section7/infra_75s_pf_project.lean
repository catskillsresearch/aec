module

public import AEC.Section7.GeneralPackage

/-!
- result: Proposition 7.5 (3), arbitrary working scheme
- step: symmetry and projection give the free evaluation of x on every bounded test from Y
- excerpt: aec.tex 2904 "Symmetry and projection give the free evaluation of x on every bounded test c from Y."
- note: piece of `general_proposition_7_5_scheme_product_free`; general form of `infra_75_eval_project`. Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Step (iv) of Proposition 7.5(3) (any scheme).** -/
theorem infra_75s_pf_project {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {X Y : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (hf : W.permitted (X := X) (Y := Y) f) {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem hμ Y)),
        #bIdx < μ → AllDominated f hf bIdx b →
      ∀ x : TupleOver K S W hμ Y, x.ν = μ → #x.idx < μ →
        General.IsProductTied (x.restrict f hf) (General.infra_75_markOver f hf x b)
          (General.infra_75_jointOver f hf x b) (Equiv.refl _) →
        (∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ Y)), #β < μ →
          General.IsProductTied (x.restrict f hf) (General.infra_75_markOver f hf x (Sum.elim b Z))
            (General.infra_75_jointOver f hf x (Sum.elim b Z)) (Equiv.refl _)) →
        (∀ (qB : TupleOver K S W hμ Y) (eB : (x.restrict f hf).idx ≃ qB.idx), qB.ν = μ →
          General.IsTiedFreeMixed f (x.restrict f hf) qB eB →
          ∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ Y)), #β < μ →
            W.DiagramEq (X := qB.host) (Y := x.host)
              (General.infra_612_anchored eB qB.incl qB.val Z)
              (General.infra_612_anchored (Equiv.refl x.idx) x.incl x.val Z)) := by
  sorry

end
end AEC
