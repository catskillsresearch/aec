module

public import AEC.Section7.GeneralPackage

/-!
- result: Proposition 7.5 (3), arbitrary working scheme
- step: x has product over X with (b, c) for every bounded c from Y
- excerpt: aec.tex 2904 "use symmetry and the definition of product to choose a model W ≥ X containing x over which b is free from X. Type-identifying amalgamation brings W and the actual coupling into a common extension, identifying x and b over X. For every bounded c in Y, Lemma 7.2 says that (b, c)/W is free from X. Hence x and (b, c) have product over X."
- note: piece of `general_proposition_7_5_scheme_product_free`; general form of `infra_75_eval_product`. Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Steps (i)–(iii) of Proposition 7.5(3) (any scheme).** -/
theorem infra_75s_pf_product {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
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
            (General.infra_75_jointOver f hf x (Sum.elim b Z)) (Equiv.refl _)) := by
  sorry

end
end AEC
