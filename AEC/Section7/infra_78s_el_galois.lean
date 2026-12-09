module

public import AEC.Section7.infra_78s_eb_engine
public import AEC.Section7.infra_78s_es_galois

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the mark keeps realizing p at a limit stage — the Galois type of b over X is unchanged when the pair X_a ≤ Y_a is moved into the union pair
- excerpt: aec.tex 2948 "with a single fixed b in all the upper objects"; 2944 "a realization b of the free lift of p"
- note: piece of `infra_78s_eb_limit`; the diagrams over small queries in X are preserved by the leg Y_a → Y_∞ (`infra_78s_es_galois`). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **The mark type at a union.** -/
theorem infra_78s_el_galois (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ, μ ∈ T → κ ∈ T → μ < κ → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible)
        {X : W.Object μ hμ} (p : TupleOver K S W hμ X), p.ν = μ → #p.idx < μ →
        ∀ {X0 Y0 Xu Yu : W.Object κ hκ}
          (ι0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ X0))
          (hι0 : W.permitted (X := X) (Y := X0) ι0)
          (j0 : SystemArrow K S (W.asSystem hκ X0) (W.asSystem hκ Y0))
          (hj0 : W.permitted (X := X0) (Y := Y0) j0)
          (b0 : p.idx → Occurrence K S (W.asSystem hκ Y0))
          (lX : SystemArrow K S (W.asSystem hκ X0) (W.asSystem hκ Xu))
          (hlX : W.permitted (X := X0) (Y := Xu) lX)
          (lY : SystemArrow K S (W.asSystem hκ Y0) (W.asSystem hκ Yu))
          (hlY : W.permitted (X := Y0) (Y := Yu) lY)
          (ju : SystemArrow K S (W.asSystem hκ Xu) (W.asSystem hκ Yu))
          (hju : W.permitted (X := Xu) (Y := Yu) ju),
          SystemArrow.comp j0 lY = SystemArrow.comp lX ju →
          SameGaloisType p ((asTuple j0 hj0 b0).restrict ι0 hι0) (Equiv.refl _) (Equiv.refl _) →
          SameGaloisType p ((asTuple ju hju (lY.mapOcc ∘ b0)).restrict (SystemArrow.comp ι0 lX)
            (W.comp _ _ hι0 hlX)) (Equiv.refl _) (Equiv.refl _) := by
  sorry

end
end AEC
