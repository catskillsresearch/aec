module

public import AEC.Section7.GeneralPackage

/-!
- result: Proposition 7.5 (1), arbitrary working scheme
- step: one step of the copy construction
- excerpt: aec.tex 2900 "Suppose the image of c_n has already been chosen with the correct full type over X. Let Z_{n+1} ⊆ X isolate tp(b, c_{n+1}/X). The old image and the source list have the same diagram over Z_{n+1}. Saturation in N extends this bounded match to (b, c_{n+1}, Z_{n+1}). Relative isolation makes its full type over X correct."
- note: piece of `infra_75s_embed_same`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Recursion step (Prop 7.5 proof, aec.tex 2900).** At closed levels, if `Y` is
all-dominated over `X + b` and the image `d` of a bounded list `c` in a level-`μ` extension `N`
has the correct full type over `X` jointly with `b ↦ b'`, then `d` extends to an image `d'` of
any larger bounded list `c'`, again with the correct full type. -/
theorem infra_75s_es_step {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (hf : W.permitted (X := X) (Y := Y) f) {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem hμ Y)), #bIdx < μ →
        AllDominated f hf bIdx b →
        ∀ (N : W.Object μ hμ)
          (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N))
          (hg : W.permitted (X := X) (Y := N) g)
          (b' : bIdx → Occurrence K S (W.asSystem hμ N)) {α β : Type u}
          (c : α → Occurrence K S (W.asSystem hμ Y)) (c' : β → Occurrence K S (W.asSystem hμ Y))
          (e : α → β), (∀ i, c' (e i) = c i) → #β < μ →
          ∀ d : α → Occurrence K S (W.asSystem hμ N),
          SameGaloisType (asTuple f hf (seqJoint b c))
            (⟨μ, hμ, N, g, hg, bIdx ⊕ α, seqJoint b' d⟩ : TupleOver K S W hμ X)
            (Equiv.refl _) (Equiv.refl _) →
          ∃ d' : β → Occurrence K S (W.asSystem hμ N), (∀ i, d' (e i) = d i) ∧
            SameGaloisType (asTuple f hf (seqJoint b c'))
              (⟨μ, hμ, N, g, hg, bIdx ⊕ β, seqJoint b' d'⟩ : TupleOver K S W hμ X)
              (Equiv.refl _) (Equiv.refl _) := by
  sorry

end
end AEC
