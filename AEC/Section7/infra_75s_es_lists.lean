module

public import AEC.Section7.GeneralPackage

/-!
- result: Proposition 7.5 (1), arbitrary working scheme
- step: the exhausting lists and the union-to-arrow criterion
- excerpt: aec.tex 2900 "Choose increasing bounded lists c_n, n < ω, exhausting Y; include b, the prescribed initial data, and exhaustions of every vertex by smaller strong submodels. ... Taking the union gives a map on all of Y fixing X: whenever an entry of X occurs in a list, its equality with the corresponding parameter is part of its full type. The strong-submodel exhaustions and the map criterion in the working package show that this map is an arrow."
- note: piece of `infra_75s_embed_same`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lists and union (Prop 7.5 proof, aec.tex 2900).** At closed levels, every `Y` over `X` has
increasing bounded lists `c_n` (`n < ω`) exhausting `Y` (chosen to contain exhaustions of every
vertex by smaller strong submodels) such that any compatible family of images `d_n` in a level-`μ`
extension `N` of `X`, each with "the correct full type over X" jointly with `b ↦ b'`, unions to a
permitted arrow `Y → N` over `X`. -/
theorem infra_75s_es_lists {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (hf : W.permitted (X := X) (Y := Y) f),
        ∃ (α : ℕ → Type u) (c : ∀ n, α n → Occurrence K S (W.asSystem hμ Y))
          (e : ∀ n, α n → α (n + 1)),
          (∀ n, #(α n) < μ) ∧ (∀ n i, c (n + 1) (e n i) = c n i) ∧
          (∀ o, ∃ n i, c n i = o) ∧
          ∀ (N : W.Object μ hμ)
            (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N))
            (hg : W.permitted (X := X) (Y := N) g) {bIdx : Type u}
            (b : bIdx → Occurrence K S (W.asSystem hμ Y))
            (b' : bIdx → Occurrence K S (W.asSystem hμ N))
            (d : ∀ n, α n → Occurrence K S (W.asSystem hμ N)),
            (∀ n i, d (n + 1) (e n i) = d n i) →
            (∀ n, SameGaloisType (asTuple f hf (seqJoint b (c n)))
              (⟨μ, hμ, N, g, hg, bIdx ⊕ α n, seqJoint b' (d n)⟩ : TupleOver K S W hμ X)
              (Equiv.refl _) (Equiv.refl _)) →
            ∃ h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N),
              W.permitted (X := Y) (Y := N) h ∧
              SystemArrow.comp f h = g ∧
              (∀ n i, h.mapOcc (c n i) = d n i) ∧
              ∀ i, h.mapOcc (b i) = b' i := by
  sorry

end
end AEC
