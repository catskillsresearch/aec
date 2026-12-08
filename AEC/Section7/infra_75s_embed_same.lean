module

public import AEC.Section7.GeneralPackage

/-!
- result: Proposition 7.5 (1), arbitrary working scheme
- step: the recursive copy construction into a level-μ target
- excerpt: aec.tex 2900 "Choose increasing bounded lists c_n, n < ω, exhausting Y; include b, the prescribed initial data, and exhaustions of every vertex by smaller strong submodels. Suppose the image of c_n has already been chosen with the correct full type over X. Let Z_{n+1} ⊆ X isolate tp(b, c_{n+1}/X). The old image and the source list have the same diagram over Z_{n+1}. Saturation in N extends this bounded match to (b, c_{n+1}, Z_{n+1}). Relative isolation makes its full type over X correct. Taking the union gives a map on all of Y fixing X ... The strong-submodel exhaustions and the map criterion in the working package show that this map is an arrow."
- note: piece of `general_proposition_7_5_scheme_embed`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 7.5 (1) at one level.** At closed levels of the tail, an object `Y`
all-dominated over `X + b` embeds over `X` into every level-`μ` extension `N` of `X` containing a
realization `b'` of the type of `b`, sending `b` to `b'`. -/
theorem infra_75s_embed_same {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ)
        (p : TupleOver K S W hμ X)
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (hf : W.permitted (X := X) (Y := Y) f)
        (b : p.idx → Occurrence K S (W.asSystem hμ Y)), #p.idx < μ →
        AllDominated f hf p.idx b →
        SameGaloisType p (asTuple f hf b) (Equiv.refl p.idx) (Equiv.refl p.idx) →
        ∀ (N : W.Object μ hμ)
          (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N))
          (hg : W.permitted (X := X) (Y := N) g)
          (b' : p.idx → Occurrence K S (W.asSystem hμ N)),
          SameGaloisType p (⟨μ, hμ, N, g, hg, p.idx, b'⟩ : TupleOver K S W hμ X)
            (Equiv.refl p.idx) (Equiv.refl p.idx) →
          ∃ h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N),
            W.permitted (X := Y) (Y := N) h ∧
            SystemArrow.comp f h = g ∧
            ∀ i, h.mapOcc (b i) = b' i := by
  sorry

end
end AEC
