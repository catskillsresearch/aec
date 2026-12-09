module

public import AEC.Section6.infra_69s_exists_seq
public import AEC.Section7.AllDominated

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: Lemma 6.9 copies of one top list in the base, with μ indices and the exception estimate
- excerpt: aec.tex 2969 "Lemma 6.9 supplies copies of each top list in the current base, at the test sizes below λ and with the displayed exception estimate."
- note: piece of `infra_78s_sc_close`. Stub (Dec 8). Planned proof: Lemma 6.9 (`infra_69s_exists_seq`) at κ with test size λ, restricted to λ of its indices (a subfamily keeps the exception estimate).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Lemma 6.9 copies of a top list (scheme).** -/
theorem infra_78s_scc_copy (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ, κ ∈ T → μ < κ → ℵ₀ ≤ μ → ∀ (hκ : κ ∈ W.eligible) {X Y : W.Object κ hκ}
        (j : SystemArrow K S (W.asSystem hκ X) (W.asSystem hκ Y))
        (hj : W.permitted (X := X) (Y := Y) j) {J : Type u}
        (d : J → Occurrence K S (W.asSystem hκ Y)), #J ≤ μ →
        ∃ (κI : Type u) (fam : κI → J → Occurrence K S (W.asSystem hκ X)),
          #κI = μ ∧
          ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ X)), #ι < μ →
            #{l : κI // ¬ W.DiagramEq (X := Y) (Y := X)
              (typeJoint (p := asTuple j hj d) Z) (seqJoint (fam l) Z)} ≤ #ι + ℵ₀ := by
  sorry

end
end AEC
