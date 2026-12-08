module

public import AEC.Section7.GeneralPackage

/-!
- result: Lemma 7.12(2) (uniqueness), arbitrary working scheme
- step: the successor step of the common objects `N_i`
- excerpt: aec.tex 3058 "At a successor, take the free lift over N_i of the next common marginal type over A, with realization c. Its restriction to either image of M_i^r is the prescribed type of b, by transitivity. Amalgamate the next stage M_{i+1}^0 with this realization over its old stage, identifying b_i^0 with c. Then amalgamate M_{i+1}^1 in the same way, identifying its mark with the same c. The first amalgamation preserves the type of c over the other old-stage image, so the second identification is legitimate. Retain the old common object throughout."
- note: piece of `infra_713s_wu_common`; general-scheme port of `infra_712u_succ`.
  Old stages `M`, `M'` sit compatibly over `A` in `N`; the next marks `q`, `q'` are tied free
  from marginals of the same type. Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 7.12(2), successor of the common objects (arbitrary scheme).** -/
theorem infra_713s_wu_succ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A M M' N : W.Object μ hμ}
        (a : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ M))
        (a' : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ M'))
        (g : SystemArrow K S (W.asSystem hμ M) (W.asSystem hμ N))
        (g' : SystemArrow K S (W.asSystem hμ M') (W.asSystem hμ N))
        (ha : W.permitted (X := A) (Y := M) a) (ha' : W.permitted (X := A) (Y := M') a')
        (hg : W.permitted (X := M) (Y := N) g) (hg' : W.permitted (X := M') (Y := N) g'),
        SystemArrow.comp a g = SystemArrow.comp a' g' →
        ∀ (q : TupleOver K S W hμ M) (q' : TupleOver K S W hμ M'),
          q.ν = μ → q'.ν = μ → #q.idx < μ →
          General.IsTiedFree a (q.restrict a ha) q (Equiv.refl _) →
          General.IsTiedFree a' (q'.restrict a' ha') q' (Equiv.refl _) →
          ∀ e : q'.idx ≃ q.idx,
          SameGaloisType (q'.restrict a' ha') (q.restrict a ha) e (Equiv.refl _) →
          ∃ (N₁ : W.Object μ hμ)
            (h : SystemArrow K S (W.asSystem hμ N) (W.asSystem hμ N₁))
            (k : SystemArrow K S (W.asSystem q.hν q.host) (W.asSystem hμ N₁))
            (k' : SystemArrow K S (W.asSystem q'.hν q'.host) (W.asSystem hμ N₁)),
            W.permitted (X := N) (Y := N₁) h ∧ W.permitted (X := q.host) (Y := N₁) k ∧
            W.permitted (X := q'.host) (Y := N₁) k' ∧
            SystemArrow.comp q.incl k = SystemArrow.comp g h ∧
            SystemArrow.comp q'.incl k' = SystemArrow.comp g' h ∧
            ∀ x : q.idx, k.mapOcc (q.val x) = k'.mapOcc (q'.val (e.symm x)) := by
  sorry

end
end AEC
