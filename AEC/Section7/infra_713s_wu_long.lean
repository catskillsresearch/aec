module

public import AEC.Section7.infra_713s_wu_succ
public import AEC.Section7.infra_713s_wu_limit

/-!
- result: Lemma 7.12(2) (uniqueness), arbitrary working scheme
- step: the common objects `N_i`, chains longer than the level
- excerpt: aec.tex 3036 "In uses at level µ, the chain has total size µ, in particular |δ| ≤ µ"; 3051 "For a list of total length at most the level, the assertion means that one amalgam identifies the entire lists"; 3058 "At limits, coherent unions give the required arrows."
- note: piece of `infra_713s_wu_common`; general-scheme port of `infra_712u_common_long` (`infra_712u_good2`). The Lean `TupleList` allows empty entries, so a list of total size `< µ` may have `|δ| > µ`; all but fewer than `µ` successor steps of each chain are then onto (`infra_712u_nontrivial_card`), and the recursion keeps the common object at those steps and at limits where both chains are eventually constant (`infra_712u_packed_limit_stable`), using `infra_713s_wu_limit` at the other limits. Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 7.12(2), the common object, chains longer than the level (arbitrary scheme).** -/
theorem infra_713s_wu_long {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L L' : TupleList W hμ X) [LinearOrder L.δ] [WellFoundedLT L.δ]
        [LinearOrder L'.δ] [WellFoundedLT L'.δ]
        (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
        (∀ i, Finite (L.indexAt i)) → #(Σ i, L.indexAt i) < μ → μ < #L.δ →
        ∀ (C : General.TiedListWitnessingChain L) (C' : General.TiedListWitnessingChain L'),
        (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
        ∃ (N : W.Object μ hμ)
          (g : SystemArrow K S (W.asSystem hμ (C.stage ⊤)) (W.asSystem hμ N))
          (g' : SystemArrow K S (W.asSystem hμ (C'.stage ⊤)) (W.asSystem hμ N)),
          W.permitted (X := C.stage ⊤) (Y := N) g ∧ W.permitted (X := C'.stage ⊤) (Y := N) g' ∧
          SystemArrow.comp (C.into ⊤) g = SystemArrow.comp (C'.into ⊤) g' ∧
          ∀ (i : L.δ) (a : L.indexAt i),
            g.mapOcc (C.mark i ⊤ (WithTop.coe_lt_top i) a) =
              g'.mapOcc (C'.mark (e i) ⊤ (WithTop.coe_lt_top (e i)) (ei i a)) := by
  sorry

end
end AEC
