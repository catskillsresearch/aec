module

public import AEC.Section7.infra_713s_wu_succ
public import AEC.Section7.infra_713s_wu_limit

/-!
- result: Lemma 7.12(2) (uniqueness), arbitrary working scheme
- step: the common objects `N_i` and the final common ambient
- excerpt: aec.tex 3056-3058 "For uniqueness, let M_i^0, M_i^1 be the two witnessing chains. Build common objects N_i and coherent arrows from M_i^0, M_i^1 into N_i, agreeing on A and identifying all marks already processed. ... At limits, coherent unions give the required arrows. The final common ambient identifies every mark."
- note: piece of `infra_713s_witness_unique`; general-scheme port of `infra_712u_common`
  (`infra_712u_common_short`, `infra_712u_common_long`). The recursion along `j ≤ δ` uses
  `infra_713s_wu_succ` at successors and `infra_713s_wu_limit` at limits. Interpretation, not a
  repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 7.12(2), the common object (arbitrary scheme).** Two witnessing chains of lists with
the same successive marginal types over `A` have a common level-`μ` object receiving both last
stages compatibly over `A` and identifying corresponding marks. -/
theorem infra_713s_wu_common {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L L' : TupleList W hμ X) [LinearOrder L.δ] [WellFoundedLT L.δ]
        [LinearOrder L'.δ] [WellFoundedLT L'.δ]
        (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
        (∀ i, Finite (L.indexAt i)) → #(Σ i, L.indexAt i) < μ →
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
