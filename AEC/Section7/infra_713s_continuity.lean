module

public import AEC.Section7.infra_713s_cont_finite
public import AEC.Section7.infra_713s_cont_whole

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- source: aec.tex:3077 ("For continuity, take the actual coupled chain in Definition 7.7. Each finite sublist of the fixed mark is a finite tuple. Its actual free evaluations at the proper stages persist at the union by local character and transitivity. These finite data are precisely the finite data of the free lift of the original whole marginal. By the first assertion they determine its whole type at the union.")
- step: For continuity, take the actual coupled chain in Definition 7.7. Each finite sublist of the fixed mark is a finite tuple. Its actual free evaluations at the proper stages persist at the union by local character and transitivity. By the first assertion they determine its whole type at the union.
- note: general-scheme version of `infra_713_continuity_same_level` / `infra_713_continuity_up` (single-model, used by `general_theorem_7_13`).
  "Sufficiently closed" is read as an eligible subclass of the Convention 5.3 class `T5`
  (aec.tex 2132).
- excerpt: For continuity, take the actual coupled chain in Definition 7.7. Each finite sublist of the fixed mark is a finite tuple. Its actual free evaluations at the proper stages persist at the union by local character and transitivity. By the first assertion they determine its whole type at the union.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 7.13 (2) (arbitrary scheme).** The marked marginal `tp(b/X)` of a bounded
product-independent list of finite tuples satisfies Definition 7.7. -/
theorem infra_713s_continuity {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        General.SatisfiesContinuityTied Cl L.whole := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_cont_finite W hW T5 hT5 Cl
  obtain ⟨T2, h2, H2⟩ := infra_713s_cont_whole W hW T5 hT5 Cl
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X L _ _ _ hPI hsz
  refine ⟨Cl.tail, ⟨fun _ h => hT5.1 h.1, Cl.tail_unbounded⟩, subset_rfl, ?_⟩
  intro μ' hμ' hle C' g hg b e hb ht hst
  exact H2 μ m2 hμ X L hPI hsz μ' _ hμ' hle C' g hg b e hb ht
    (H1 μ m1 hμ X L hPI hsz μ' _ hμ' hle C' g hg b e hb ht hst)

end
end AEC
