module

public import AEC.Section10.ResultsSupport
public import AEC.Section9.infra_9_3_zero

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: source/openai-tex/build/sections/10-geometry.tex:266-276
- step: At all sufficiently closed levels µ above the bounds for $ |m̄_{0} | = λ_{0}, $ models with a distinguished strong copy of $ M_{0} $ whose enumeration has diagram ∆ form a categorical working scheme.
- excerpt: At all sufficiently closed levels µ above the bounds for $ |m̄_{0} | = λ_{0}, $ models with a distinguished strong copy of $ M_{0} $ whose enumeration has diagram ∆ form a categorical working scheme. Arrows preserve the indicated copy pointwise. For a pointed model B at such a level, $ p_{0} $ has a unique nonalgebraic extension $ p^{B} $ over B; it is its free lift.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The sufficiently closed single-model levels retain Convention 5.3. -/
theorem lamClosedLevel_eligible (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] :
    EligibleSubclass (singleModelData_of_categorical K).eligible
      {μ | LamClosedLevel K μ} := by
  let P := singleModelData_of_categorical K
  refine ⟨fun _ h => h.mem_eligible, exists_lamClosedLevel K, ⟨?_⟩⟩
  intro f hf hs
  have hc := testingClosed_countablySupClosed (levelClosure_single P)
    (ZeroCube.eligible_subclass P).2.2 (fun _ => 0)
  have h := hc.sup f (fun n =>
    ⟨(hf n).2, (hf n).1, fun _ _ _ => aleph0_pos.trans (hf n).1⟩) hs
  exact ⟨h.2.1, h.1⟩

private theorem named_copy_exists {K : AbstractElementaryClass.{u}}
    (P : SingleModelData K) (D : MinimalData K)
    {κ : Cardinal.{u}} (hκ : κ ∈ P.eligible) (X0 : SMObject K κ)
    (c0 : Language.Embedding K.τ D.M0.carrier X0.model.carrier) (hc0 : K.Strong c0)
    (hι : #D.M0.carrier < κ) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hκμ : κ ≤ μ)
    (X : P.scheme.NamedObject (hμ0 := hκ) X0 (fun a => X0.occ (c0 a)) μ hμ) :
    ∃ c : Language.Embedding K.τ D.M0.carrier X.base.model.carrier,
      K.Strong c ∧ ∀ a, c a = (X.names a).2 := by
  obtain ⟨f, hf⟩ := P.exists_order_arrow hκ hμ (lvlOrder κ) (lvlOrder μ) X0 X.base
    (lvlEmb hκμ) (mk_lvlOrder (P.aleph0_le hκ)) (mk_lvlOrder (P.aleph0_le hμ))
  have hp := P.diagramEq_of_strong hκ hμ X0 X.base f hf c0 hι (hι.trans_le hκμ)
  have hx : P.DiagramEq hκ hμ X0 X.base c0 (fun a => (X.names a).2) := X.realizes
  obtain ⟨e, he⟩ := (P.diagramEq_iff_equiv hμ X.base X.base
    (fun a => f (c0 a)) (fun a => (X.names a).2) (hι.trans_le hκμ)).mp (hp.symm.trans hx)
  exact ⟨e.toEmbedding.comp (f.comp c0),
    K.strong_trans _ _ (K.strong_trans _ _ hc0 hf) (strong_of_equiv K e X.base.mem), he⟩


end
end AEC
