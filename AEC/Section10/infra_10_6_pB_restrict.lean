module

public import AEC.Section10.infra_10_7_st_uniq_support

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: aec.tex:4070
- step: For any such parameter set Z ⊆ B, choose M₀ ≤_K A ≤_K B of size λ₀ containing Z. Both types restrict to nonalgebraic extensions of p₀ over A and are equal there by Proposition 10.2. Their diagrams on Z are consequently equal.
- excerpt: To prove uniqueness, take two nonalgebraic extensions over B. A distinguishing test for singleton types may be chosen with a fixed bound below $λ_{0}.$ For any such parameter set Z ⊆ B, choose $ M_{0} \leq_K A \leq_K B $ of size $λ_{0}$ containing Z. Both types restrict to nonalgebraic extensions of $ p_{0}$ over A and are equal there by Proposition 10.2. Their diagrams on Z are consequently equal.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Two nonalgebraic singletons over a pointed object `B` extending the copy of `p₀` have the same
joint diagram with every test `Z ⊆ B` of size below λ₀: restrict both to a λ₀-section `A` of `B`
containing `M₀` and `Z`, where Proposition 10.2 identifies them. -/
theorem infra_10_6_pB_restrict (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (W : WorkingScheme K oneVertexShape.{u}) (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (C : PointedCopies D W) :
    ∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
      (q₁ q₂ : TupleOver K oneVertexShape.{u} W hμ B) (e : q₁.idx ≃ q₂.idx),
      q₁.NonAlg → q₂.NonAlg → q₁.ExtendsP0 D C → q₂.ExtendsP0 D C →
      ∀ (β : Type u), #β < D.lam0 →
        ∀ (Z : β → ((W.asSystem hμ B).obj PUnit.unit).carrier) (i : q₁.idx),
          JointAgree (singleModelData_of_categorical K).D D.lam0
            (fun _ : Fin 1 => (q₁.val i).2) (fun _ : Fin 1 => (q₂.val (e i)).2)
            (q₁.incl.onVertex PUnit.unit ∘ Z) (q₂.incl.onVertex PUnit.unit ∘ Z) := by
  classical
  intro μ hμ B q₁ q₂ e hn1 hn2 hx1 hx2 β hβ Z i
  have hinf : aleph0 ≤ D.lam0 := hD0.1.le
  let Bm := (W.asSystem hμ B).obj PUnit.unit
  have hBm : K.Mem Bm := (W.asSystem hμ B).inK _
  have hBc : D.lam0 ≤ Model.card Bm := by
    rw [show Model.card Bm = μ from W.vertex_card hμ B PUnit.unit]; exact (hlev μ hμ).le
  obtain ⟨A, sA, hA, hsA, hAc, hcov⟩ := exists_strong_hull_exact_card K D.lam0 hls0 hinf Bm hBm
    hBc (Set.range (C.copy B) ∪ Set.range Z) (by
      refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
      · exact Cardinal.mk_range_le.trans D.card_eq.le
      · exact Cardinal.mk_range_le.trans hβ.le)
  have hcm : ∀ m, ∃ y, sA y = C.copy B m := fun m => hcov _ (Or.inl ⟨m, rfl⟩)
  let fa := factorEmbedding (C.copy B) sA hcm
  have hfa : K.Strong fa := strongFactorEmbedding (C.copy B) sA (C.strong B) hsA hcm
  have hfam : ∀ m, sA (fa m) = C.copy B m := fun m =>
    congrArg (fun e => e m) (factorEmbedding_comp (C.copy B) sA hcm)
  let H₁ := (W.asSystem q₁.hν q₁.host).obj PUnit.unit
  let H₂ := (W.asSystem q₂.hν q₂.host).obj PUnit.unit
  have hH₁ : K.Mem H₁ := (W.asSystem q₁.hν q₁.host).inK _
  have hH₂ : K.Mem H₂ := (W.asSystem q₂.hν q₂.host).inK _
  let ι₁ := q₁.incl.onVertex PUnit.unit
  let ι₂ := q₂.incl.onVertex PUnit.unit
  have hι₁ : K.Strong ι₁ := q₁.incl.onVertex_strong _
  have hι₂ : K.Strong ι₂ := q₂.incl.onVertex_strong _
  have e1 : (ι₁.comp sA).comp fa = ι₁.comp (C.copy B) := by ext m; simp [hfam]
  have e2 : (ι₂.comp sA).comp fa = ι₂.comp (C.copy B) := by ext m; simp [hfam]
  obtain ⟨N, h1, h2, hN, hh1, hh2, hx, hagr⟩ := D.unique_ext A fa H₁ H₂ (ι₁.comp sA) (ι₂.comp sA)
    (q₁.val i).2 (q₂.val (e i)).2 hA hfa hAc hH₁ hH₂ (K.strong_trans _ _ hsA hι₁)
    (K.strong_trans _ _ hsA hι₂) (by rw [e1]; exact hx1 i) (by rw [e2]; exact hx2 (e i))
    (fun y => hn1 i (sA y)) (fun y => hn2 (e i) (sA y))
  have hZ : ∀ z, h1 (ι₁ (Z z)) = h2 (ι₂ (Z z)) := by
    intro z
    obtain ⟨y, hy⟩ := hcov _ (Or.inr ⟨z, rfl⟩)
    have := hagr y
    simpa [hy] using this
  have hH₁c : D.lam0 ≤ Model.card H₁ := by
    rw [show Model.card H₁ = q₁.ν from W.vertex_card q₁.hν q₁.host PUnit.unit]
    exact (hlev _ q₁.hν).le
  have hNc : D.lam0 ≤ Model.card N := hH₁c.trans (Cardinal.mk_le_of_injective h1.injective)
  have J1 := JointAgree.of_strong (SD := (singleModelData_of_categorical K).D) D.lam0 h1 hh1
    (fun _ : Fin 1 => (q₁.val i).2) (fun _ : Fin 1 => h1 (q₁.val i).2) (fun _ => rfl)
    (ι₁ ∘ Z) (fun z => h1 (ι₁ (Z z))) (fun z => rfl)
  have J2 := JointAgree.of_strong (SD := (singleModelData_of_categorical K).D) D.lam0 h2 hh2
    (fun _ : Fin 1 => (q₂.val (e i)).2) (fun _ : Fin 1 => h1 (q₁.val i).2) (fun _ => hx.symm)
    (ι₂ ∘ Z) (fun z => h1 (ι₁ (Z z))) (fun z => (hZ z).symm)
  exact J1.trans hN (fun ρ h0 hρ => (hD0.closedLevel.t_lt h0 hρ).le.trans hNc) J2.symm

end
end AEC
