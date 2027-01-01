module

public import AEC.Section10.SemProduct
public import AEC.Section10.ResultsSupport
public import AEC.Section10.Results
public import AEC.Section10.Infra_10_2_a
public import AEC.Section10.Infra_10_2_b
public import AEC.Section10.Infra_10_7_s0
public import AEC.Section6.ProductTied
public import AEC.Section7.MixedLevel
public import AEC.Section7.TiedLocalCharacter

@[expose] public section
/-! ### From infra_10_3_data -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:108-112
- step: the minimal type of Proposition 10.2, whose realizations do not depend on the section: strong maps over M₀ preserve and reflect them, and each is witnessed in a strong section of size λ₀.
- excerpt: aec.tex 3963 "These definitions do not depend on the section. Two sections lie in a third section of size \(λ_{0},\) by the Löwenheim--Skolem axiom and coherence. The embeddings into that section preserve their types over $ M_{0}.$ ... Strong embeddings over $ M_{0}$ preserve and reflect both membership in P and finite independence."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): `proposition_10_2` hides how `realizes` was built (`infra_10_2_transport`: a size-λ₀ strong section carrying a type equal to p₀). The product clauses need that realization is preserved and reflected by strong maps, which is false for arbitrary `MinimalTypeData` (its `realizes` field is unconstrained), so the data of Proposition 10.2 is rebuilt here with that property. Proof route: run the construction of `infra_10_2_remaining` and prove invariance for `infra_10_2_transport`'s `realizes`: forward by composing the section with the strong map; backward by an LS section of M and coherence (aec.tex 3963).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_data (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K] :
    ∃ D : MinimalTypeData K, ℵ₀ ≤ D.lam0 ∧ D.LamClosed ∧ D.RealizesStrong ∧
      D.RealizesLocal := by
  obtain ⟨lam0, hlam, hcl, M0, hM, hcard⟩ := infra_10_2_base K
  obtain ⟨realizes, hnon, hex, huniq, hinv, hloc⟩ := infra_10_2_type K hcl hM hcard
  obtain ⟨productCopies, hsing, hempty⟩ := infra_10_2_product K realizes
  obtain ⟨Delta, hDelta, hDeltaS, hDeltaR⟩ := infra_10_2_delta K M0 hM
  exact ⟨
    { lam0 := lam0
      M0 := M0
      inM0 := hM
      card_eq := hcard
      realizes := realizes
      productCopies := productCopies
      nonalgebraic := hnon
      singleton := hsing
      empty := hempty
      exists_ext := hex
      unique_ext := huniq
      Delta := Delta
      Delta_base := hDelta
      Delta_strong := hDeltaS
      Delta_reflect := hDeltaR },
    hlam, hcl, hinv, hloc⟩

end
end AEC
end

/-! ### From infra_10_3_sem_nodup -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:103-105
- step: product clause (nodup): a product of copies of p₀ has distinct entries.
- excerpt: aec.tex 3961 "A finite ordered list of distinct points in $ P(M) $ is independent if its type over $ M\_0 $ ... is the product of the corresponding copies of $ p\_0 $."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): one of the six product clauses of Definition 10.3 (`MinimalTypeData.ProductAxioms`), proved for the products `MinimalTypeData.SemProduct` built as in Proposition 6.12, so that Theorem 14.5 has minimal data with the product clauses (`infra_14_5_point_data`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_sem_nodup (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) :
    ∀ (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier) (xs : List M.carrier),
      D.SemProduct M f xs → xs.Nodup := by
  intro M f xs h
  have key : ∀ (S : Model K.τ) (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (ys : List S.carrier), D.SemProductIn S fS ys → ys.Nodup := by
    intro S fS ys h
    induction h with
    | nil => exact List.nodup_nil
    | single a _ => exact List.nodup_singleton a
    | snoc xs x _ _ hw ih =>
      obtain ⟨W, h, B, d0, dW, -, -, -, -, -, -, -, hxs, hx⟩ := hw
      have hxn : x ∉ xs := by
        intro hmem
        obtain ⟨d, hd⟩ := hxs x hmem
        exact hx d hd
      rw [← List.concat_eq_append]
      exact ih.concat hxn
  rcases h with rfl | ⟨S, s, fS, ys, -, -, -, -, -, hp, rfl⟩
  · exact List.nodup_nil
  · exact (List.nodup_map_iff s.injective).mpr (key S fS ys hp)

end
end AEC
end

/-! ### From infra_10_3_sem_sublist -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/06-calculus.tex:577-578
- step: product clause (sublist): a sublist of a product is a product (coordinate projection).
- excerpt: aec.tex 2688 (Proposition 6.12) "Finite products associate, are permutation invariant, and commute with coordinate projections."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): one of the six product clauses of Definition 10.3 (`MinimalTypeData.ProductAxioms`), proved for the products `MinimalTypeData.SemProduct` built as in Proposition 6.12, so that Theorem 14.5 has minimal data with the product clauses (`infra_14_5_point_data`).
- note: proof (Dec 15): in the same section, by induction on the product: dropping entries keeps every later witness base, which still contains the remaining entries (the projection clause of Proposition 6.12, aec.tex 2688 "commute with coordinate projections").
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): takes `hreal : D.RealizesStrong` (realization of p₀ does not depend on the section, aec.tex 3963), supplied by `infra_10_3_data`; without it the clause fails for arbitrary minimal data.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_sem_sublist (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier) (xs ys : List M.carrier),
      xs.Sublist ys → D.SemProduct M f ys → D.SemProduct M f xs := by
  intro M f xs ys hsub hp
  have key : ∀ (S : Model K.τ) (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (zs : List S.carrier), D.SemProductIn S fS zs →
      ∀ ws : List S.carrier, ws.Sublist zs → D.SemProductIn S fS ws := by
    intro S fS zs hz
    induction hz with
    | nil =>
      intro ws hws
      rw [List.sublist_nil.mp hws]
      exact .nil
    | single a ha =>
      intro ws hws
      rcases List.sublist_singleton.mp hws with rfl | rfl
      · exact .nil
      · exact .single a ha
    | snoc zs z hzs hz hw ih =>
      intro ws hws
      obtain ⟨l1, l2, rfl, h1, h2⟩ := List.sublist_append_iff.mp hws
      rcases List.sublist_singleton.mp h2 with rfl | rfl
      · rw [List.append_nil]
        exact ih l1 h1
      · obtain ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hcomm, hxs, hx⟩ := hw
        exact .snoc l1 z (ih l1 h1) hz ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hcomm,
          fun y hy => hxs y (h1.subset hy), hx⟩
  rcases hp with rfl | ⟨S, s, fS, zs, hS, hs, hfS, hSc, hsf, hz, rfl⟩
  · exact Or.inl (List.sublist_nil.mp hsub)
  · obtain ⟨l, hl, rfl⟩ := List.sublist_map_iff.mp hsub
    exact Or.inr ⟨S, s, fS, l, hS, hs, hfS, hSc, hsf, key S fS zs hz l hl, rfl⟩

end
end AEC
end

/-! ### From infra_10_3_sem_transfer_bwd -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:108-111
- step: products computed in a section are reflected to a smaller section (compose the witness map with the strong map).
- excerpt: aec.tex 3963 "These definitions do not depend on the section. Two sections lie in a third section of size \(λ_{0},\) by the Löwenheim--Skolem axiom and coherence. The embeddings into that section preserve their types over $ M_{0}.$"
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the reverse half of section independence, used by the product clause map_strong.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_10_3_sem_transfer_fwd -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:108-111
- step: products computed in a size-λ₀ section are preserved by a strong map into a larger size-λ₀ section (amalgamate the witness amalgam with the larger section at λ₀).
- excerpt: aec.tex 3963 "These definitions do not depend on the section. Two sections lie in a third section of size \(λ_{0},\) by the Löwenheim--Skolem axiom and coherence. The embeddings into that section preserve their types over $ M_{0}.$"
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the forward half of section independence, used by the product clauses map_strong, step and tower.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_sem_transfer_fwd (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (S T : Model K.τ) (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (a : Language.Embedding K.τ S.carrier T.carrier) (ys : List S.carrier),
      K.Mem S → K.Mem T → K.Strong fS → K.Strong a → Model.card S = D.lam0 →
      Model.card T = D.lam0 →
      D.SemProductIn S fS ys → D.SemProductIn T (a.comp fS) (ys.map a) := by
  intro S T fS a ys hS hT hfS ha hSc hTc hp
  have hcl := hD0.closedLevel
  induction hp with
  | nil => exact .nil
  | single b hb => exact .single (a b) ((hreal S T fS a b hS hT hfS ha).mp hb)
  | snoc xs x hxs hx hw ih =>
    rw [List.map_append, List.map_singleton]
    refine .snoc _ _ ih ((hreal S T fS a x hS hT hfS ha).mp hx) ?_
    obtain ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hcomm, hxs', hx'⟩ := hw
    obtain ⟨W0, w, h0, dW0, hW0, hw, hh0, hdW0, hW0c, ew1, ew2⟩ :=
      exists_section_two K D.lam0 hcl.ls_lt.le hcl.inf hW h dW hh hdW hSc hBc
    obtain ⟨P, j1, j2, hP, hj1, hj2, hPc, hj⟩ :=
      hcl.amalgamation S W0 T h0 a hS hW0 hT hh0 ha hSc hW0c hTc
    refine ⟨P, j2, B, d0, j1.comp dW0, hP, hB, hj2, hd0, K.strong_trans _ _ hdW0 hj1, hBc,
      ?_, ?_, ?_⟩
    · ext m
      show j2 (a (fS m)) = j1 (dW0 (d0 m))
      rw [← hj]
      congr 1
      apply w.injective
      rw [ew1, ew2]
      exact congrArg (fun e => e m) hcomm
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      obtain ⟨d, hd⟩ := hxs' z hz
      refine ⟨d, ?_⟩
      show j1 (dW0 d) = j2 (a z)
      rw [← hj]
      congr 1
      apply w.injective
      rw [ew1, ew2, hd]
    · intro d hd
      apply hx' d
      have hd' : j1 (dW0 d) = j1 (h0 x) := by
        rw [hj]
        exact hd
      have h3 := j1.injective hd'
      rw [← ew2, ← ew1, h3]

end
end AEC
end

/-! ### From infra_10_3_swap_code -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:108-111
- step: coding (bridge step (a)): a strong map between models of size λ₀ in K is an arrow of the single-model scheme between their codes at level λ₀ (Proposition 5.6's objects: the K-models coded on λ₀), commuting with the coding isomorphisms; λ₀ is eligible by `D.LamClosed`.
- excerpt: aec.tex 3963 "These definitions do not depend on the section. Any two sections are joined by a larger one, and the embeddings into that section preserve their types over $ M_{0}.$"; 3941 (Proposition 10.2) "over every $ M_{0} \leq_K A ∈ K $ of size \(λ_{0},\) there is exactly one nonalgebraic extension of $ p_{0}.$ This extension is its free lift."; 2688 (Proposition 6.12) "For bounded types $ p(x) $, $ q(y) $ over $ A $, realize $ p $ in an extension $ B \ge A $ and then realize $ q^{B} $ in a further extension."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): bridge step (a) of `infra_10_3_swap_tail`. Proposition 6.12 is proved for the objects of the single-model scheme (`proposition_6_12`, AEC/Section6/ProductTied.lean), so the size-λ₀ sections of Definition 10.3 and the copy of M₀ are coded there (`SMObject.ofModel`). No paper statement changes. Proved (Dec 15): the transported map `eN ∘ g ∘ eM⁻¹` is strong by `transport_strong` and `strong_trans`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_swap_code (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) :
    ∀ (M N : Model K.τ) (hM : K.Mem M) (hN : K.Mem N) (hMc : Model.card M = D.lam0)
      (hNc : Model.card N = D.lam0) (g : Language.Embedding K.τ M.carrier N.carrier),
      K.Strong g →
      ∃ a : SystemArrow K oneVertexShape
          ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel M hM hMc))
          ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel N hN hNc)),
        ∀ x, a.onVertex PUnit.unit (SMObject.ofModelEquiv M hM hMc x) =
          SMObject.ofModelEquiv N hN hNc (g x) := by
  intro M N hM hN hMc hNc g hg
  set eM := SMObject.ofModelEquiv M hM hMc
  set eN := SMObject.ofModelEquiv N hN hNc
  have hsymm : K.Strong eM.symm.toEmbedding := by
    have := K.transport_strong (Language.Embedding.refl K.τ _) eM.symm
      (K.strong_refl _ (SMObject.ofModel M hM hMc).mem)
    rwa [Language.Embedding.comp_refl] at this
  have hf : K.Strong (eN.toEmbedding.comp (g.comp eM.symm.toEmbedding)) :=
    K.transport_strong _ eN (K.strong_trans _ _ hsymm hg)
  refine ⟨oneVertexArrow (hM := (SMObject.ofModel M hM hMc).mem)
    (hN := (SMObject.ofModel N hN hNc).mem) _ hf, fun x => ?_⟩
  show eN (g (eM.symm (eM x))) = eN (g x)
  simp

end
end AEC
end

/-! ### From infra_10_3_swap_free -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:35-37
- step: bridge step (b): a realization of p₀ outside a model A ≥ M₀ of size λ₀ is the tied free lift (`IsTiedFreeMixed`) of p₀ along the coded copy of M₀ in A, read in the single-model scheme.
- excerpt: aec.tex 3941 (Proposition 10.2) "over every $ M_{0} \leq_K A ∈ K $ of size \(λ_{0},\) there is exactly one nonalgebraic extension of $ p_{0}.$ This extension is its free lift."; 2688 (Proposition 6.12) "For bounded types $ p(x) $, $ q(y) $ over $ A $, realize $ p $ in an extension $ B \ge A $ and then realize $ q^{B} $ in a further extension. The joint type of $ (x, y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): bridge step (b) of `infra_10_3_swap_tail`. Proposition 10.2's last sentence identifies the unique nonalgebraic extension with the free lift; here the free lift is Theorem 6.10's tied free lift in the single-model scheme. Plan: the tied free lift of p₀ to A exists (Theorem 6.10), restricts to p₀ and is nonalgebraic, so it realizes p₀ outside A (`RealizesStrong`), and `unique_ext` identifies it with the given realization. No paper statement changes. Proved (Dec 15): the argument of `infra_10_7_free_point` with `RealizesStrong` in place of the product axioms (the coded realizations are nonalgebraic by `D.nonalgebraic`, the tied free lift realizes p₀ through the Galois amalgam, `unique_ext` plus `exists_section_two` give a size-λ₀ amalgam, and `infra_612_tiedFreeMixed_copy` transfers tied freeness).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_swap_free (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (H : Model K.τ) (hH : K.Mem H) (hHc : Model.card H = D.lam0)
      (fH : Language.Embedding K.τ D.M0.carrier H.carrier) (b : H.carrier)
      (iH : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq)) ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel H hH hHc))),
      K.Strong fH → D.realizes H fH b →
      (∀ m, iH.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) = (SMObject.ofModelEquiv H hH hHc) (fH m)) →
    ∀ (A N : Model K.τ) (hA : K.Mem A) (hN : K.Mem N) (hAc : Model.card A = D.lam0)
      (hNc : Model.card N = D.lam0) (fA : Language.Embedding K.τ D.M0.carrier A.carrier)
      (g : Language.Embedding K.τ A.carrier N.carrier) (a : N.carrier)
      (iA : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq)) ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel A hA hAc)))
      (j : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel A hA hAc))
        ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel N hN hNc))),
      K.Strong fA → K.Strong g →
      (∀ m, iA.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) = SMObject.ofModelEquiv A hA hAc (fA m)) →
      (∀ x, j.onVertex PUnit.unit (SMObject.ofModelEquiv A hA hAc x) =
        SMObject.ofModelEquiv N hN hNc (g x)) →
      D.realizes N (g.comp fA) a → (∀ x, g x ≠ a) →
      IsTiedFreeMixed iA (pointsOver K D hD0 iH trivial (idx := PUnit.{u+1}) (fun _ => (SMObject.ofModelEquiv H hH hHc) b))
        (pointsOver K D hD0 j trivial (idx := PUnit.{u+1})
          (fun _ => SMObject.ofModelEquiv N hN hNc a))
        (Equiv.refl _) := by
  classical
  intro H hH hHc fH b iH hfH hb hiH A N hA hN hAc hNc fA g a iA j hfA hg hiA hj haN hnaN
  let P := singleModelData_of_categorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have h0 : ℵ₀ < D.lam0 := hD0.1
  have hrec : D.lam0 ∈ recursionClosedLevels P ℵ₀ := lamClosed_rec0 K D hD0
  have hls : lsNumber K ≤ D.lam0 := hD0.closedLevel.ls_lt.le
  let X : SMObject K D.lam0 := SMObject.ofModel D.M0 D.inM0 D.card_eq
  let Y : SMObject K D.lam0 := SMObject.ofModel A hA hAc
  let Hp : SMObject K D.lam0 := SMObject.ofModel H hH hHc
  let Hq : SMObject K D.lam0 := SMObject.ofModel N hN hNc
  let e0 := SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq
  let eH := SMObject.ofModelEquiv H hH hHc
  let eA := SMObject.ofModelEquiv A hA hAc
  let eN := SMObject.ofModelEquiv N hN hNc
  let c0 : Language.Embedding K.τ D.M0.carrier X.model.carrier := e0.toEmbedding
  have hc0 : K.Strong c0 := strong_of_equiv K e0 D.inM0
  let aH : Hp.model.carrier := eH b
  let bN : Hq.model.carrier := eN a
  have ha' : D.realizes Hp.model ((iH.onVertex PUnit.unit).comp c0) aH := by
    have hemb : (iH.onVertex PUnit.unit).comp c0 = eH.toEmbedding.comp fH := by
      ext m
      exact hiH m
    rw [hemb]
    exact (hreal H Hp.model fH eH.toEmbedding b hH Hp.mem hfH (strong_of_equiv K eH hH)).mp hb
  have hna' : ∀ x, iH.onVertex PUnit.unit x ≠ aH := by
    intro x' hx
    let m : D.M0.carrier := e0.symm x'
    have hxm : x' = e0 m := (e0.apply_symm_apply x').symm
    have h1 : iH.onVertex PUnit.unit x' = eH b := hx
    rw [hxm, hiH m] at h1
    have h2 : fH m = b := eH.injective h1
    have h3 := (hreal D.M0 H (Language.Embedding.refl K.τ D.M0.carrier) fH m D.inM0 hH
      (K.strong_refl D.M0 D.inM0) hfH).mpr
    have h4 : D.realizes H ((fH).comp (Language.Embedding.refl K.τ D.M0.carrier)) (fH m) := by
      rw [h2]; exact hb
    exact D.nonalgebraic m (h3 h4)
  have hb' : D.realizes Hq.model
      ((j.onVertex PUnit.unit).comp ((iA.onVertex PUnit.unit).comp c0)) bN := by
    have hemb : (j.onVertex PUnit.unit).comp ((iA.onVertex PUnit.unit).comp c0) =
        eN.toEmbedding.comp (g.comp fA) := by
      ext m
      show j.onVertex PUnit.unit (iA.onVertex PUnit.unit (e0 m)) = eN (g (fA m))
      rw [hiA m, hj]
    rw [hemb]
    exact (hreal N Hq.model (g.comp fA) eN.toEmbedding a hN Hq.mem (K.strong_trans _ _ hfA hg)
      (strong_of_equiv K eN hN)).mp haN
  have hnb' : ∀ y, j.onVertex PUnit.unit y ≠ bN := by
    intro y hy
    have h1 := hj (eA.symm y)
    rw [show (SMObject.ofModelEquiv A hA hAc) (eA.symm y) = y from eA.apply_symm_apply y] at h1
    rw [h1] at hy
    exact hnaN _ (eN.injective hy)
  let p : GaloisTypeRep K oneVertexShape P.scheme hμ X := pointOver K D hD0 iH aH
  have hpidx : #p.idx ≤ ℵ₀ := by
    show #(PUnit.{u + 1}) ≤ ℵ₀
    exact Cardinal.mk_le_aleph0
  obtain ⟨y, ey, hyν, hS, hT⟩ :=
    infra_610_tied_free_lift P ℵ₀ le_rfl hμ hrec (Order.succ_le_of_lt h0) iA trivial p rfl hpidx
  rcases y with ⟨ν', hν', Hy, iy, hiy, idx, val⟩
  dsimp only at hyν
  subst hyν
  let y : GaloisTypeRep K oneVertexShape P.scheme hμ Y := ⟨D.lam0, hν', Hy, iy, hiy, idx, val⟩
  let c : Hy.model.carrier := (val (ey PUnit.unit)).2
  have hval : ∀ i : idx, val i = Hy.occ c := by
    intro i
    have hi : i = ey PUnit.unit :=
      (ey.apply_symm_apply i).symm.trans (congrArg ey (Subsingleton.elim (α := PUnit.{u + 1}) _ _))
    rw [hi]
    exact Sigma.ext (Subsingleton.elim _ _) (heq_of_eq rfl)
  -- the free lift is outside `Y` (Lemma 10.1)
  have hfreeM : General.IsTiedFreeMixed iA p y ey :=
    fun seq {ι} Z Z0 h1 h2 h3 h4 => hT seq Z Z0 h1 h2 h3 h4
  have hpn : ∀ (i : p.idx) (x : ((P.scheme.asSystem hμ X).obj (p.val i).1).carrier),
      p.incl.onVertex (p.val i).1 x ≠ (p.val i).2 := fun i x hx => hna' x hx
  obtain ⟨seq, ht, -, hlong⟩ := infra_78_exists_seq_ge P ℵ₀ le_rfl hμ hrec
    (Order.succ_le_of_lt h0) p rfl hpidx (t := 1) (lt_of_lt_of_le one_lt_aleph0 h0.le)
  have hcout : ∀ w : Y.model.carrier, iy.onVertex PUnit.unit w ≠ c := by
    intro w hw
    exact infra_10_1_remaining P.scheme P.isWorkingPackage iA trivial le_rfl p y ey
      ⟨Equiv.refl _⟩ hpn seq hlong ht hfreeM (ey PUnit.unit) w hw
  -- the free lift realizes `p₀`: its restriction to `X` is `tp(aH/X)`
  have hcreal : D.realizes Hy.model
      ((iy.onVertex PUnit.unit).comp ((iA.onVertex PUnit.unit).comp c0)) c := by
    obtain ⟨ρ, hρ, top, f1, f2, -, -, hcomm, hv⟩ := hS
    have hv1 := hv (ey PUnit.unit)
    have hac : f1.onVertex PUnit.unit aH = f2.onVertex PUnit.unit c := by
      have := congrArg (fun o : Occurrence K oneVertexShape (P.scheme.asSystem hρ top) => o.2)
        (show (⟨PUnit.unit, f1.onVertex PUnit.unit aH⟩ :
            Occurrence K oneVertexShape (P.scheme.asSystem hρ top)) =
          ⟨PUnit.unit, f2.onVertex PUnit.unit c⟩ from hv1)
      exact this
    have hstr1 : K.Strong (f1.onVertex PUnit.unit) := f1.onVertex_strong PUnit.unit
    have hstr2 : K.Strong (f2.onVertex PUnit.unit) := f2.onVertex_strong PUnit.unit
    have hipc : K.Strong ((iH.onVertex PUnit.unit).comp c0) :=
      K.strong_trans _ _ hc0 (iH.onVertex_strong PUnit.unit)
    have hiyc : K.Strong ((iy.onVertex PUnit.unit).comp ((iA.onVertex PUnit.unit).comp c0)) :=
      K.strong_trans _ _ (K.strong_trans _ _ hc0 (iA.onVertex_strong PUnit.unit))
        (iy.onVertex_strong PUnit.unit)
    have h1 : D.realizes top.model
        ((f1.onVertex PUnit.unit).comp ((iH.onVertex PUnit.unit).comp c0))
        (f1.onVertex PUnit.unit aH) :=
      (hreal _ _ _ (f1.onVertex PUnit.unit) aH Hp.mem top.mem hipc hstr1).mp ha'
    have hemb : (f1.onVertex PUnit.unit).comp ((iH.onVertex PUnit.unit).comp c0) =
        (f2.onVertex PUnit.unit).comp
          ((iy.onVertex PUnit.unit).comp ((iA.onVertex PUnit.unit).comp c0)) := by
      ext m
      exact DFunLike.congr_fun (hcomm PUnit.unit) (c0 m)
    rw [hemb, hac] at h1
    exact (hreal _ _ _ (f2.onVertex PUnit.unit) c Hy.mem top.mem hiyc hstr2).mpr h1
  -- Proposition 10.2: the two nonalgebraic realizations over `Y` are identified
  have hfc : K.Strong ((iA.onVertex PUnit.unit).comp c0) :=
    K.strong_trans _ _ hc0 (iA.onVertex_strong PUnit.unit)
  obtain ⟨N, h1, h2, hN, hh1, hh2, hcb, hYY⟩ :=
    D.unique_ext Y.model ((iA.onVertex PUnit.unit).comp c0) Hy.model Hq.model
      (iy.onVertex PUnit.unit) (j.onVertex PUnit.unit) c bN Y.mem hfc Y.card Hy.mem Hq.mem
      Hy.card Hq.card (iy.onVertex_strong PUnit.unit) (j.onVertex_strong PUnit.unit)
      hcreal hb' hcout hnb'
  obtain ⟨S, s, g1, g2, hSm, hs, hg1, hg2, hSc, hsg1, hsg2⟩ :=
    exists_section_two K D.lam0 hls h0.le hN h1 h2 hh1 hh2 Hy.card Hq.card
  let So : SMObject K D.lam0 := SMObject.ofModel S hSm hSc
  let eS := SMObject.ofModelEquiv S hSm hSc
  have heS : K.Strong eS.toEmbedding := strong_of_equiv K eS hSm
  let F1 : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Hy) (P.scheme.asSystem hμ So) :=
    oneVertexArrow (eS.toEmbedding.comp g1) (K.strong_trans _ _ hg1 heS)
  let F2 : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Hq) (P.scheme.asSystem hμ So) :=
    oneVertexArrow (eS.toEmbedding.comp g2) (K.strong_trans _ _ hg2 heS)
  have hR : SameGaloisType y (pointOver K D hD0 j bN) (Equiv.refl idx) ey := by
    refine ⟨D.lam0, hμ, So, F1, F2, trivial, trivial, ?_, ?_⟩
    · intro v
      cases v
      ext w
      show eS (g1 (iy.onVertex PUnit.unit w)) = eS (g2 (j.onVertex PUnit.unit w))
      congr 1
      apply s.injective
      exact (hsg1 _).trans ((hYY w).trans (hsg2 _).symm)
    · intro i
      show (⟨(val i).1, F1.onVertex (val i).1 (val i).2⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem hμ So)) =
        ⟨PUnit.unit, F2.onVertex PUnit.unit bN⟩
      rw [hval i]
      refine Sigma.ext rfl (heq_of_eq ?_)
      show eS (g1 c) = eS (g2 bN)
      congr 1
      apply s.injective
      exact (hsg1 _).trans (hcb.trans (hsg2 _).symm)
  have hidxlt : #idx < D.lam0 := by
    rw [← Cardinal.mk_congr ey]
    exact lt_of_le_of_lt hpidx h0
  have hmix : IsTiedFreeMixed iA p y ey :=
    fun seq {ι} Z Z0 h1 h2 h3 h4 => hT seq Z Z0 h1 h2 h3 h4
  have hcopy := infra_612_tiedFreeMixed_copy iA p y (pointOver K D hD0 j bN) ey ey hR le_rfl
    hidxlt hmix
  have he : ey.trans ey.symm = Equiv.refl p.idx := Equiv.self_trans_symm ey
  have hcopy' : IsTiedFreeMixed iA p (pointOver K D hD0 j bN) (Equiv.refl p.idx) := by
    rw [← he]
    exact hcopy
  exact hcopy'


end
end AEC
end

/-! ### From infra_10_3_swap_free_out -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:35-37
- step: bridge step (b'): a tied free lift of p₀ (`IsTiedFreeMixed`) to any object of the single-model scheme is not in the image of that object: the free lift of a nonalgebraic type is nonalgebraic.
- excerpt: aec.tex 3941 (Proposition 10.2) "over every $ M_{0} \leq_K A ∈ K $ of size \(λ_{0},\) there is exactly one nonalgebraic extension of $ p_{0}.$ This extension is its free lift."; 2688 (Proposition 6.12) "realize $ p $ in an extension $ B \ge A $ and then realize $ q^{B} $ in a further extension."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): bridge step (b') of `infra_10_3_swap_tail` (the converse direction of (b) needed when a tied product is read back as a configuration of Definition 10.3, step (e)). No paper statement changes. Proved (Dec 15): p₀ coded over M₀ is nonalgebraic (`RealizesStrong` reflects realization along `fH` to M₀, contradicting `D.nonalgebraic`), so Lemma 10.1 (`infra_10_1_remaining`, with an approximation sequence from `infra_78_exists_seq_ge` at σ = ℵ₀) makes its tied free lift nonalgebraic.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_10_3_swap_head -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:111-112
- step: the first entry of a swapped pair: if `z` is outside a size-λ₀ model holding the copy of M₀, `xs` and `y`, then `xs ++ [z]` is a product of copies of p₀ (the same amalgam witnesses it).
- excerpt: aec.tex 3963 "Products are permutation invariant, so independence is a property of the underlying finite set."; 2688 (Proposition 6.12) "Binary products are symmetric, with the indicated permutation of coordinates."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): formal step of `infra_10_3_sem_perm_swap`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_10_3_swap_inv -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:111-112
- step: inversion of the last step of a product of copies of p₀: a product `xs ++ [x]` comes from a product `xs`, a realization `x` of p₀, and (for nonempty `xs`) the amalgam witness that `x` is outside a size-λ₀ model holding the copy of M₀ and `xs`.
- excerpt: aec.tex 3963 "Products are permutation invariant, so independence is a property of the underlying finite set."; 2688 (Proposition 6.12) "Binary products are symmetric, with the indicated permutation of coordinates."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): formal step of `infra_10_3_sem_perm_swap` (reading off Proposition 6.12's construction of `SemProductIn`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_10_3_swap_symm -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/06-calculus.tex:573-578
- step: bridge step (d): for tied products `(tp(v) ⊗ p) ⊗ p` of coded tuples at level λ₀, exchanging the last two coordinates keeps the Galois type over the coded copy of M₀ (Proposition 6.12 clauses 2–4 at level λ₀).
- excerpt: aec.tex 2688 (Proposition 6.12) "The joint type of $ (x, y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices. Binary products are symmetric, with the indicated permutation of coordinates. Finite products associate, are permutation invariant, and commute with coordinate projections."; 3963 "These definitions do not depend on the section. ... Products are permutation invariant, so independence is a property of the underlying finite set."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): bridge step (d) of `infra_10_3_swap_tail`. Plan: `(tp(v) ⊗ p) ⊗ p = tp(v) ⊗ (p ⊗ p)` (clause 4), `p ⊗ p` symmetric (clause 3), independence of choices (clause 2). `proposition_6_12` hides its tail; λ₀ lies in the tail of its proof for σ = ℵ₀ (`lamClosed_wide_lt`), so the fill uses the level form behind it. No paper statement changes. Proved (Dec 15): `p ⊗ p` at level λ₀ (`infra_612_tied_exists_witness_aux`), its symmetry (`infra_612_tied_symm_copies`) makes it a product also for the swapped coordinate map (`infra_612_isProductTied_copy`); associativity (`infra_612_tied_assoc_copies`) once per coordinate map identifies `(tp(v) ⊗ p) ⊗ p` with the same `tp(v) ⊗ (p ⊗ p)`, and `SameGaloisType.trans_via` gives the swap; σ = ℵ₀, `lamClosed_rec0`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_swap_symm (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) :
    ∀ (S : Model K.τ) (hS : K.Mem S) (hSc : Model.card S = D.lam0)
      (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (iS : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq)) ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel S hS hSc))),
      K.Strong fS → (∀ m, iS.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) = (SMObject.ofModelEquiv S hS hSc) (fS m)) →
    ∀ (k : ℕ) (v : Fin k → S.carrier) (y z : S.carrier)
      (p : GaloisTypeRep K oneVertexShape (singleModelData_of_categorical K).scheme hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq)), p.ν = D.lam0 → #p.idx ≤ ℵ₀ →
    ∀ (E1 : ULift.{u} (Fin k) ⊕ p.idx ≃ ULift.{u} (Fin (k + 1)))
      (E2 : ULift.{u} (Fin (k + 1)) ⊕ p.idx ≃ ULift.{u} (Fin (k + 1 + 1))),
      (∀ i, E1 (Sum.inl i) = ⟨i.down.castSucc⟩) → (∀ j, E1 (Sum.inr j) = ⟨Fin.last k⟩) →
      (∀ i, E2 (Sum.inl i) = ⟨i.down.castSucc⟩) → (∀ j, E2 (Sum.inr j) = ⟨Fin.last (k + 1)⟩) →
      IsProductTied (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k))) (fun i => (SMObject.ofModelEquiv S hS hSc) (v i.down))) p (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) v y) i.down))) E1 →
      IsProductTied (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) v y) i.down))) p (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1 + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) (Fin.snoc (α := fun _ => S.carrier) v y) z) i.down))) E2 →
      SameGaloisType (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1 + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) (Fin.snoc (α := fun _ => S.carrier) v z) y) i.down))) (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1 + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) (Fin.snoc (α := fun _ => S.carrier) v y) z) i.down)))
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  intro S hS hSc fS iS hfS hiS k v y z p hpν hpσ E1 E2 hE1l hE1r hE2l hE2r h1 h2
  have hμ : D.lam0 ∈ (singleModelData_of_categorical K).eligible := hD0.2.1
  have hrec : D.lam0 ∈ recursionClosedLevels (singleModelData_of_categorical K) ℵ₀ :=
    lamClosed_rec0 K D hD0
  have hσμ : Order.succ ℵ₀ ≤ D.lam0 := Order.succ_le_of_lt hD0.1
  have hfin : ∀ n : ℕ, #(ULift.{u} (Fin n)) ≤ ℵ₀ := fun n => Cardinal.mk_le_aleph0
  -- p ⊗ p at level λ₀
  obtain ⟨yy, ey, hyν, -, hpp⟩ := infra_612_tied_exists_witness_aux
    (singleModelData_of_categorical K) ℵ₀ le_rfl hμ hrec hσμ hpν p.hν p.host p.incl
    p.incl_arrow p.idx p.val p hpν hpσ
  let ep : p.idx ⊕ p.idx ≃ (p.join yy).idx := Equiv.sumCongr (Equiv.refl p.idx) ey
  have hpp' : IsProductTied p p (p.join yy) ep := hpp
  have hppσ : #(p.join yy).idx ≤ ℵ₀ := by
    show #(p.idx ⊕ yy.idx) ≤ ℵ₀
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_le_of_le le_rfl hpσ ((Cardinal.mk_congr ey).symm.trans_le hpσ)
  -- symmetry of p ⊗ p (Proposition 6.12, binary symmetry)
  have hSym := infra_612_tied_symm_copies (singleModelData_of_categorical K) ℵ₀ le_rfl hμ hrec
    hσμ p p hpν hpν hpσ hpσ _ _ _ _ hpp' hpp' (p.join yy) (p.join yy) (Equiv.refl _)
    (Equiv.refl _) (SameGaloisType.refl _) (SameGaloisType.refl _) hyν hyν
  have hSym2 := infra_612_sameGalois_trans_equiv hSym ep
  simp only [Equiv.refl_trans, Equiv.symm_trans_self] at hSym2
  have hpp2 := infra_612_isProductTied_copy (singleModelData_of_categorical K) ℵ₀ le_rfl hμ hrec
    hσμ p p hpν hpν hpσ hpσ _ _ hpp' (p.join yy) _ hSym2 hyν
  obtain ⟨yJ, eyJ, hyJν, -, hJ⟩ := infra_612_tied_exists_witness_aux
    (singleModelData_of_categorical K) ℵ₀ le_rfl hμ hrec hσμ (rfl : D.lam0 = D.lam0) hμ
    (SMObject.ofModel S hS hSc) iS trivial (ULift.{u} (Fin k))
    (fun i => (SMObject.ofModel S hS hSc).occ ((SMObject.ofModelEquiv S hS hSc) (v i.down)))
    (p.join yy) hyν hppσ
  let t1 := (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k))) (fun i => (SMObject.ofModelEquiv S hS hSc) (v i.down)))
  let t2 := (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) v y) i.down)))
  let t3 := (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1 + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) (Fin.snoc (α := fun _ => S.carrier) v y) z) i.down)))
  let J := t1.join yJ
  let eJ : t1.idx ⊕ (p.join yy).idx ≃ J.idx := Equiv.sumCongr (Equiv.refl _) eyJ
  have hJ' : IsProductTied t1 (p.join yy) J eJ := hJ
  have h1' : IsProductTied t1 p t2 E1 := h1
  have h2' : IsProductTied t2 p t3 E2 := h2
  have A1 := infra_612_tied_assoc_copies (singleModelData_of_categorical K) ℵ₀ le_rfl hμ hrec
    hσμ t1 p p rfl hpν hpν (hfin k) hpσ hpσ t2 (p.join yy) t3 J E1 ep E2 eJ h1' h2' hpp' hJ' rfl hyν t3 J
    (Equiv.refl _) (Equiv.refl _) (SameGaloisType.refl _) (SameGaloisType.refl _) rfl hyJν
  have A2 := infra_612_tied_assoc_copies (singleModelData_of_categorical K) ℵ₀ le_rfl hμ hrec
    hσμ t1 p p rfl hpν hpν (hfin k) hpσ hpσ t2 (p.join yy) t3 J E1 _ E2 eJ h1' h2' hpp2 hJ' rfl hyν t3 J
    (Equiv.refl _) (Equiv.refl _) (SameGaloisType.refl _) (SameGaloisType.refl _) rfl hyJν
  simp only [Equiv.refl_trans] at A1 A2
  let α : t3.idx ≃ t1.idx ⊕ (p.idx ⊕ p.idx) :=
    E2.symm.trans ((E1.symm.sumCongr (Equiv.refl p.idx)).trans (Equiv.sumAssoc t1.idx p.idx p.idx))
  let β1 : J.idx ≃ t1.idx ⊕ (p.idx ⊕ p.idx) := eJ.symm.trans ((Equiv.refl t1.idx).sumCongr ep.symm)
  let sw : t1.idx ⊕ (p.idx ⊕ p.idx) ≃ t1.idx ⊕ (p.idx ⊕ p.idx) :=
    (Equiv.refl t1.idx).sumCongr (Equiv.sumComm p.idx p.idx)
  have A1' : SameGaloisType t3 J α β1 := A1
  have hβ2 : eJ.symm.trans
      ((Equiv.refl t1.idx).sumCongr (ep.trans ((ep.symm.trans (Equiv.sumComm p.idx p.idx)).trans ep).symm).symm)
      = β1.trans sw := by
    ext x
    simp [β1, sw, Function.comp_def]
  rw [hβ2] at A2
  have A2' : SameGaloisType t3 J α (β1.trans sw) := A2
  have B1 := infra_612_sameGalois_trans_equiv
    (infra_612_sameGalois_trans_equiv A1' sw) (β1.trans sw).symm
  have B2 := infra_612_sameGalois_trans_equiv A2' (β1.trans sw).symm
  simp only [Equiv.self_trans_symm] at B1 B2
  have G := SameGaloisType.trans_via B1 B2.symm ℵ₀ le_rfl hD0.1 (hfin _) hrec rfl hyJν rfl
  -- the swap of the last two coordinates
  let σs : t3.idx ≃ t3.idx :=
    Equiv.swap (⟨(Fin.last k).castSucc⟩ : ULift.{u} (Fin (k + 1 + 1))) ⟨Fin.last (k + 1)⟩
  have f1l : ∀ j : Fin k, E1.symm ⟨j.castSucc⟩ = Sum.inl ⟨j⟩ := fun j => by
    rw [Equiv.symm_apply_eq, hE1l]
  have f1r : ∀ j0 : p.idx, E1.symm ⟨Fin.last k⟩ = Sum.inr j0 := fun j0 => by
    rw [Equiv.symm_apply_eq, hE1r]
  have f2l : ∀ j : Fin (k + 1), E2.symm ⟨j.castSucc⟩ = Sum.inl ⟨j⟩ := fun j => by
    rw [Equiv.symm_apply_eq, hE2l]
  have f2r : ∀ j0 : p.idx, E2.symm ⟨Fin.last (k + 1)⟩ = Sum.inr j0 := fun j0 => by
    rw [Equiv.symm_apply_eq, hE2r]
  obtain ⟨j0⟩ : Nonempty p.idx := by
    rcases hc : E1.symm ⟨Fin.last k⟩ with a | j0
    · exfalso
      have h := E1.apply_symm_apply ⟨Fin.last k⟩
      rw [hc, hE1l] at h
      exact (Fin.castSucc_lt_last a.down).ne (congrArg ULift.down h)
    · exact ⟨j0⟩
  have hαs : ∀ i, α (σs i) = sw (α i) := by
    rintro ⟨i⟩
    refine Fin.lastCases ?_ (fun i' => Fin.lastCases ?_ (fun j => ?_) i') i
    · have hs : σs ⟨Fin.last (k + 1)⟩ = ⟨(Fin.last k).castSucc⟩ := Equiv.swap_apply_right _ _
      rw [hs]
      show Equiv.sumAssoc t1.idx p.idx p.idx (Equiv.sumCongr E1.symm (Equiv.refl p.idx) (E2.symm _)) =
        Sum.map id Sum.swap (Equiv.sumAssoc t1.idx p.idx p.idx (Equiv.sumCongr E1.symm (Equiv.refl p.idx) (E2.symm _)))
      simp [f2l, f2r j0, f1r j0]
      rfl
    · have hs : σs ⟨(Fin.last k).castSucc⟩ = ⟨Fin.last (k + 1)⟩ := Equiv.swap_apply_left _ _
      rw [hs]
      show Equiv.sumAssoc t1.idx p.idx p.idx (Equiv.sumCongr E1.symm (Equiv.refl p.idx) (E2.symm _)) =
        Sum.map id Sum.swap (Equiv.sumAssoc t1.idx p.idx p.idx (Equiv.sumCongr E1.symm (Equiv.refl p.idx) (E2.symm _)))
      simp [f2l, f2r j0, f1r j0]
      rfl
    · have hs : σs ⟨j.castSucc.castSucc⟩ = ⟨j.castSucc.castSucc⟩ := by
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h
          exact (Fin.castSucc_lt_last j).ne (Fin.castSucc_injective _ (congrArg ULift.down h))
        · intro h
          exact (Fin.castSucc_lt_last j.castSucc).ne (congrArg ULift.down h)
      rw [hs]
      show Equiv.sumAssoc t1.idx p.idx p.idx (Equiv.sumCongr E1.symm (Equiv.refl p.idx) (E2.symm _)) =
        Sum.map id Sum.swap (Equiv.sumAssoc t1.idx p.idx p.idx (Equiv.sumCongr E1.symm (Equiv.refl p.idx) (E2.symm _)))
      simp [f2l, f1l]
      rfl
  have G' : SameGaloisType t3 t3 σs.symm (Equiv.refl _) := by
    convert G using 2
    ext i
    simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply]
    rw [Equiv.eq_symm_apply]
    have hss : σs.symm i = σs i := rfl
    rw [hss]
    exact hαs i
  have hval : ∀ i, t3.val (σs.symm.symm i) = ((pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1 + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) (Fin.snoc (α := fun _ => S.carrier) v z) y) i.down)))).val i := by
    rintro ⟨i⟩
    simp only [Equiv.symm_symm]
    show (SMObject.ofModel S hS hSc).occ _ = (SMObject.ofModel S hS hSc).occ _
    congr 2
    refine Fin.lastCases ?_ (fun i' => Fin.lastCases ?_ (fun j => ?_) i') i
    · have hs : σs ⟨Fin.last (k + 1)⟩ = ⟨(Fin.last k).castSucc⟩ := Equiv.swap_apply_right _ _
      rw [hs]
      simp
    · have hs : σs ⟨(Fin.last k).castSucc⟩ = ⟨Fin.last (k + 1)⟩ := Equiv.swap_apply_left _ _
      rw [hs]
      simp
    · have hs : σs ⟨j.castSucc.castSucc⟩ = ⟨j.castSucc.castSucc⟩ := by
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h
          exact (Fin.castSucc_lt_last j).ne (Fin.castSucc_injective _ (congrArg ULift.down h))
        · intro h
          exact (Fin.castSucc_lt_last j.castSucc).ne (congrArg ULift.down h)
      rw [hs]
      simp
  rcases G' with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun i => ?_⟩
  have h := hv i
  rw [hval i] at h
  exact h

end
end AEC
end

/-! ### From infra_10_3_sem_map_strong -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:112-113
- step: product clause (map_strong): strong embeddings over M₀ preserve and reflect products.
- excerpt: aec.tex 3963 "The embeddings into that section preserve their types over $ M_{0}.$ ... Strong embeddings over $ M_{0}$ preserve and reflect both membership in P and finite independence."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): one of the six product clauses of Definition 10.3 (`MinimalTypeData.ProductAxioms`), proved for the products `MinimalTypeData.SemProduct` built as in Proposition 6.12, so that Theorem 14.5 has minimal data with the product clauses (`infra_14_5_point_data`).
- note: proof: preservation reads the same section inside the larger model; reflection takes a Löwenheim-Skolem section of the smaller model around M₀ and the entries, puts both sections in a third section of size λ₀ (aec.tex 3963 "Two sections lie in a third section of size \(λ_{0},\) by the Löwenheim--Skolem axiom and coherence"), and moves the product through it (`infra_10_3_sem_transfer_fwd`, `infra_10_3_sem_transfer_bwd`).
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): takes `hreal : D.RealizesStrong` (realization of p₀ does not depend on the section, aec.tex 3963), supplied by `infra_10_3_data`; without it the clause fails for arbitrary minimal data.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_sem_map_strong (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (M N : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier)
      (g : Language.Embedding K.τ M.carrier N.carrier) (xs : List M.carrier),
      K.Mem M → K.Mem N → K.Strong f → K.Strong g →
      (D.SemProduct M f xs ↔ D.SemProduct N (g.comp f) (xs.map g)) := by
  have infra_10_3_sem_transfer_bwd (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
      ∀ (S T : Model K.τ) (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
        (a : Language.Embedding K.τ S.carrier T.carrier) (ys : List S.carrier),
        K.Mem S → K.Mem T → K.Strong fS → K.Strong a →
        D.SemProductIn T (a.comp fS) (ys.map a) → D.SemProductIn S fS ys := by
    intro S T fS a ys hS hT hfS ha hp
    suffices key : ∀ zs, D.SemProductIn T (a.comp fS) zs →
        ∀ ys : List S.carrier, ys.map a = zs → D.SemProductIn S fS ys from key _ hp ys rfl
    intro zs hz
    induction hz with
    | nil =>
      intro ys hys
      rw [List.map_eq_nil_iff] at hys
      subst hys
      exact .nil
    | single b hb =>
      intro ys hys
      rcases ys with _ | ⟨c, _ | ⟨c', t⟩⟩
      · simp at hys
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hys
        subst hys
        exact .single c ((hreal S T fS a c hS hT hfS ha).mpr hb)
      · simp at hys
    | snoc zs z hzs hz hw ih =>
      intro ys hys
      obtain ⟨l1, l2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp hys
      rcases l2 with _ | ⟨c, _ | ⟨c', t⟩⟩
      · simp at h2
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2
        subst h2
        obtain ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hcomm, hxs, hx⟩ := hw
        refine .snoc l1 c (ih l1 h1) ((hreal S T fS a c hS hT hfS ha).mpr hz)
          ⟨W, h.comp a, B, d0, dW, hW, hB, K.strong_trans _ _ ha hh, hd0, hdW, hBc, ?_, ?_, ?_⟩
        · rw [← hcomm]
          rfl
        · intro y hy
          exact hxs (a y) (by rw [← h1]; exact List.mem_map_of_mem hy)
        · intro d
          exact hx d
      · simp at h2
  intro M N f g xs hM hN hf hg
  have hcl := hD0.closedLevel
  constructor
  · rintro (rfl | ⟨S, s, fS, ys, hS, hs, hfS, hSc, hsf, hp, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨S, g.comp s, fS, ys, hS, K.strong_trans _ _ hs hg, hfS, hSc, fun m => ?_,
        hp, ?_⟩
      · show g (s (fS m)) = g (f m)
        rw [hsf]
      · rw [List.map_map]
        rfl
  · rintro (h0 | ⟨S, s, fS, ys, hS, hs, hfS, hSc, hsf, hp, hys⟩)
    · exact Or.inl (List.map_eq_nil_iff.mp h0)
    · have hMc : D.lam0 ≤ Model.card M := by
        rw [← D.card_eq]
        exact Cardinal.mk_le_of_injective f.injective
      obtain ⟨S', s', hS', hs', hS'c, hcov⟩ := exists_strong_hull_exact_card K D.lam0
        hcl.ls_lt.le hcl.inf M hM hMc (Set.range f ∪ {x | x ∈ xs}) (by
          refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hcl.inf ?_ ?_)
          · exact Cardinal.mk_range_le.trans D.card_eq.le
          · exact (Set.Finite.lt_aleph0 (List.finite_toSet xs)).le.trans hcl.inf)
      have c1 : ∀ m, ∃ y, s' y = f m := fun m => hcov _ (Or.inl ⟨m, rfl⟩)
      have c2 : ∀ x ∈ xs, ∃ y, s' y = x := fun x hx => hcov _ (Or.inr hx)
      have hf'' : ∀ m, s' (factorEmbedding f s' c1 m) = f m :=
        fun m => congrArg (fun e => e m) (factorEmbedding_comp f s' c1)
      have hf''s : K.Strong (factorEmbedding f s' c1) := strongFactorEmbedding f s' hf hs' c1
      have lift : ∀ l : List M.carrier, (∀ x ∈ l, ∃ y, s' y = x) →
          ∃ zs : List S'.carrier, zs.map s' = l := by
        intro l
        induction l with
        | nil => exact fun _ => ⟨[], rfl⟩
        | cons x t ih =>
          intro hl
          obtain ⟨y, hy⟩ := hl x (by simp)
          obtain ⟨zs, hzs⟩ := ih (fun z hz => hl z (by simp [hz]))
          exact ⟨y :: zs, by simp [hy, hzs]⟩
      obtain ⟨zs, hzs⟩ := lift xs c2
      obtain ⟨Tm, u, a, b, hTm, hu, ha, hb, hTmc, eu1, eu2⟩ :=
        exists_section_two K D.lam0 hcl.ls_lt.le hcl.inf hN s (g.comp s') hs
          (K.strong_trans _ _ hs' hg) hSc hS'c
      have hp1 := infra_10_3_sem_transfer_fwd K D hD0 hreal S Tm fS a ys hS hTm hfS ha hSc
        hTmc hp
      have hab : a.comp fS = b.comp (factorEmbedding f s' c1) := by
        ext m
        apply u.injective
        show u (a (fS m)) = u (b (factorEmbedding f s' c1 m))
        rw [eu1, eu2, hsf]
        show g (f m) = g (s' (factorEmbedding f s' c1 m))
        rw [hf'']
      have e1 : (ys.map a).map u = xs.map g := by
        rw [List.map_map, ← hys]
        congr 1
        funext x
        exact eu1 x
      have e2 : (zs.map b).map u = xs.map g := by
        rw [List.map_map, ← hzs, List.map_map]
        congr 1
        funext x
        exact eu2 x
      have hlist : ys.map a = zs.map b := List.map_injective_iff.mpr u.injective (e1.trans e2.symm)
      rw [hab, hlist] at hp1
      have hp2 := infra_10_3_sem_transfer_bwd K D hD0 hreal S' Tm (factorEmbedding f s' c1) b zs
        hS' hTm hf''s hb hp1
      exact Or.inr ⟨S', s', factorEmbedding f s' c1, zs, hS', hs', hf''s, hS'c, hf'', hp2, hzs⟩

end
end AEC
end

/-! ### From infra_10_3_sem_step -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:108-113
- step: product clause (step): a realization of p₀ outside a size-λ₀ section extends a product there.
- excerpt: aec.tex 2688 (Proposition 6.12) "realize $ p $ in an extension $ B \ge A $ and then realize $ q^{B} $ in a further extension"; 3941 (Proposition 10.2) "there is exactly one nonalgebraic extension of $ p_{0}.$ This extension is its free lift."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): one of the six product clauses of Definition 10.3 (`MinimalTypeData.ProductAxioms`), proved for the products `MinimalTypeData.SemProduct` built as in Proposition 6.12, so that Theorem 14.5 has minimal data with the product clauses (`infra_14_5_point_data`).
- note: proof (Dec 15): move the product into N (`infra_10_3_sem_transfer_fwd`), take a Löwenheim-Skolem section T of N' around N and the new point, carry the product to T, and extend it there with witness amalgam T itself and base N.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): takes `hreal : D.RealizesStrong` (realization of p₀ does not depend on the section, aec.tex 3963), supplied by `infra_10_3_data`; without it the clause fails for arbitrary minimal data.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_sem_step (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (N N' : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier N.carrier)
      (g : Language.Embedding K.τ N.carrier N'.carrier) (xs : List N.carrier) (x : N'.carrier),
      K.Mem N → K.Mem N' → K.Strong f → K.Strong g → Model.card N = D.lam0 →
      D.SemProduct N f xs → D.realizes N' (g.comp f) x → (∀ y, g y ≠ x) →
      D.SemProduct N' (g.comp f) (xs.map g ++ [x]) := by
  intro N N' f g xs x hN hN' hf hg hcard hp hx hout
  have hcl := hD0.closedLevel
  have hpN : D.SemProductIn N f xs := by
    rcases hp with rfl | ⟨S, s, fS, ys, hS, hs, hfS, hSc, hsf, hp, rfl⟩
    · exact .nil
    · have h1 := infra_10_3_sem_transfer_fwd K D hD0 hreal S N fS s ys hS hN hfS hs hSc hcard hp
      have he : s.comp fS = f := by
        ext m
        exact hsf m
      rwa [he] at h1
  have hNc : D.lam0 ≤ Model.card N' := by
    rw [← hcard]
    exact Cardinal.mk_le_of_injective g.injective
  obtain ⟨T, u, hT, hu, hTc, hcov⟩ := exists_strong_hull_exact_card K D.lam0 hcl.ls_lt.le
    hcl.inf N' hN' hNc (Set.range g ∪ {x}) (by
      refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hcl.inf ?_ ?_)
      · exact Cardinal.mk_range_le.trans hcard.le
      · rw [Cardinal.mk_singleton]
        exact Cardinal.one_le_aleph0.trans hcl.inf)
  have c1 : ∀ y, ∃ z, u z = g y := fun y => hcov _ (Or.inl ⟨y, rfl⟩)
  obtain ⟨x', hx'⟩ := hcov x (Or.inr (Set.mem_singleton x))
  obtain ⟨g', hg's, hg'⟩ : ∃ g' : Language.Embedding K.τ N.carrier T.carrier,
      K.Strong g' ∧ ∀ y, u (g' y) = g y :=
    ⟨_, strongFactorEmbedding g u hg hu c1, fun y => congrArg (fun e => e y) (factorEmbedding_comp g u c1)⟩
  have hpT := infra_10_3_sem_transfer_fwd K D hD0 hreal N T f g' xs hN hT hf hg's hcard hTc hpN
  have hug : u.comp (g'.comp f) = g.comp f := by
    ext m
    exact hg' (f m)
  have hxT : D.realizes T (g'.comp f) x' := by
    rw [hreal T N' (g'.comp f) u x' hT hN' (K.strong_trans _ _ hf hg's) hu, hug, hx']
    exact hx
  have hnew : D.SemProductIn T (g'.comp f) (xs.map g' ++ [x']) :=
    .snoc _ _ hpT hxT ⟨T, Language.Embedding.refl K.τ T.carrier, N, f, g', hT, hN,
      K.strong_refl T hT, hf, hg's, hcard, by ext m; rfl,
      fun y hy => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
        exact ⟨z, rfl⟩,
      fun d hd => hout d (by
        rw [← hg' d, ← hx']
        exact congrArg u hd)⟩
  refine Or.inr ⟨T, u, g'.comp f, xs.map g' ++ [x'], hT, hu, K.strong_trans _ _ hf hg's, hTc,
    fun m => hg' (f m), hnew, ?_⟩
  have hfun : (⇑u ∘ ⇑g') = ⇑g := funext hg'
  rw [List.map_append, List.map_map, List.map_singleton, hx', hfun]

end
end AEC
end

/-! ### From infra_10_3_sem_tower -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:126-127
- step: product clause (tower): a product xs ++ [x] in a size-λ₀ section is realized with x outside a size-λ₀ model holding M₀ and xs, inside an amalgam of size λ₀.
- excerpt: aec.tex 3967 "an identification of two copies of that type is witnessed in an amalgam"; 2688 (Proposition 6.12) "realize $ p $ in an extension $ B \ge A $ and then realize $ q^{B} $ in a further extension. The joint type of $ (x, y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): one of the six product clauses of Definition 10.3 (`MinimalTypeData.ProductAxioms`), proved for the products `MinimalTypeData.SemProduct` built as in Proposition 6.12, so that Theorem 14.5 has minimal data with the product clauses (`infra_14_5_point_data`).
- note: proof (Dec 15): move the product into N (`infra_10_3_sem_transfer_fwd`); the last snoc step gives an amalgam, cut to size λ₀ around the images of N and B by Löwenheim-Skolem (`exists_section_two`); a singleton uses B = M₀, the new point lying outside M₀ by nonalgebraicity.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): takes `hreal : D.RealizesStrong` (realization of p₀ does not depend on the section, aec.tex 3963), supplied by `infra_10_3_data`; without it the clause fails for arbitrary minimal data.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_sem_tower (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (N : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier N.carrier)
      (xs : List N.carrier) (x : N.carrier),
      K.Mem N → K.Strong f → Model.card N = D.lam0 → D.SemProduct N f (xs ++ [x]) →
      ∃ (W : Model K.τ) (h : Language.Embedding K.τ N.carrier W.carrier)
        (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
        (dW : Language.Embedding K.τ B.carrier W.carrier),
        K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
        Model.card W = D.lam0 ∧ Model.card B = D.lam0 ∧ h.comp f = dW.comp d0 ∧
        (∀ y ∈ xs, ∃ d, dW d = h y) ∧ ∀ d, dW d ≠ h x := by
  intro N f xs x hN hf hcard hp
  have hcl := hD0.closedLevel
  have hpN : D.SemProductIn N f (xs ++ [x]) := by
    rcases hp with h0 | ⟨S, s, fS, ys, hS, hs, hfS, hSc, hsf, hp, hys⟩
    · simp at h0
    · have h1 := infra_10_3_sem_transfer_fwd K D hD0 hreal S N fS s ys hS hN hfS hs hSc hcard hp
      have he : s.comp fS = f := by
        ext m
        exact hsf m
      rwa [he, hys] at h1
  generalize hl : xs ++ [x] = l at hpN
  cases hpN with
  | nil => simp at hl
  | single a ha =>
    obtain ⟨rfl, rfl⟩ : xs = [] ∧ x = a := by
      rcases xs with _ | ⟨y, ys⟩
      · simpa using hl
      · simp at hl
    refine ⟨N, Language.Embedding.refl K.τ N.carrier, D.M0,
      Language.Embedding.refl K.τ D.M0.carrier, f, hN, D.inM0, K.strong_refl N hN,
      K.strong_refl _ D.inM0, hf, hcard, D.card_eq, by ext m; rfl, by simp, ?_⟩
    intro d hd
    apply D.nonalgebraic d
    have hfe : f.comp (Language.Embedding.refl K.τ D.M0.carrier) = f := by
      ext m
      rfl
    rw [hreal D.M0 N (Language.Embedding.refl K.τ D.M0.carrier) f d D.inM0 hN
      (K.strong_refl _ D.inM0) hf, hfe]
    have hd' : f d = x := hd
    rw [hd']
    exact ha
  | snoc xs' x' hxs' hx' hw =>
    obtain ⟨rfl, h2⟩ := List.append_inj' hl rfl
    simp only [List.cons.injEq, and_true] at h2
    subst h2
    obtain ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hcomm, hxs, hx⟩ := hw
    obtain ⟨W0, w, h0, dW0, hW0, hw, hh0, hdW0, hW0c, ew1, ew2⟩ :=
      exists_section_two K D.lam0 hcl.ls_lt.le hcl.inf hW h dW hh hdW hcard hBc
    refine ⟨W0, h0, B, d0, dW0, hW0, hB, hh0, hd0, hdW0, hW0c, hBc, ?_, ?_, ?_⟩
    · ext m
      apply w.injective
      show w (h0 (f m)) = w (dW0 (d0 m))
      rw [ew1, ew2]
      exact congrArg (fun e => e m) hcomm
    · intro y hy
      obtain ⟨d, hd⟩ := hxs y hy
      refine ⟨d, w.injective ?_⟩
      rw [ew1, ew2, hd]
    · intro d hd
      apply hx d
      rw [← ew1, ← ew2, hd]

end
end AEC
end

/-! ### From infra_10_3_swap_product -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/06-calculus.tex:571-578
- step: bridge step (c): a configuration of Definition 10.3 (entries `v` in a size-λ₀ model B ≥ M₀ of an amalgam, the new entry `x` a realization of p₀ outside B) is the tied product `tp(v) ⊗ p₀` (`IsProductTied`) of the coded tuples over the coded copy of M₀.
- excerpt: aec.tex 2688 (Proposition 6.12) "For bounded types $ p(x) $, $ q(y) $ over $ A $, realize $ p $ in an extension $ B \ge A $ and then realize $ q^{B} $ in a further extension. The joint type of $ (x, y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices."; 3961 "A finite ordered list of distinct points in $ P(M) $ is independent if its type over $ M\_0 $, computed in such a section, is the product of the corresponding copies of $ p\_0 $."; 3967 "an identification of two copies of that type is witnessed in an amalgam"
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): bridge step (c) of `infra_10_3_swap_tail`. Uses (b) for the last entry, coding a size-λ₀ section of the amalgam as the common host. No paper statement changes. Proved (Dec 15): a size-λ₀ section W′ of the amalgam containing S and B (`exists_section_two`); the coded B with the B-preimages of `v` is the realization of tp(v), the coded W′ point of `x` is the tied free lift of p₀ by (b) (`infra_10_3_swap_free`), and W′ itself witnesses both Galois identifications.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_10_3_swap_realize -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:126-127
- step: bridge step (e): a coded tuple `w` with the Galois type of a tied product `t ⊗ p₀`, its last coordinate on the p₀ factor, is a configuration of Definition 10.3: the earlier entries lie in a size-λ₀ model B ≥ M₀ of an amalgam and the last entry is outside B.
- excerpt: aec.tex 3967 "an identification of two copies of that type is witnessed in an amalgam"; 2688 (Proposition 6.12) "For bounded types $ p(x) $, $ q(y) $ over $ A $, realize $ p $ in an extension $ B \ge A $ and then realize $ q^{B} $ in a further extension. The joint type of $ (x, y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices."; 3961 "computed in such a section"
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): bridge step (e) of `infra_10_3_swap_tail`. Plan: the product's free lift is outside its host (b'); the Galois identification gives the amalgam; a size-λ₀ section of the host through the copy of M₀ and the earlier entries is B. No paper statement changes. REPAIR OF STUB DECOMPOSITION (Dec 15, fill): the stub now also assumes `t.ν = λ₀`, `j.ν = λ₀` and `#t.idx ≤ ℵ₀` (all true at its only use in `infra_10_3_swap_tail`, where t and j are coded tuples of S); without the levels the Galois identifications cannot be composed (transitivity of Galois types is available at the amalgamation level λ₀ only). Proved: a level-λ₀ product t ⊗ p₀ over the host of t (`infra_612_tied_exists_witness_aux`) is identified with j by independence of choices (`infra_612_tied_indep_copies`), composed with the given identification (`SameGaloisType.trans_via`); B is the host of t, the amalgam is the top of that identification, and the last entry is outside B by (b′).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_swap_realize (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (S : Model K.τ) (hS : K.Mem S) (hSc : Model.card S = D.lam0)
      (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (iS : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq)) ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel S hS hSc))),
      K.Strong fS → (∀ m, iS.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) = (SMObject.ofModelEquiv S hS hSc) (fS m)) →
    ∀ (k : ℕ) (w : Fin (k + 1) → S.carrier),
    ∀ (H : Model K.τ) (hH : K.Mem H) (hHc : Model.card H = D.lam0)
      (fH : Language.Embedding K.τ D.M0.carrier H.carrier) (b : H.carrier)
      (iH : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq)) ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel H hH hHc))),
      K.Strong fH → D.realizes H fH b →
      (∀ m, iH.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) = (SMObject.ofModelEquiv H hH hHc) (fH m)) →
    ∀ (t j : GaloisTypeRep K oneVertexShape (singleModelData_of_categorical K).scheme hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq))
      (E : t.idx ⊕ PUnit.{u+1} ≃ j.idx) (r : ULift.{u} (Fin (k + 1)) ≃ j.idx),
      t.ν = D.lam0 → j.ν = D.lam0 → #t.idx ≤ ℵ₀ →
      IsProductTied t (pointsOver K D hD0 iH trivial (idx := PUnit.{u+1}) (fun _ => (SMObject.ofModelEquiv H hH hHc) b)) j E → r ⟨Fin.last k⟩ = E (Sum.inr PUnit.unit) →
      SameGaloisType (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) (w i.down))) j r (Equiv.refl _) →
      (∃ (W : Model K.τ) (h : Language.Embedding K.τ S.carrier W.carrier)
        (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
        (dW : Language.Embedding K.τ B.carrier W.carrier),
        K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
        Model.card B = D.lam0 ∧ h.comp fS = dW.comp d0 ∧
        (∀ i : Fin (k), ∃ d, dW d = h ((fun i => w i.castSucc) i)) ∧ ∀ d, dW d ≠ h (w (Fin.last k))) := by
  have infra_10_3_swap_free_out (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
      ∀ (H : Model K.τ) (hH : K.Mem H) (hHc : Model.card H = D.lam0)
        (fH : Language.Embedding K.τ D.M0.carrier H.carrier) (b : H.carrier)
        (iH : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq)) ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel H hH hHc))),
        K.Strong fH → D.realizes H fH b →
        (∀ m, iH.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) = (SMObject.ofModelEquiv H hH hHc) (fH m)) →
      ∀ (μ : Cardinal.{u}) (hμ : μ ∈ (singleModelData_of_categorical K).eligible)
        (B : (singleModelData_of_categorical K).scheme.Object μ hμ) (f : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq)) ((singleModelData_of_categorical K).scheme.asSystem hμ B))
        (qB : GaloisTypeRep K oneVertexShape (singleModelData_of_categorical K).scheme hμ B) (eB : PUnit.{u+1} ≃ qB.idx),
        IsTiedFreeMixed f (pointsOver K D hD0 iH trivial (idx := PUnit.{u+1}) (fun _ => (SMObject.ofModelEquiv H hH hHc) b)) qB eB →
        ∀ x, qB.incl.onVertex PUnit.unit x ≠ (qB.val (eB PUnit.unit)).2 := by
    classical
    intro H hH hHc fH b iH hfH hb hiH μ hμ B f qB eB hT
    let P := singleModelData_of_categorical K
    have hL0 : D.lam0 ∈ P.eligible := hD0.2.1
    have h0 : ℵ₀ < D.lam0 := hD0.1
    have hrec1 : D.lam0 ∈ recursionClosedLevels P ℵ₀ := lamClosed_rec0 K D hD0
    have hνμ : D.lam0 ≤ μ := by
      have a := P.scheme.vertex_card hL0 (SMObject.ofModel D.M0 D.inM0 D.card_eq) PUnit.unit
      have b' := P.scheme.vertex_card hμ B PUnit.unit
      exact a.symm.le.trans
        ((Cardinal.mk_le_of_injective (f.onVertex PUnit.unit).injective).trans b'.le)
    let p := pointsOver K D hD0 iH trivial (idx := PUnit.{u+1})
      (fun _ => (SMObject.ofModelEquiv H hH hHc) b)
    have hp : ∀ (i : p.idx)
        (x' : ((P.scheme.asSystem hL0 (SMObject.ofModel D.M0 D.inM0 D.card_eq)).obj (p.val i).1).carrier),
        p.incl.onVertex (p.val i).1 x' ≠ (p.val i).2 := by
      intro i x' hx
      let m : D.M0.carrier := (SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq).symm x'
      have hxm : x' = (SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m :=
        ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq).apply_symm_apply x').symm
      have h1 : iH.onVertex PUnit.unit x' = (SMObject.ofModelEquiv H hH hHc) b := hx
      rw [hxm, hiH m] at h1
      have h2 : fH m = b := (SMObject.ofModelEquiv H hH hHc).injective h1
      have h3 := (hreal D.M0 H (Language.Embedding.refl K.τ D.M0.carrier) fH m D.inM0 hH
        (K.strong_refl D.M0 D.inM0) hfH).mpr
      have h4 : D.realizes H ((fH).comp (Language.Embedding.refl K.τ D.M0.carrier)) (fH m) := by
        rw [h2]; exact hb
      exact D.nonalgebraic m (h3 h4)
    obtain ⟨seq, ht, -, hlong⟩ := infra_78_exists_seq_ge P ℵ₀ le_rfl hL0 hrec1
      (Order.succ_le_of_lt h0) p rfl (by
        show #(PUnit.{u + 1}) ≤ ℵ₀
        exact Cardinal.mk_le_aleph0) (t := 1) (lt_of_lt_of_le one_lt_aleph0 h0.le)
    have hfreeM : General.IsTiedFreeMixed f p qB eB :=
      fun seq {ι} Z Z0 h1 h2 h3 h4 => hT seq Z Z0 h1 h2 h3 h4
    intro x hx
    exact infra_10_1_remaining P.scheme P.isWorkingPackage f trivial hνμ p qB eB
      ⟨Equiv.refl _⟩ hp seq hlong ht hfreeM (eB PUnit.unit) x hx
  classical
  intro S hS hSc fS iS hfS hiS k w H hH hHc fH b iH hfH hb hiH t j E r htν hjν htσ hprod hrE hsg
  have hμ : D.lam0 ∈ (singleModelData_of_categorical K).eligible := hD0.2.1
  have hrec : D.lam0 ∈ recursionClosedLevels (singleModelData_of_categorical K) ℵ₀ :=
    lamClosed_rec0 K D hD0
  have hσμ : Order.succ ℵ₀ ≤ D.lam0 := Order.succ_le_of_lt hD0.1
  have hqσ : #(PUnit.{u+1}) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  let q : GaloisTypeRep K oneVertexShape (singleModelData_of_categorical K).scheme hD0.2.1
      (SMObject.ofModel D.M0 D.inM0 D.card_eq) :=
    pointsOver K D hD0 iH trivial (idx := PUnit.{u+1}) (fun _ => (SMObject.ofModelEquiv H hH hHc) b)
  have hqν : q.ν = D.lam0 := rfl
  -- a product t ⊗ p₀ realized at level λ₀ over the host of t
  obtain ⟨y, ey, hyν, hT, hP⟩ := infra_612_tied_exists_witness_aux
    (singleModelData_of_categorical K) ℵ₀ le_rfl hμ hrec hσμ htν t.hν t.host t.incl
    t.incl_arrow t.idx t.val q hqν hqσ
  let eJ : t.idx ⊕ PUnit.{u+1} ≃ (t.join y).idx := Equiv.sumCongr (Equiv.refl t.idx) ey
  have hP' : IsProductTied t q (t.join y) eJ := hP
  have hprod' : IsProductTied t q j E := hprod
  -- independence of choices (Proposition 6.12) identifies j with it
  have hI := infra_612_tied_indep_copies (singleModelData_of_categorical K) ℵ₀ le_rfl hμ hrec hσμ
    t q hqν htσ hqσ j (t.join y) E eJ hprod' hP' j (t.join y) (Equiv.refl _) (Equiv.refl _)
    (SameGaloisType.refl _) (SameGaloisType.refl _) hjν hyν
  have hI2 := infra_612_sameGalois_trans_equiv hI E
  simp only [Equiv.refl_trans] at hI2
  have hI3 : SameGaloisType j (t.join y) (Equiv.refl _) (eJ.symm.trans E) := by
    convert hI2 using 2 <;> first | rfl | (ext a; exact (E.apply_symm_apply a).symm)
  have G := SameGaloisType.trans_via hsg hI3 ℵ₀ le_rfl hD0.1
    (Cardinal.mk_le_aleph0 (α := ULift.{u} (Fin (k + 1)))) hrec rfl hjν (show (t.join y).ν = D.lam0 from hyν)
  have hout := infra_10_3_swap_free_out K D hD0 hreal H hH hHc fH b iH hfH hb hiH t.ν t.hν t.host
    t.incl y ey hT
  rcases G with ⟨ρ, hρ, top, f1, f2, -, -, hcomm, hv⟩
  let e0 := SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq
  let eS := SMObject.ofModelEquiv S hS hSc
  have hval : ∀ a : (t.join y).idx,
      f1.onVertex PUnit.unit (eS (w ((r.trans (eJ.symm.trans E).symm).symm a).down)) =
        f2.onVertex PUnit.unit ((t.join y).val a).2 := by
    intro a
    have h1 := congrArg (fun o : Occurrence K oneVertexShape
        ((singleModelData_of_categorical K).scheme.asSystem hρ top) => o.2) (hv a)
    exact h1
  have hcm : ∀ m', f1.onVertex PUnit.unit (iS.onVertex PUnit.unit m') =
      f2.onVertex PUnit.unit (y.incl.onVertex PUnit.unit (t.incl.onVertex PUnit.unit m')) := by
    intro m'
    exact DFunLike.congr_fun (hcomm PUnit.unit) m'
  refine ⟨top.model, (f1.onVertex PUnit.unit).comp eS.toEmbedding, t.host.model,
    (t.incl.onVertex PUnit.unit).comp e0.toEmbedding,
    (f2.onVertex PUnit.unit).comp (y.incl.onVertex PUnit.unit), top.mem, t.host.mem,
    K.strong_trans _ _ (strong_of_equiv K eS hS) (f1.onVertex_strong PUnit.unit),
    K.strong_trans _ _ (strong_of_equiv K e0 D.inM0) (t.incl.onVertex_strong PUnit.unit),
    K.strong_trans _ _ (y.incl.onVertex_strong PUnit.unit) (f2.onVertex_strong PUnit.unit),
    t.host.card.trans htν, ?_, ?_, ?_⟩
  · ext m
    show f1.onVertex PUnit.unit (eS (fS m)) =
      f2.onVertex PUnit.unit (y.incl.onVertex PUnit.unit (t.incl.onVertex PUnit.unit (e0 m)))
    rw [← hiS m]
    exact hcm (e0 m)
  · intro i
    have hne : E.symm (r ⟨i.castSucc⟩) ≠ Sum.inr PUnit.unit := by
      intro h
      have h2 : r ⟨i.castSucc⟩ = r ⟨Fin.last k⟩ := by
        rw [hrE, ← h, Equiv.apply_symm_apply]
      exact (Fin.castSucc_lt_last i).ne (congrArg ULift.down (r.injective h2))
    obtain ⟨c, hc⟩ : ∃ c, E.symm (r ⟨i.castSucc⟩) = Sum.inl c := by
      rcases hE : E.symm (r ⟨i.castSucc⟩) with c | ⟨⟩
      · exact ⟨c, rfl⟩
      · exact absurd hE hne
    refine ⟨(t.val c).2, ?_⟩
    have h3 := hval (Sum.inl c)
    have hidx : (r.trans (eJ.symm.trans E).symm).symm (Sum.inl c) = ⟨i.castSucc⟩ := by
      have hE1 : E (Sum.inl c) = r ⟨i.castSucc⟩ := (E.symm_apply_eq.mp hc).symm
      show r.symm (E (eJ.symm (Sum.inl c))) = _
      have hJ1 : eJ.symm (Sum.inl c) = Sum.inl c := rfl
      rw [hJ1, hE1, Equiv.symm_apply_apply]
    rw [hidx] at h3
    exact h3.symm
  · intro d hd
    have h3 := hval (Sum.inr (ey PUnit.unit))
    have hidx : (r.trans (eJ.symm.trans E).symm).symm (Sum.inr (ey PUnit.unit)) = ⟨Fin.last k⟩ := by
      show r.symm (E (eJ.symm (Sum.inr (ey PUnit.unit)))) = _
      have hJ1 : eJ.symm (Sum.inr (ey PUnit.unit)) = Sum.inr PUnit.unit := by
        exact congrArg Sum.inr (Subsingleton.elim (α := PUnit.{u+1}) _ _)
      rw [hJ1, ← hrE, Equiv.symm_apply_apply]
    rw [hidx] at h3
    have h4 : f2.onVertex PUnit.unit (y.incl.onVertex PUnit.unit d) =
        f2.onVertex PUnit.unit (y.val (ey PUnit.unit)).2 := hd.trans h3
    exact hout d ((f2.onVertex PUnit.unit).injective h4)

end
end AEC
end

/-! ### From infra_10_3_swap_tail -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:111-112
- step: symmetry for the last two entries: if `y` is freely realized over the earlier entries `l`, and `z` is outside a size-λ₀ model holding the copy of M₀, `l` and `y`, then `y` is outside some size-λ₀ model holding the copy of M₀, `l` and `z` (in an amalgam with the section).
- excerpt: aec.tex 3963 "Products are permutation invariant, so independence is a property of the underlying finite set."; 2688 (Proposition 6.12) "Binary products are symmetric, with the indicated permutation of coordinates."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the only non-formal content of `infra_10_3_sem_perm_swap`. Open: it is the binary symmetry clause of Proposition 6.12 (with associativity, to pass the earlier entries `l`), proved in the single-model scheme (`proposition_6_12`, clauses 3 and 4, AEC/Section6/ProductTied.lean). It does not follow from the fields of `MinimalTypeData` with `RealizesStrong` alone: those give one Galois type for each nonalgebraic extension of p₀ over each size-λ₀ model (`unique_ext`), but the witnessing model for `z` need not contain the witnessing model for `y`, so comparing the two orders needs Proposition 6.12's independence of choices and symmetry. Bridge plan (to be split once its statements are fixed): (a) code the section and the copy of M₀ as level-λ₀ objects of `(singleModelData_of_categorical K).scheme` (`SMObject.ofModel`, λ₀ eligible by `hD0`; tuples by `pointsOver`); (b) Proposition 10.2's last sentence, "This extension is its free lift": a realization of p₀ outside a size-λ₀ model is a tied free lift of p₀ (`IsTiedFreeMixed`), by Lemma 10.1 and `unique_ext`; (c) the two configurations are tied products `(tp(l) ⊗ p₀) ⊗ p₀` (`IsProductTied`); (d) clauses 3 and 4 of `proposition_6_12` at level λ₀ (`lamClosed_wide_lt` places λ₀ in its tail for σ = ℵ₀) give the same Galois type with the last two coordinates exchanged; (e) a tied product realizes the swapped configuration (Lemma 10.1), and the Galois identification gives the amalgam with the section.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15, split): now the assembly of the bridge (a)–(e): `infra_10_3_swap_code` (a), `infra_10_3_swap_free` (b) and `infra_10_3_swap_free_out` (b'), `infra_10_3_swap_product` (c), `infra_10_3_swap_symm` (d), `infra_10_3_swap_realize` (e). The configuration (l, y, z) is the tied product (tp(l) ⊗ p₀) ⊗ p₀ by (c) twice, (d) exchanges y and z, and (e) reads the exchanged tuple back as a configuration. The first step's witness comes from the `snoc` case of `SemProductIn` (for l = [], the copy of M₀ itself, by nonalgebraicity).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_10_3_sem_perm_swap -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:111-112
- step: binary symmetry of products inside a size-λ₀ section: the last two entries of a product of copies of p₀ may be exchanged (Proposition 6.12, "Binary products are symmetric").
- excerpt: aec.tex 3963 "Products are permutation invariant, so independence is a property of the underlying finite set."; 2688 (Proposition 6.12) "Binary products are symmetric, with the indicated permutation of coordinates. Finite products associate, are permutation invariant, and commute with coordinate projections."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the only non-formal step of the permutation clause `infra_10_3_sem_perm`; every other permutation is assembled from it there (a snoc witness depends only on the set of earlier entries). Open: the paper takes it from Proposition 6.12's symmetry clause (proved in the general single-model scheme, `proposition_6_12`, AEC/Section6/ProductTied.lean). Using it needs a bridge from `SemProductIn` over size-λ₀ models to `IsProductTied` over `(singleModelData_of_categorical K).scheme` objects at level λ₀ (λ₀ in the tail of Proposition 6.12 for σ = ℵ₀); no such bridge exists yet.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15, split): assembled from `infra_10_3_swap_inv` (reading off the last two snoc steps), `infra_10_3_swap_head` (`l ++ [z]` is a product, by the witness for `z`) and `infra_10_3_swap_tail` (the symmetry content: `y` is outside a size-λ₀ model holding `l` and `z`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_10_3_sem_perm -/
section
/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:111-112
- step: product clause (perm): products are permutation invariant.
- excerpt: aec.tex 3963 "Products are permutation invariant, so independence is a property of the underlying finite set."; 2688 (Proposition 6.12) "Finite products associate, are permutation invariant, and commute with coordinate projections."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): one of the six product clauses of Definition 10.3 (`MinimalTypeData.ProductAxioms`), proved for the products `MinimalTypeData.SemProduct` built as in Proposition 6.12, so that Theorem 14.5 has minimal data with the product clauses (`infra_14_5_point_data`).
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): assembled from the binary swap of the last two entries (`infra_10_3_sem_perm_swap`, the symmetry clause of Proposition 6.12); permutations of earlier entries pass through because a snoc witness depends only on the set of earlier entries; lifted from the section by injectivity of the section map.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): takes `hreal : D.RealizesStrong` (realization of p₀ does not depend on the section, aec.tex 3963), supplied by `infra_10_3_data`; without it the clause fails for arbitrary minimal data.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_3_sem_perm (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier) (xs ys : List M.carrier),
      xs.Perm ys → D.SemProduct M f xs → D.SemProduct M f ys := by
  have infra_10_3_swap_head (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K)
      (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier)
      (xs : List M.carrier) (y z : M.carrier) :
      D.SemProductIn M f xs → D.realizes M f z →
        (∃ (W : Model K.τ) (h : Language.Embedding K.τ M.carrier W.carrier)
          (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
          (dW : Language.Embedding K.τ B.carrier W.carrier),
          K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
          Model.card B = D.lam0 ∧ h.comp f = dW.comp d0 ∧
          (∀ w ∈ (xs ++ [y]), ∃ d, dW d = h w) ∧ ∀ d, dW d ≠ h z) →
        D.SemProductIn M f (xs ++ [z]) := by
    intro hxs hz hw
    obtain ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hc, hmem, hout⟩ := hw
    exact MinimalTypeData.SemProductIn.snoc xs z hxs hz
      ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hc,
        fun w hw' => hmem w (List.mem_append_left _ hw'), hout⟩
  have infra_10_3_swap_inv (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K)
      (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier)
      (xs : List M.carrier) (x : M.carrier) :
      D.SemProductIn M f (xs ++ [x]) →
        D.SemProductIn M f xs ∧ D.realizes M f x ∧
        (xs ≠ [] → ∃ (W : Model K.τ) (h : Language.Embedding K.τ M.carrier W.carrier)
          (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
          (dW : Language.Embedding K.τ B.carrier W.carrier),
          K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
          Model.card B = D.lam0 ∧ h.comp f = dW.comp d0 ∧
          (∀ w ∈ xs, ∃ d, dW d = h w) ∧ ∀ d, dW d ≠ h x) := by
    intro h
    generalize hl : xs ++ [x] = L at h
    cases h with
    | nil => simp at hl
    | single a ha =>
      rcases xs with _ | ⟨b, t⟩
      · simp only [List.nil_append, List.cons.injEq, and_true] at hl
        subst hl
        exact ⟨MinimalTypeData.SemProductIn.nil, ha, fun hne => absurd rfl hne⟩
      · simp at hl
    | snoc ys y hys hy hw =>
      obtain ⟨h1, h2⟩ := List.append_inj' hl rfl
      simp only [List.cons.injEq, and_true] at h2
      subst h1
      subst h2
      exact ⟨hys, hy, fun _ => hw⟩
  have infra_10_3_swap_tail (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
      ∀ (S : Model K.τ) (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
        (l : List S.carrier) (y z : S.carrier),
        K.Mem S → K.Strong fS → Model.card S = D.lam0 →
        D.SemProductIn S fS (l ++ [y]) → D.realizes S fS z →
        (∃ (W : Model K.τ) (h : Language.Embedding K.τ S.carrier W.carrier)
          (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
          (dW : Language.Embedding K.τ B.carrier W.carrier),
          K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
          Model.card B = D.lam0 ∧ h.comp fS = dW.comp d0 ∧
          (∀ w ∈ (l ++ [y]), ∃ d, dW d = h w) ∧ ∀ d, dW d ≠ h z) →
        ∃ (W : Model K.τ) (h : Language.Embedding K.τ S.carrier W.carrier)
          (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
          (dW : Language.Embedding K.τ B.carrier W.carrier),
          K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
          Model.card B = D.lam0 ∧ h.comp fS = dW.comp d0 ∧
          (∀ w ∈ (l ++ [z]), ∃ d, dW d = h w) ∧ ∀ d, dW d ≠ h y := by
    have infra_10_3_swap_product (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
        (D : MinimalTypeData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
        ∀ (S : Model K.τ) (hS : K.Mem S) (hSc : Model.card S = D.lam0)
          (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
          (iS : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq)) ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel S hS hSc))),
          K.Strong fS → (∀ m, iS.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) = (SMObject.ofModelEquiv S hS hSc) (fS m)) →
        ∀ (k : ℕ) (v : Fin k → S.carrier) (x : S.carrier),
          D.realizes S fS x → (∃ (W : Model K.τ) (h : Language.Embedding K.τ S.carrier W.carrier)
            (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
            (dW : Language.Embedding K.τ B.carrier W.carrier),
            K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
            Model.card B = D.lam0 ∧ h.comp fS = dW.comp d0 ∧
            (∀ i : Fin (k), ∃ d, dW d = h (v i)) ∧ ∀ d, dW d ≠ h x) →
        ∀ (H : Model K.τ) (hH : K.Mem H) (hHc : Model.card H = D.lam0)
          (fH : Language.Embedding K.τ D.M0.carrier H.carrier) (b : H.carrier)
          (iH : SystemArrow K oneVertexShape ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq)) ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel H hH hHc))),
          K.Strong fH → D.realizes H fH b →
          (∀ m, iH.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) = (SMObject.ofModelEquiv H hH hHc) (fH m)) →
        ∀ (E : ULift.{u} (Fin k) ⊕ PUnit.{u+1} ≃ ULift.{u} (Fin (k + 1))),
          (∀ i, E (Sum.inl i) = ⟨i.down.castSucc⟩) → E (Sum.inr PUnit.unit) = ⟨Fin.last k⟩ →
          IsProductTied (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k))) (fun i => (SMObject.ofModelEquiv S hS hSc) (v i.down))) (pointsOver K D hD0 iH trivial (idx := PUnit.{u+1}) (fun _ => (SMObject.ofModelEquiv H hH hHc) b)) (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1))) (fun i => (SMObject.ofModelEquiv S hS hSc) ((Fin.snoc (α := fun _ => S.carrier) v x) i.down))) E := by
      classical
      intro S hS hSc fS iS hfS hiS k v x hx hamal H hH hHc fH b iH hfH hb hiH E hEl hEr
      obtain ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hcomm, hv, hxout⟩ := hamal
      have hls : lsNumber K ≤ D.lam0 := hD0.closedLevel.ls_lt.le
      obtain ⟨W', s, gS, gB, hW', hs, hgS, hgB, hW'c, hsS, hsB⟩ :=
        exists_section_two K D.lam0 hls hD0.1.le hW h dW hh hdW hSc hBc
      choose d hd using hv
      obtain ⟨iB, hiB⟩ := infra_10_3_swap_code K D hD0 D.M0 B D.inM0 hB D.card_eq hBc d0 hd0
      obtain ⟨jS, hjS⟩ := infra_10_3_swap_code K D hD0 S W' hS hW' hSc hW'c gS hgS
      obtain ⟨jB, hjB⟩ := infra_10_3_swap_code K D hD0 B W' hB hW' hBc hW'c gB hgB
      have hgSB : ∀ m, gS (fS m) = gB (d0 m) := fun m =>
        s.injective (by rw [hsS, hsB]; exact DFunLike.congr_fun hcomm m)
      have hgv : ∀ i, gS (v i) = gB (d i) := fun i => s.injective (by rw [hsS, hsB, hd])
      have hxW : D.realizes W' (gB.comp d0) (gS x) := by
        have e1 : gB.comp d0 = gS.comp fS := by
          ext m
          exact (hgSB m).symm
        rw [e1]
        exact (hreal S W' fS gS x hS hW' hfS hgS).mp hx
      have hxout' : ∀ y, gB y ≠ gS x := fun y hy => hxout y (by rw [← hsB, hy, hsS])
      have hfree := infra_10_3_swap_free K D hD0 hreal H hH hHc fH b iH hfH hb hiH B W' hB hW' hBc
        hW'c d0 gB (gS x) iB jB hd0 hgB hiB hjB hxW hxout'
      have hbase : ∀ m', jS.onVertex PUnit.unit (iS.onVertex PUnit.unit m') =
          jB.onVertex PUnit.unit (iB.onVertex PUnit.unit m') := by
        intro m'
        obtain ⟨m, rfl⟩ := (SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq).surjective m'
        rw [hiS, hjS, hiB, hjB, hgSB]
      refine ⟨pointsOver K D hD0 iB trivial (idx := ULift.{u} (Fin k))
          (fun i => SMObject.ofModelEquiv B hB hBc (d i.down)), Equiv.refl _, ?_,
        pointsOver K D hD0 jB trivial (idx := PUnit.{u+1})
          (fun _ => SMObject.ofModelEquiv W' hW' hW'c (gS x)), Equiv.refl _, hfree, ?_⟩
      · refine ⟨D.lam0, hD0.2.1, SMObject.ofModel W' hW' hW'c, jS, jB, trivial, trivial, ?_, ?_⟩
        · intro u
          cases u
          ext m'
          exact hbase m'
        · intro i
          refine Sigma.ext rfl (heq_of_eq ?_)
          show jS.onVertex PUnit.unit (SMObject.ofModelEquiv S hS hSc (v i.down)) =
            jB.onVertex PUnit.unit (SMObject.ofModelEquiv B hB hBc (d i.down))
          rw [hjS, hjB, hgv]
      · refine ⟨D.lam0, hD0.2.1, SMObject.ofModel W' hW' hW'c, jS, SystemArrow.refl _, trivial, trivial,
          ?_, ?_⟩
        · intro u
          cases u
          ext m'
          exact hbase m'
        · rintro (i | ⟨⟩)
          · have hEi : E (Sum.inl i) = ⟨i.down.castSucc⟩ := hEl i
            refine Sigma.ext rfl (heq_of_eq ?_)
            show jS.onVertex PUnit.unit (SMObject.ofModelEquiv S hS hSc
                ((Fin.snoc (α := fun _ => S.carrier) v x) (E (Sum.inl i)).down)) =
              jB.onVertex PUnit.unit (SMObject.ofModelEquiv B hB hBc (d i.down))
            rw [hEi]
            simp only [Fin.snoc_castSucc]
            rw [hjS, hjB, hgv]
          · refine Sigma.ext rfl (heq_of_eq ?_)
            show jS.onVertex PUnit.unit (SMObject.ofModelEquiv S hS hSc
                ((Fin.snoc (α := fun _ => S.carrier) v x) (E (Sum.inr PUnit.unit)).down)) =
              SMObject.ofModelEquiv W' hW' hW'c (gS x)
            rw [hEr]
            simp only [Fin.snoc_last]
            rw [hjS]
    classical
    intro S fS l y z hS hfS hSc hprod hz hwit
    -- the product equivalences Fin n ⊕ PUnit ≃ Fin (n + 1)
    have hE : ∀ n : ℕ, ∃ E : ULift.{u} (Fin n) ⊕ PUnit.{u+1} ≃ ULift.{u} (Fin (n + 1)),
        (∀ i, E (Sum.inl i) = ⟨i.down.castSucc⟩) ∧ ∀ j, E (Sum.inr j) = ⟨Fin.last n⟩ := by
      intro n
      refine ⟨(Equiv.sumCongr Equiv.ulift (Equiv.ofUnique PUnit.{u+1} (Fin 1))).trans
        (finSumFinEquiv.trans Equiv.ulift.symm), fun i => ?_, fun j => ?_⟩
      · rfl
      · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
        congr 1
    -- the copy of M₀, the section, and a reference realization of p₀
    obtain ⟨iS, hiS⟩ := infra_10_3_swap_code K D hD0 D.M0 S D.inM0 hS D.card_eq hSc fS hfS
    obtain ⟨H, g, b, hH, hg, hHc, hb, hbout⟩ :=
      D.exists_ext D.M0 (Language.Embedding.refl K.τ D.M0.carrier) D.inM0
        (K.strong_refl _ D.inM0) D.card_eq
    rw [Language.Embedding.comp_refl] at hb
    obtain ⟨iH, hiH⟩ := infra_10_3_swap_code K D hD0 D.M0 H D.inM0 hH D.card_eq hHc g hg
    -- the earlier configuration (l, y)
    have hy : D.realizes S fS y ∧ (∃ (W : Model K.τ) (h : Language.Embedding K.τ S.carrier W.carrier)
          (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
          (dW : Language.Embedding K.τ B.carrier W.carrier),
          K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
          Model.card B = D.lam0 ∧ h.comp fS = dW.comp d0 ∧
          (∀ w ∈ l, ∃ d, dW d = h w) ∧ ∀ d, dW d ≠ h y) := by
      generalize hL : l ++ [y] = L at hprod
      cases hprod with
      | nil => simp at hL
      | single a ha =>
        obtain ⟨h1, h2⟩ := List.append_inj' (hL.trans (List.nil_append [a]).symm) rfl
        subst h1
        simp only [List.cons.injEq, and_true] at h2
        subst h2
        refine ⟨ha, S, Language.Embedding.refl K.τ S.carrier, D.M0,
          Language.Embedding.refl K.τ D.M0.carrier, fS, hS, D.inM0, K.strong_refl _ hS,
          K.strong_refl _ D.inM0, hfS, D.card_eq, ?_, by simp, ?_⟩
        · rw [Language.Embedding.refl_comp, Language.Embedding.comp_refl]
        · intro d hd
          have h0 := (hreal D.M0 S (Language.Embedding.refl K.τ D.M0.carrier) fS d D.inM0 hS
            (K.strong_refl _ D.inM0) hfS).2
          rw [Language.Embedding.comp_refl] at h0
          exact D.nonalgebraic d (h0 (by simpa [hd] using ha))
      | snoc xs x hxs hx hw =>
        obtain ⟨h1, h2⟩ := List.append_inj' hL rfl
        subst h1
        simp only [List.cons.injEq, and_true] at h2
        subst h2
        exact ⟨hx, hw⟩
    obtain ⟨hyr, W1, h1, B1, d01, dW1, hW1, hB1, hh1, hd01, hdW1, hB1c, hc1, hin1, hout1⟩ := hy
    -- Fin-indexed forms
    set k := l.length with hk
    set v : Fin k → S.carrier := fun i => l.get i with hv
    have hvy : ∀ i : Fin (k + 1), Fin.snoc (α := fun _ => S.carrier) v y i ∈ l ++ [y] := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp [hv, List.get_mem]
    obtain ⟨E1, hE1l, hE1r⟩ := hE k
    obtain ⟨E2, hE2l, hE2r⟩ := hE (k + 1)
    have hc1' := infra_10_3_swap_product K D hD0 hreal S hS hSc fS iS hfS hiS k v y hyr
      ⟨W1, h1, B1, d01, dW1, hW1, hB1, hh1, hd01, hdW1, hB1c, hc1,
        fun i => hin1 _ (by simp [hv, List.get_mem]), hout1⟩
      H hH hHc g b iH hg hb hiH E1 hE1l (hE1r _)
    obtain ⟨W2, h2, B2, d02, dW2, hW2, hB2, hh2, hd02, hdW2, hB2c, hc2, hin2, hout2⟩ := hwit
    have hc2' := infra_10_3_swap_product K D hD0 hreal S hS hSc fS iS hfS hiS (k + 1)
      (Fin.snoc (α := fun _ => S.carrier) v y) z hz
      ⟨W2, h2, B2, d02, dW2, hW2, hB2, hh2, hd02, hdW2, hB2c, hc2,
        fun i => hin2 _ (hvy i), hout2⟩
      H hH hHc g b iH hg hb hiH E2 hE2l (hE2r _)
    have hsym := infra_10_3_swap_symm K D hD0 S hS hSc fS iS hfS hiS k v y z
      (pointsOver K D hD0 iH trivial (idx := PUnit.{u+1}) (fun _ => SMObject.ofModelEquiv H hH hHc b))
      rfl (by exact Cardinal.mk_le_aleph0 (α := PUnit.{u+1}))
      E1 E2 hE1l hE1r hE2l hE2r hc1' hc2'
    obtain ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hc, hin, hout⟩ :=
      infra_10_3_swap_realize K D hD0 hreal S hS hSc fS iS hfS hiS (k + 1)
        (Fin.snoc (α := fun _ => S.carrier) (Fin.snoc (α := fun _ => S.carrier) v z) y)
        H hH hHc g b iH hg hb hiH
        (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1))) (fun i => SMObject.ofModelEquiv S hS hSc ((Fin.snoc (α := fun _ => S.carrier) v y) i.down)))
        (pointsOver K D hD0 iS trivial (idx := ULift.{u} (Fin (k + 1 + 1))) (fun i => SMObject.ofModelEquiv S hS hSc ((Fin.snoc (α := fun _ => S.carrier) (Fin.snoc (α := fun _ => S.carrier) v y) z) i.down)))
        E2 (Equiv.refl _) rfl rfl (Cardinal.mk_le_aleph0 (α := ULift.{u} (Fin (k + 1)))) hc2' (hE2r _).symm hsym
    refine ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hc, ?_, ?_⟩
    · intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨i, rfl⟩ := List.get_of_mem hw
        simpa [hv] using hin i.castSucc
      · simp only [List.mem_singleton] at hw
        subst hw
        simpa using hin (Fin.last k)
    · simpa using hout
  have infra_10_3_sem_perm_swap (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
      ∀ (S : Model K.τ) (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
        (l : List S.carrier) (y z : S.carrier),
        K.Mem S → K.Strong fS → Model.card S = D.lam0 →
        D.SemProductIn S fS (l ++ [y, z]) → D.SemProductIn S fS (l ++ [z, y]) := by
    intro S fS l y z hS hfS hSc h
    have h' : D.SemProductIn S fS ((l ++ [y]) ++ [z]) := by simpa using h
    obtain ⟨hly, hz, hw⟩ := infra_10_3_swap_inv K D S fS (l ++ [y]) z h'
    have hw' := hw (by simp)
    obtain ⟨hl, hy, -⟩ := infra_10_3_swap_inv K D S fS l y hly
    have hlz := infra_10_3_swap_head K D S fS l y z hl hz hw'
    have hw2 := infra_10_3_swap_tail K D hD0 hreal S fS l y z hS hfS hSc hly hz hw'
    have h2 : D.SemProductIn S fS ((l ++ [z]) ++ [y]) :=
      MinimalTypeData.SemProductIn.snoc _ _ hlz hy hw2
    simpa using h2
  intro M f xs ys hperm hp
  have key : ∀ (S : Model K.τ) (fS : Language.Embedding K.τ D.M0.carrier S.carrier),
      K.Mem S → K.Strong fS → Model.card S = D.lam0 → ∀ l1 l2 : List S.carrier, l1.Perm l2 →
      D.SemProductIn S fS l1.reverse → D.SemProductIn S fS l2.reverse := by
    intro S fS hS hfS hSc l1 l2 h
    induction h with
    | nil => exact id
    | @cons x l1 l2 h ih =>
      intro hq
      rw [List.reverse_cons] at hq ⊢
      generalize hL : l1.reverse ++ [x] = L at hq
      cases hq with
      | nil => simp at hL
      | single a ha =>
        have h1 : l1 = [] ∧ x = a := by
          rcases l1 with _ | ⟨b, t⟩
          · simp only [List.reverse_nil, List.nil_append, List.cons.injEq, and_true] at hL
            exact ⟨rfl, hL⟩
          · have hlen := congrArg List.length hL
            simp at hlen
        obtain ⟨rfl, rfl⟩ := h1
        rw [h.nil_eq.symm]
        exact .single x ha
      | snoc zs z hzs hz hw =>
        obtain ⟨rfl, h2⟩ := List.append_inj' hL rfl
        simp only [List.cons.injEq, and_true] at h2
        subst h2
        obtain ⟨W, hh, B, d0, dW, hW, hB, hhs, hd0, hdW, hBc, hcomm, hxs, hx⟩ := hw
        exact .snoc _ _ (ih hzs) hz ⟨W, hh, B, d0, dW, hW, hB, hhs, hd0, hdW, hBc, hcomm,
          fun y hy => hxs y (by
            rw [List.mem_reverse] at hy ⊢
            exact h.mem_iff.mpr hy), hx⟩
    | swap x y l =>
      intro hq
      have e1 : (y :: x :: l).reverse = l.reverse ++ [x, y] := by simp
      have e2 : (x :: y :: l).reverse = l.reverse ++ [y, x] := by simp
      rw [e1] at hq
      rw [e2]
      exact infra_10_3_sem_perm_swap K D hD0 hreal S fS l.reverse x y hS hfS hSc hq
    | trans _ _ ih1 ih2 => exact fun hq => ih2 (ih1 hq)
  rcases hp with rfl | ⟨S, s, fS, zs, hS, hs, hfS, hSc, hsf, hz, rfl⟩
  · exact Or.inl hperm.nil_eq.symm
  · have lift : ∀ l : List M.carrier, (∀ x ∈ l, ∃ w, s w = x) →
        ∃ ws : List S.carrier, ws.map s = l := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨[], rfl⟩
      | cons x t ih =>
        intro hl
        obtain ⟨w, hw⟩ := hl x (by simp)
        obtain ⟨ws, hws⟩ := ih (fun z hz => hl z (by simp [hz]))
        exact ⟨w :: ws, by simp [hw, hws]⟩
    obtain ⟨ws, hws⟩ := lift ys (fun y hy => by
      obtain ⟨w, -, hw⟩ := List.mem_map.mp (hperm.mem_iff.mpr hy)
      exact ⟨w, hw⟩)
    have hzw : zs.Perm ws := (List.map_perm_map_iff s.injective).mp (by rw [hws]; exact hperm)
    refine Or.inr ⟨S, s, fS, ws, hS, hs, hfS, hSc, hsf, ?_, hws⟩
    have h3 := key S fS hS hfS hSc zs.reverse ws.reverse
      ((List.reverse_perm zs).trans (hzw.trans (List.reverse_perm ws).symm))
    simpa using h3 (by simpa using hz)

end
end AEC
end
