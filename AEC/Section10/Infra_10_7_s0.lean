module

public import AEC.Section10.ResultsSupport
public import AEC.Section2.FiniteHull
public import AEC.Section4.StableDiagramConstruction
public import AEC.Section10.ProductAxioms
public import AEC.Section10.Infra_10_1
public import AEC.Section7.Theorem713Products
public import AEC.Section4.Results
public import AEC.Section4.BoundedDiagramLift
public import AEC.Section4.ClosedLevelTypes
public import AEC.Section7.TiedFreeLift
public import AEC.Section6.ProductTied
public import AEC.Section7.TiedListChain
public import AEC.Section7.Lemma712Products
public import AEC.Section7.TiedLocalCharacter
public import AEC.Section7.Lemma711Limit
public import AEC.Section7.MixedTiedLift

@[expose] public section
/-! ### From infra_10_7_image -/
section
/-!
A strong embedding over `M₀` carries a finite independent list to a finite independent list.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

private noncomputable def pullList {α β : Type u} (g : α → β) :
    (l : List β) → (∀ a ∈ l, ∃ c, g c = a) → List α
  | [], _ => []
  | a :: as, h =>
    Classical.choose (h a (List.mem_cons.mpr (Or.inl rfl))) ::
      pullList g as (fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem pullList_map {α β : Type u} (g : α → β) (l : List β)
    (h : ∀ a ∈ l, ∃ c, g c = a) : (pullList g l h).map g = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [pullList, ih, Classical.choose_spec (h a (List.mem_cons.mpr (Or.inl rfl)))]

theorem infra_10_7_image (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms)
    (B N : Model K.τ) (copy : Language.Embedding K.τ D.M0.carrier B.carrier)
    (g : Language.Embedding K.τ B.carrier N.carrier)
    (hB : K.Mem B) (hN : K.Mem N) (hcopy : K.Strong copy) (hg : K.Strong g)
    (hBcard : D.lam0 ≤ Model.card B) (hls0 : lsNumber K ≤ D.lam0)
    (F : List B.carrier) (hF : FiniteIndependent D B copy F) :
    FiniteIndependent D N (g.comp copy) (F.map g) := by
  classical
  have hinf : ℵ₀ ≤ D.lam0 := (hasLSTBound_lsNumber K).1.trans hls0
  refine ⟨(List.nodup_map_iff g.injective).mpr hF.nodup, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨N0, f0, g0, b0, hN0, hf0, hg0, hcard0, hcomp0, hb0, hr0⟩ := hF.inP b hb
    refine ⟨N0, f0, g.comp g0, b0, hN0, hf0, K.strong_trans g0 g hg0 hg, hcard0, ?_, ?_, hr0⟩
    · rw [show (g.comp g0).comp f0 = g.comp (g0.comp f0) from rfl, hcomp0]
    · simp [hb0]
  · intro N0 f gN ys hN0 hf hgN hcardN hcomp hmap
    let covered : Set B.carrier := Set.range (⇑copy) ∪ {z | z ∈ F}
    have hrange : #(Set.range (⇑copy)) ≤ D.lam0 := by
      calc
        #(Set.range (⇑copy)) ≤ #(D.M0.carrier) := Cardinal.mk_range_le
        _ = Model.card D.M0 := by simp [Model.card]
        _ = D.lam0 := D.card_eq
    have hFcard : #({z : B.carrier | z ∈ F} : Set _) ≤ ℵ₀ :=
      le_of_lt (Set.Finite.lt_aleph0 (List.finite_toSet F))
    have hcovle : #covered ≤ D.lam0 := by
      refine (Cardinal.mk_union_le _ _).trans ?_
      exact Cardinal.add_le_of_le hinf hrange (hFcard.trans hinf)
    obtain ⟨H, i, hH, hi, hcardH, hcover⟩ :=
      exists_strong_hull_exact_card K D.lam0 hls0 hinf B hB hBcard covered hcovle
    have himg : ∀ a, ∃ b, i b = copy a := fun a => hcover (copy a) (Or.inl ⟨a, rfl⟩)
    let fH := factorEmbedding (L := K.τ) copy i himg
    have hfHcomp : i.comp fH = copy := factorEmbedding_comp (L := K.τ) copy i himg
    have hfH : K.Strong fH := K.coherence fH copy i hcopy hi hfHcomp
    have hcovF : ∀ a ∈ F, ∃ b, i b = a := fun a ha => hcover a (Or.inr ha)
    let FH := pullList (⇑i) F hcovF
    have hFH : FH.map i = F := pullList_map (⇑i) F hcovF
    have hface : i.comp fH = copy := hfHcomp
    have hprodH : D.productCopies H fH FH :=
      hF.product H fH i FH hH hfH hi hcardH hface hFH
    have hgi : K.Strong (g.comp i) := K.strong_trans i g hi hg
    have hprodN : D.productCopies N ((g.comp i).comp fH) (FH.map (g.comp i)) :=
      (hD.map_strong H N fH (g.comp i) FH hH hN hfH hgi).mp hprodH
    have hlist : FH.map (g.comp i) = F.map g := by
      calc
        FH.map (g.comp i) = (FH.map i).map g := by simp [List.map_map, Function.comp]
        _ = F.map g := by simp [hFH]
    have hfaceN : (g.comp i).comp fH = g.comp copy := by
      rw [show (g.comp i).comp fH = g.comp (i.comp fH) from rfl, hface]
    have hprodImg : D.productCopies N (g.comp copy) (F.map g) := by
      simpa [hfaceN, hlist] using hprodN
    have hiff := hD.map_strong N0 N f gN ys hN0 hN hf hgN
    have hright : D.productCopies N (gN.comp f) (ys.map gN) := by
      simpa [hcomp, hmap] using hprodImg
    exact hiff.mpr hright

end
end AEC
end

/-! ### From infra_10_7_prime_avoid -/
section
/-!
- result: Proposition 10.7 helper (avoiding form), scheme level, for the pointed
  single-model data of Section 10
- excerpt: aec.tex 4082 (Proposition 10.7): "One may keep the chain inside N: at each step primeness embeds the required all-dominated increment into N..."
- uses: Theorem 7.13(3) primeness, aec.tex 3071 "There is an all-dominated object over X + b, and it
  embeds over these data into an actual ambient containing the given list."; Proposition 7.5(3),
  aec.tex 2888 "if a bounded tuple x has product with b over X, then tp(x/Y) is free from X";
  Lemma 10.1, nonalgebraicity of free lifts.
- step: aec.tex 4082 (Proposition 10.7): "One may keep the chain inside N: at each step
  primeness embeds the required all-dominated increment into N over its already placed base and
  the specified next list."
- note: with `y` nonalgebraic over `X` and having product with `ys` over `X`, the all-dominated
  hull of `X + ys` placed inside `H` by primeness (`infra_10_7_prime_hull`) omits `y`. The earlier
  hypothesis "`y` outside the closure of `P(A)` and `ys`" is not in the paper and was replaced by
  the product hypothesis. The chain of `infra_10_7_st_chain` is now built by Lemma 7.12(1)
  directly; this file's `lamClosed_wide_lt` supplies its level bound.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Finite lists of points of `H`, read as tuples over `X` through `incl`. -/
noncomputable def pointsOver (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) {X H : SMObject K D.lam0}
    (incl : SystemArrow K oneVertexShape
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 X)
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 H))
    (hincl : (singleModelData_of_categorical K).scheme.permitted (X := X) (Y := H) incl)
    {idx : Type u} (v : idx → H.model.carrier) :
    GaloisTypeRep K oneVertexShape (singleModelData_of_categorical K).scheme hD0.2.1 X :=
  asTuple (W := (singleModelData_of_categorical K).scheme) (idx := idx) incl hincl
    (fun i => H.occ (v i))

theorem lamClosed_wide_lt (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) :
    infra_75_wide (singleModelData_of_categorical K) ℵ₀ < D.lam0 := by
  let P := singleModelData_of_categorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have h0 : ℵ₀ < D.lam0 := hD0.1
  have hT := hD0.2.2.1 ℵ₀ le_rfl h0
  have hg : P.g ℵ₀ < D.lam0 := by
    have h1 : P.g ℵ₀ ≤ infra_73_chi P ℵ₀ :=
      (le_add_right le_rfl).trans (le_max_right _ _)
    have h2 : infra_73_chi P ℵ₀ < infra_73_h P ℵ₀ :=
      (Order.lt_succ _).trans_le' (le_max_right _ _)
    have h3 : infra_73_h P ℵ₀ < D.lam0 :=
      (Order.lt_succ _).trans_le' (le_max_right _ _) |>.trans_le hT.2
    exact h1.trans_lt (h2.trans h3)
  exact add_lt_of_lt h0.le h0 (add_lt_of_lt h0.le hg (P.ls_lt hμ))


end
end AEC
end

/-! ### From infra_10_7_st_defs -/
section
/-!
# Vocabulary for the converse of Proposition 10.7 (aec.tex 4078–4090)

- `JointAgree SD μ u v Zm Zn`: the joint diagrams `D^K(u, Z)` and `D^K(v, Z)` agree at every
  test size `ρ < μ` (aec.tex 4080: "every D^K(x_i, Z) equals D^K(x, Z)").
- `IsProductOverModel`: "successive free realizations in models containing all preceding
  entries" (aec.tex 4076) over a λ₀-model `A`, the witnessing models of size λ₀.
- `HasProductWithOverM0`: "x_j has product with Z over M₀" (aec.tex 4084), for a list whose
  entries realize copies of `p₀`: in a strong extension of the host the list is such a product
  over a λ₀-model containing `M₀` and `Z`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Joint diagrams `D^K(u, Z) = D^K(v, Z')` at every test size `ρ` with `ℵ₀ ≤ ρ < μ`. -/
def JointAgree {K : AbstractElementaryClass.{u}} (SD : StabilizedTypeDiagram K) (μ : Cardinal.{u})
    {n : ℕ} {β : Type u} {M N : Model K.τ} (u : Fin n → M.carrier) (v : Fin n → N.carrier)
    (Zm : β → M.carrier) (Zn : β → N.carrier) : Prop :=
  ∀ ρ : Cardinal.{u}, aleph0 ≤ ρ → ρ < μ →
    ∀ (hj : #(Fin n ⊕ β) ≤ ρ) (hM : K.Mem M) (hN : K.Mem N)
      (h1 : SD.t ρ ≤ Model.card M) (h2 : SD.t ρ ≤ Model.card N),
      SD.same hj hM hN h1 h2 (Sum.elim u Zm) (Sum.elim v Zn)

theorem JointAgree.symm {K : AbstractElementaryClass.{u}} {SD : StabilizedTypeDiagram K}
    {μ : Cardinal.{u}} {n : ℕ} {β : Type u} {M N : Model K.τ} {u : Fin n → M.carrier}
    {v : Fin n → N.carrier} {Zm : β → M.carrier} {Zn : β → N.carrier}
    (h : JointAgree SD μ u v Zm Zn) : JointAgree SD μ v u Zn Zm := by
  intro ρ h0 hρ hj hN hM h2 h1
  exact SD.symm hj hM hN h1 h2 _ _ (h ρ h0 hρ hj hM hN h1 h2)

theorem JointAgree.trans {K : AbstractElementaryClass.{u}} {SD : StabilizedTypeDiagram K}
    {μ : Cardinal.{u}} {n : ℕ} {β : Type u} {M N Q : Model K.τ} {u : Fin n → M.carrier}
    {v : Fin n → N.carrier} {w : Fin n → Q.carrier} {Zm : β → M.carrier} {Zn : β → N.carrier}
    {Zq : β → Q.carrier} (hNm : K.Mem N)
    (hNc : ∀ ρ, aleph0 ≤ ρ → ρ < μ → SD.t ρ ≤ Model.card N)
    (h₁ : JointAgree SD μ u v Zm Zn) (h₂ : JointAgree SD μ v w Zn Zq) :
    JointAgree SD μ u w Zm Zq := by
  intro ρ h0 hρ hj hM hQ h1 h3
  exact SD.trans hj hM hNm hQ h1 (hNc ρ h0 hρ) h3 _ _ _
    (h₁ ρ h0 hρ hj hM hNm h1 (hNc ρ h0 hρ)) (h₂ ρ h0 hρ hj hNm hQ (hNc ρ h0 hρ) h3)

/-- A list `u` in `N` is a product of copies of `p₀` over the λ₀-model `A` (strong in `N` by
`a`, with its copy `fa` of `M₀`): its entries realize `p₀`, and each entry lies outside a
λ₀-model strong in `N` containing `A` and all preceding entries (aec.tex 4076: "A product can be
witnessed by successive free realizations in models containing all preceding entries"). -/
def IsProductOverModel {K : AbstractElementaryClass.{u}} (D : MinimalTypeData K) {A N : Model K.τ}
    (fa : Language.Embedding K.τ D.M0.carrier A.carrier)
    (a : Language.Embedding K.τ A.carrier N.carrier) (u : List N.carrier) : Prop :=
  (∀ x ∈ u, D.realizes N (a.comp fa) x) ∧
  ∀ i : Fin u.length,
    ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N.carrier)
      (b : Language.Embedding K.τ A.carrier M'.carrier),
      K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ Model.card M' = D.lam0 ∧
      (∀ x, k (b x) = a x) ∧
      (∀ j : Fin u.length, j < i → ∃ y, k y = u.get j) ∧
      ∀ y, k y ≠ u.get i

/-- "`u` has product with `Z` over `M₀`" for a list of copies of `p₀` (aec.tex 4084): in a strong
extension `N'` of the host `N ⊇ B`, `u` is a product of copies of `p₀` over a λ₀-model `A`
containing the copy of `M₀` and the test `Z ⊆ B`. -/
def HasProductWithOverM0 {K : AbstractElementaryClass.{u}} (D : MinimalTypeData K)
    (B : PointedModel K D) {N : Model K.τ} (g : Language.Embedding K.τ B.M.carrier N.carrier)
    (u : List N.carrier) {β : Type u} (Z : β → B.M.carrier) : Prop :=
  ∃ (N' : Model K.τ) (h : Language.Embedding K.τ N.carrier N'.carrier) (A : Model K.τ)
    (fa : Language.Embedding K.τ D.M0.carrier A.carrier)
    (a : Language.Embedding K.τ A.carrier N'.carrier),
    K.Mem N' ∧ K.Strong h ∧ K.Mem A ∧ K.Strong fa ∧ K.Strong a ∧ Model.card A = D.lam0 ∧
    (∀ m, a (fa m) = h (g (B.copy m))) ∧ (∀ z, ∃ y, a y = h (g (Z z))) ∧
    IsProductOverModel D fa a (u.map h)

/-- A closure-tail level above `ℵ₀` of the single-model data is a closed level. -/
theorem closedLevel_of_closureTail {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K]
    {T : Set Cardinal.{u}} {μ : Cardinal.{u}}
    (hμ : μ ∈ General.closureTail (singleModelData_of_categorical K) T) (h0 : ℵ₀ < μ) :
    ClosedLevel K (singleModelData_of_categorical K).E (singleModelData_of_categorical K).D
      (singleModelData_of_categorical K).g μ := by
  have hm := ((hμ.2.1 ℵ₀ le_rfl h0).1).1
  exact ClosedLevel.of_closurePoint (singleModelData_of_categorical K).tester hm.1 hm.2

end
end AEC
end

/-! ### From infra_10_7_tied_tools -/
section
/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:355-356
- step: The base-change identity in Proposition 6.12 therefore says that x_j has product with Z over M₀.
- excerpt: Binary products are symmetric and associative.
- note: two formal consequences of Proposition 6.12 for bounded types at one level, used to move
  the test `Z` past a point of a product:
  * `infra_10_7_product_unique`: `p ⊗ q` depends only on the Galois type of `p` (independence
    of choices);
  * `infra_10_7_product_exchange`: from `a ⊗ p`, `(a ⊗ p) ⊗ z` and `a ⊗ z`, the same joint is
    `(a ⊗ z) ⊗ p` (symmetry of `p ⊗ z` and associativity twice).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

variable {K : AbstractElementaryClass.{u}}

/-- **Independence of the product from the realization of the first factor.** -/
theorem infra_10_7_product_unique
    (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hrec : μ ∈ recursionClosedLevels P σ) (hσμ : Order.succ σ ≤ μ)
    {A : P.scheme.Object μ hμ}
    (l l' q j j' : GaloisTypeRep K oneVertexShape P.scheme hμ A)
    (el : l.idx ≃ l'.idx) (e : l.idx ⊕ q.idx ≃ j.idx) (e' : l'.idx ⊕ q.idx ≃ j'.idx)
    (hl' : l'.ν = μ) (hlν : l.ν = μ) (hq : q.ν = μ) (hj : j.ν = μ) (hj' : j'.ν = μ)
    (hlσ : #l.idx ≤ σ) (hqσ : #q.idx ≤ σ)
    (hL : SameGaloisType l l' el (Equiv.refl _))
    (h : IsProductTied l q j e) (h' : IsProductTied l' q j' e') :
    SameGaloisType j j' e.symm ((Equiv.sumCongr el (Equiv.refl q.idx)).trans e').symm := by
  obtain ⟨x, ex, hS, y, ey, hT, hJ⟩ := h'
  have hS' : SameGaloisType l' x (Equiv.refl _) ex.symm := by
    have h := infra_612_sameGalois_trans_equiv hS ex.symm
    rwa [Equiv.self_trans_symm, Equiv.refl_trans] at h
  have hX := infra_612_galois_trans_cross_level_of_base_end P σ hσ hμ hrec hσμ A l l' x el
    ex.symm hlσ hl' (Or.inl hlν) hL hS'
  have h'' : IsProductTied l q j' ((Equiv.sumCongr el (Equiv.refl q.idx)).trans e') := by
    refine ⟨x, el.trans ex, by simpa using hX, y, ey, hT, ?_⟩
    have heq : ((Equiv.sumCongr el (Equiv.refl q.idx)).trans e').symm.trans
        (Equiv.sumCongr (el.trans ex) ey) = e'.symm.trans (Equiv.sumCongr ex ey) := by
      ext k
      rcases hk : e'.symm k with a | b <;> simp [hk]
    rw [heq]
    exact hJ
  exact infra_612_tied_indep_level_joints P σ hσ hμ hrec hσμ l q hq hlσ hqσ j j' e _ h h'' hj hj'

/-- **Exchange.** If `ap = a ⊗ p`, `J = ap ⊗ z` and `az = a ⊗ z` (all at the level), then
`J = az ⊗ p`, with the evident identification of coordinates. -/
theorem infra_10_7_product_exchange
    (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hrec : μ ∈ recursionClosedLevels P σ) (hσμ : Order.succ σ ≤ μ)
    (h0 : μ ∈ recursionClosedLevels P ℵ₀)
    {A : P.scheme.Object μ hμ}
    (a p z ap az J : GaloisTypeRep K oneVertexShape P.scheme hμ A)
    (e1 : a.idx ⊕ p.idx ≃ ap.idx) (e2 : ap.idx ⊕ z.idx ≃ J.idx) (e3 : a.idx ⊕ z.idx ≃ az.idx)
    (e4 : az.idx ⊕ p.idx ≃ J.idx)
    (ha : a.ν = μ) (hp : p.ν = μ) (hz : z.ν = μ) (hap : ap.ν = μ) (haz : az.ν = μ)
    (hJ : J.ν = μ) (haσ : #a.idx ≤ σ) (hpσ : #p.idx ≤ σ) (hzσ : #z.idx ≤ σ)
    (h4a : ∀ i, e4 (Sum.inl (e3 (Sum.inl i))) = e2 (Sum.inl (e1 (Sum.inl i))))
    (h4z : ∀ t, e4 (Sum.inl (e3 (Sum.inr t))) = e2 (Sum.inr t))
    (h4p : ∀ s, e4 (Sum.inr s) = e2 (Sum.inl (e1 (Sum.inr s))))
    (h1 : IsProductTied a p ap e1) (h2 : IsProductTied ap z J e2)
    (h3 : IsProductTied a z az e3) : IsProductTied az p J e4 := by
  classical
  have hσlt : σ < μ := (Order.lt_succ σ).trans_le hσμ
  have hsum2 : ∀ {U V : Type u}, #U ≤ σ → #V ≤ σ → #(U ⊕ V) ≤ σ := fun hU hV => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_le_of_le hσ hU hV
  have hapσ : #ap.idx ≤ σ := (Cardinal.mk_congr e1).symm.trans_le (hsum2 haσ hpσ)
  have hazσ : #az.idx ≤ σ := (Cardinal.mk_congr e3).symm.trans_le (hsum2 haσ hzσ)
  have hJσ : #J.idx ≤ σ := (Cardinal.mk_congr e2).symm.trans_le (hsum2 hapσ hzσ)
  -- `p ⊗ z`, also read as `z ⊗ p` by symmetry
  obtain ⟨pz, epz, hpz, hpzν⟩ := infra_713_tied_exists_level P σ hσ hμ hrec hσμ p z hp hz hzσ
  obtain ⟨zp, ezp, hzp, hzpν⟩ := infra_713_tied_exists_level P σ hσ hμ hrec hσμ z p hz hp hpσ
  have hpzσ : #pz.idx ≤ σ := (Cardinal.mk_congr epz).symm.trans_le (hsum2 hpσ hzσ)
  have hsym := infra_612_tied_symm_level_joints P σ hσ hμ hrec hσμ p z hp hz hpσ hzσ pz zp
    epz ezp hpz hzp hpzν hzpν
  let g0 : pz.idx ≃ zp.idx := epz.symm.trans ((Equiv.sumComm _ _).symm.trans ezp)
  have hg0 : SameGaloisType pz zp g0 (Equiv.refl _) := by
    have := infra_612_sameGalois_trans_equiv hsym ((Equiv.sumComm _ _).symm.trans ezp)
    refine infra_712u_sg_congr_right (infra_712_sg_congr_left this (fun t => rfl)) (fun t => ?_)
    simp
  have hzp' : IsProductTied z p pz ((Equiv.sumComm _ _).trans epz) := by
    have R := infra_713_productTied_congr_joint σ hσ hrec hσμ ezp g0 hg0 hpzν hzpν hpzσ hzp
    refine infra_713_productTied_congr_e R (fun t => ?_)
    rcases t with t | t <;> simp [g0]
  -- `a ⊗ (p ⊗ z)` and `(a ⊗ z) ⊗ p`
  obtain ⟨j2, e2', hj2, hj2ν⟩ :=
    infra_713_tied_exists_level P σ hσ hμ hrec hσμ a pz ha hpzν hpzσ
  obtain ⟨j3, e3', hj3, hj3ν⟩ :=
    infra_713_tied_exists_level P σ hσ hμ hrec hσμ az p haz hp hpσ
  have A1 := infra_612_tied_assoc_level_joints P σ hσ hμ hrec hσμ a p z ha hp hz haσ hpσ hzσ
    ap pz J j2 e1 epz e2 e2' h1 h2 hpz hj2 hap hpzν hJ hj2ν
  have A2 := infra_612_tied_assoc_level_joints P σ hσ hμ hrec hσμ a z p ha hz hp haσ hzσ hpσ
    az pz j3 j2 e3 ((Equiv.sumComm _ _).trans epz) e3' e2' h3 hj3 hzp' hj2 haz hpzν hj3ν hj2ν
  let EJ : J.idx ≃ a.idx ⊕ (p.idx ⊕ z.idx) :=
    e2.symm.trans ((Equiv.sumCongr e1.symm (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))
  let E2 : j2.idx ≃ a.idx ⊕ (p.idx ⊕ z.idx) :=
    e2'.symm.trans (Equiv.sumCongr (Equiv.refl _) epz.symm)
  let E3 : j3.idx ≃ a.idx ⊕ (p.idx ⊕ z.idx) :=
    (e3'.symm.trans ((Equiv.sumCongr e3.symm (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))
  have A2' : SameGaloisType j3 j2 E3 E2 := by
    have := infra_612_sameGalois_trans_equiv A2
      (Equiv.sumCongr (Equiv.refl a.idx) (Equiv.sumComm z.idx p.idx))
    refine infra_712u_sg_congr_right this (fun t => ?_)
    show (Equiv.sumCongr (Equiv.refl a.idx) (Equiv.sumComm z.idx p.idx))
        ((Equiv.sumCongr (Equiv.refl a.idx) ((Equiv.sumComm z.idx p.idx).trans epz).symm)
          (e2'.symm t)) =
      (Equiv.sumCongr (Equiv.refl a.idx) epz.symm) (e2'.symm t)
    rcases e2'.symm t with u | u
    · rfl
    · show Sum.inr ((Equiv.sumComm z.idx p.idx)
          (((Equiv.sumComm z.idx p.idx).trans epz).symm u)) = Sum.inr (epz.symm u)
      congr 1
      simp
  have T : SameGaloisType J j3 EJ E3 :=
    infra_712_trans_level P hμ h0 EJ E2 E3 hJ hj2ν hj3ν A1 A2'.symm
  let g : J.idx ≃ j3.idx := EJ.trans E3.symm
  have hg : SameGaloisType J j3 g (Equiv.refl _) := by
    have := infra_612_sameGalois_trans_equiv T E3.symm
    refine infra_712u_sg_congr_right this (fun t => ?_)
    simp
  have R := infra_713_productTied_congr_joint σ hσ hrec hσμ e3' g hg hJ hj3ν hJσ hj3
  refine infra_713_productTied_congr_e R (fun t => ?_)
  show g.symm (e3' t) = e4 t
  rw [Equiv.symm_apply_eq]
  rcases t with u | s
  · obtain ⟨w, rfl⟩ := e3.surjective u
    rcases w with i | t
    · rw [h4a]
      simp [g, EJ, E3]
    · rw [h4z]
      simp [g, EJ, E3]
  · rw [h4p]
    simp [g, EJ, E3]

end
end AEC
end

/-! ### From infra_10_7_st_copies_step -/
section
/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:332-336
- step: To make the successor choice, include in the bounded match the entire enumeration of M₀,
  Z, and all earlier copies. ... Saturation realizes its joint diagram inside B. Diagram equality
  is witnessed by an isomorphism ... The total parameters at every choice are bounded at the level
  of B.
- note: one successor choice. `B` sits strongly in `N` and has size `μ`, a level of the
  single-model scheme; for any parameter set `Par ⊆ B` of size `< μ`, a strong hull of size `μ`
  in `N` through `B` and the list `xs` is isomorphic to `B` over `Par` (Proposition 4.3:
  "Diagram equality is witnessed by an isomorphism"), so pulling `xs` back realizes its joint
  diagram with `Par` inside `B`. The result is stated with the map `k : B → N` (strong, equal to
  `g` on `Par`, carrying the copy `y` to `xs`), which carries every finite comparison over `Par`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

private theorem exists_list_map_eq {α β : Type u} (f : α → β) :
    ∀ xs : List β, (∀ a ∈ xs, ∃ b, f b = a) → ∃ l : List α, l.map f = xs
  | [], _ => ⟨[], rfl⟩
  | a :: as, h => by
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨l, hl⟩ := exists_list_map_eq f as (fun c hc => h c (List.mem_cons_of_mem a hc))
    exact ⟨b :: l, by simp [hb, hl]⟩

/-- One successor choice by saturation (aec.tex 4080): inside `M` (of size `μ`, a level of the
single-model scheme) a copy `y` of the list `xs` of `N` over a parameter set `Par` of size `< μ`,
witnessed by a strong `k : M → N` agreeing with `g` on `Par` and carrying `y` onto `xs`. -/
theorem infra_10_7_st_copies_step (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {μ : Cardinal.{u}} (hμ : μ ∈ (singleModelData_of_categorical K).eligible)
    (M N : Model K.τ) (hM : K.Mem M) (hN : K.Mem N) (hcM : Model.card M = μ)
    (g : Language.Embedding K.τ M.carrier N.carrier) (hg : K.Strong g)
    (xs : List N.carrier) (Par : Set M.carrier) (hPar : #Par < μ) :
    ∃ (y : List M.carrier) (k : Language.Embedding K.τ M.carrier N.carrier),
      K.Strong k ∧ (∀ p ∈ Par, k p = g p) ∧ y.map k = xs := by
  classical
  set P := singleModelData_of_categorical K
  have hinf : ℵ₀ ≤ μ := P.aleph0_le hμ
  let A : Set N.carrier := Set.range g ∪ {a | a ∈ xs}
  have hA : #A ≤ μ := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    have h1 : #(Set.range g) ≤ μ := Cardinal.mk_range_le.trans (by rw [← hcM]; rfl)
    have h2 : #({a | a ∈ xs} : Set N.carrier) ≤ μ :=
      ((Set.Finite.lt_aleph0 (xs.finite_toSet)).le).trans hinf
    exact (add_le_add h1 h2).trans (by rw [Cardinal.add_eq_self hinf])
  have hNc : μ ≤ Model.card N := by
    rw [← hcM]; exact Cardinal.mk_le_of_injective g.injective
  obtain ⟨N', f', hN', hf', hN'c, hcov⟩ :=
    exists_strong_hull_exact_card K μ (P.ls_lt hμ).le hinf N hN hNc A hA
  have himg : ∀ a, ∃ b, f' b = g a := fun a => hcov _ (Or.inl ⟨a, rfl⟩)
  let g' := factorEmbedding g f' himg
  have hg' : K.Strong g' := strongFactorEmbedding g f' hg hf' himg
  have hg'c : ∀ a, f' (g' a) = g a := fun a => congrArg (fun e => e a) (factorEmbedding_comp g f' himg)
  have hsd := P.sameD_of_strong hμ hμ hcM hN'c g' hg' (fun p : Par => p.1)
    (fun p : Par => g' p.1) (fun _ => rfl) hPar hPar
  obtain ⟨e, he⟩ := P.sameD_equiv hμ hcM hN'c hsd hPar
  obtain ⟨xs', hxs'⟩ := exists_list_map_eq f' xs (fun a ha => hcov a (Or.inr ha))
  refine ⟨xs'.map e.symm, f'.comp e.toEmbedding,
    K.strong_trans _ _ (strong_of_equiv K e hM) hf', ?_, ?_⟩
  · intro p hp
    show f' (e p) = g p
    rw [show e p = g' p from he ⟨p, hp⟩, hg'c]
  · rw [List.map_map, ← hxs']
    congr 1
    funext b
    show f' (e (e.symm b)) = f' b
    rw [FirstOrder.Language.Equiv.apply_symm_apply]

end
end AEC
end

/-! ### From infra_10_7_st_known -/
section
/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:367-373
- step: A known product of the p^B has this same joint diagram with Z: products of free lifts are free lifts of products, and one may restrict the resulting type to M₀ together with Z.
- excerpt: A known product of the $ p^{B}$ has this same joint diagram with Z: products of free lifts are free lifts of products, and one may restrict the resulting type to $ M_{0}$ together with Z.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A known product of the `p^B` (successive free realizations over models containing `B` and the
preceding entries) has product with any test `Z ⊆ B` of size at most `λ₀` over `M₀`: restrict to
a λ₀-section of `B` containing `M₀` and `Z`. -/
theorem infra_10_7_st_known (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    (B : PointedModel K D) (hB : K.Mem B.M) (N₀ : Model K.τ)
    (g₀ : Language.Embedding K.τ B.M.carrier N₀.carrier) (ys : List N₀.carrier)
    (hN₀ : K.Mem N₀) (hg₀ : K.Strong g₀)
    (hreal : ∀ y ∈ ys, D.realizes N₀ (g₀.comp B.copy) y)
    (hwit : ∀ i : Fin ys.length,
      ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N₀.carrier)
        (b : Language.Embedding K.τ B.M.carrier M'.carrier),
        K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ (∀ x, k (b x) = g₀ x) ∧
        (∀ j : Fin ys.length, j < i → ∃ y, k y = ys.get j) ∧
        ∀ y, k y ≠ ys.get i)
    (β : Type u) (Z : β → B.M.carrier) (hZ : #β ≤ D.lam0) :
    HasProductWithOverM0 D B g₀ ys Z := by
  classical
  have hinf : aleph0 ≤ D.lam0 := hD0.1.le
  have hM0c : #D.M0.carrier = D.lam0 := D.card_eq
  have hBc : D.lam0 ≤ Model.card B.M := by
    rw [← hM0c]; exact Cardinal.mk_le_of_injective B.copy.injective
  -- a λ₀-section `A` of `B` containing `M₀` and `Z`
  obtain ⟨A, sA, hA, hsA, hAc, hcov⟩ := exists_strong_hull_exact_card K D.lam0 hls0 hinf B.M hB
    hBc (Set.range B.copy ∪ Set.range Z) (by
      refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
      · exact (Cardinal.mk_range_le).trans hM0c.le
      · exact (Cardinal.mk_range_le).trans hZ)
  have hcopy : ∀ m, ∃ y, sA y = B.copy m := fun m => hcov _ (Or.inl ⟨m, rfl⟩)
  let fa := factorEmbedding B.copy sA hcopy
  have hfa : K.Strong fa := strongFactorEmbedding B.copy sA B.copy_strong hsA hcopy
  have hfac : ∀ m, sA (fa m) = B.copy m := fun m =>
    congrArg (fun e => e m) (factorEmbedding_comp B.copy sA hcopy)
  have hmap : ys.map (Language.Embedding.refl K.τ N₀.carrier) = ys := by
    exact List.ext_get (by simp) (fun n h1 h2 => by simp [Language.Embedding.refl_apply])
  refine ⟨N₀, Language.Embedding.refl K.τ N₀.carrier, A, fa, g₀.comp sA, hN₀,
    K.strong_refl _ hN₀, hA, hfa, K.strong_trans _ _ hsA hg₀, hAc, ?_, ?_, ?_⟩
  · intro m
    simp [Language.Embedding.refl_apply, hfac]
  · intro z
    obtain ⟨y, hy⟩ := hcov _ (Or.inr ⟨z, rfl⟩)
    exact ⟨y, by simp [Language.Embedding.refl_apply, hy]⟩
  · rw [hmap]
    have hcomp : (g₀.comp sA).comp fa = g₀.comp B.copy := by
      ext m; simp [hfac]
    refine ⟨fun y hy => hcomp ▸ hreal y hy, fun i => ?_⟩
    obtain ⟨M', k, b, hM', hk, hb, hkb, hprev, hout⟩ := hwit i
    have hM'c : D.lam0 ≤ Model.card M' :=
      hBc.trans (Cardinal.mk_le_of_injective b.injective)
    let pre : {j : Fin ys.length // j < i} → M'.carrier :=
      fun j => Classical.choose (hprev j.1 j.2)
    obtain ⟨M'', c, hM'', hc, hM''c, hcov'⟩ := exists_strong_hull_exact_card K D.lam0 hls0 hinf
      M' hM' hM'c (Set.range (b.comp sA) ∪ Set.range pre) (by
        refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
        · exact (Cardinal.mk_range_le).trans (by simpa [Model.card] using hAc.le)
        · exact ((Set.finite_range pre).lt_aleph0.le).trans hinf)
    have hbA : ∀ x, ∃ y, c y = (b.comp sA) x := fun x => hcov' _ (Or.inl ⟨x, rfl⟩)
    refine ⟨M'', k.comp c, factorEmbedding (b.comp sA) c hbA, hM'', K.strong_trans _ _ hc hk,
      strongFactorEmbedding (b.comp sA) c (K.strong_trans _ _ hsA hb) hc hbA, hM''c, ?_, ?_, ?_⟩
    · intro x
      have := congrArg (fun e => e x) (factorEmbedding_comp (b.comp sA) c hbA)
      simp only [Language.Embedding.comp_apply] at this ⊢
      rw [this, hkb]
    · intro j hj
      obtain ⟨y, hy⟩ := hcov' _ (Or.inr ⟨⟨j, hj⟩, rfl⟩)
      refine ⟨y, ?_⟩
      simp only [Language.Embedding.comp_apply, hy]
      exact Classical.choose_spec (hprev j hj)
    · intro y
      exact hout (c y)

end
end AEC
end

/-! ### From infra_10_7_st_testing_level -/
section
/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:369-377
- step: Bounded testing makes their full types equal.
- note: the level-µ case of `infra_10_7_st_testing`: when both hosts have the size µ of the base,
  agreement of the joint diagrams with every test of the uniform comparison size g(ℵ₀)+LS(K) (read
  below λ₀) gives an amalgam over B identifying the lists. Diagram equality is moved to every
  test size below µ by `StabilizedTypeDiagram.same_relevel` (Prop 4.2), then Theorem 4.11(2)
  (`ClosedLevel.exists_tuple_amalgam`) applies.
- excerpt: Since $ D^{K}$ (x, Z) \(= D^{K} (x_{j},\) Z), the two candidate types over B agree on every test of the uniform comparison size. Bounded testing makes their full types equal. This proves the converse.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_7_st_testing_level (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) :
    ∀ (μ : Cardinal.{u}), ClosedLevel K (singleModelData_of_categorical K).E (singleModelData_of_categorical K).D (singleModelData_of_categorical K).g μ →
    ∀ (B N N₀ : Model K.τ), Model.card B = μ → Model.card N = μ → Model.card N₀ = μ →
    K.Mem B → ∀ (g : Language.Embedding K.τ B.carrier N.carrier)
      (g₀ : Language.Embedding K.τ B.carrier N₀.carrier),
      K.Mem N → K.Mem N₀ → K.Strong g → K.Strong g₀ →
      ∀ (n : ℕ) (xs : Fin n → N.carrier) (ys : Fin n → N₀.carrier),
        (∀ (β : Type u), #β ≤ (singleModelData_of_categorical K).g aleph0 + lsNumber K → ∀ Z : β → B.carrier,
          JointAgree (singleModelData_of_categorical K).D D.lam0 xs ys (g ∘ Z) (g₀ ∘ Z)) →
        ∃ (N' : Model K.τ) (h : Language.Embedding K.τ N.carrier N'.carrier)
          (h₀ : Language.Embedding K.τ N₀.carrier N'.carrier),
          K.Mem N' ∧ K.Strong h ∧ K.Strong h₀ ∧ Model.card N' = μ ∧ (∀ x, h (g x) = h₀ (g₀ x)) ∧
          ∀ i, h (xs i) = h₀ (ys i) := by
  classical
  intro μ hμ B N N₀ hBc hNc hN₀c hB g g₀ hN hN₀ hg hg₀ n xs ys htest
  set SM := singleModelData_of_categorical K
  set σ₀ := SM.g aleph0 + lsNumber K
  have hls : aleph0 ≤ lsNumber K := (hasLSTBound_lsNumber K).1
  have hσ₀inf : aleph0 ≤ σ₀ := hls.trans le_add_self
  have hσ₀l : σ₀ < D.lam0 :=
    Cardinal.add_lt_of_lt (hD0.1.le) (hD0.closedLevel.g_lt le_rfl hD0.1) hD0.closedLevel.ls_lt
  have hσ₀μ : σ₀ < μ :=
    Cardinal.add_lt_of_lt hμ.inf (hμ.g_lt le_rfl hμ.aleph0_lt) hμ.ls_lt
  have hα : #(ULift.{u} (Fin n)) ≤ aleph0 := Cardinal.mk_le_aleph0
  obtain ⟨P, h, h₀, hP, hh, hh₀, hPc, hcomm, hd⟩ := hμ.exists_tuple_amalgam le_rfl hμ.aleph0_lt hα
    B N N₀ g g₀ (fun i => xs i.down) (fun i => ys i.down) hB hN hN₀ hg hg₀ hBc hNc hN₀c
    (by
      intro β hβ ρ hρ hρμ p hjoint h₁ h₂
      have hj0 : #(Fin n ⊕ β) ≤ σ₀ := by
        rw [Cardinal.mk_sum, Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero]
        exact Cardinal.add_le_of_le hσ₀inf (Cardinal.natCast_lt_aleph0.le.trans hσ₀inf) hβ
      have hNt : ∀ τ, aleph0 ≤ τ → τ < μ → SM.D.t τ ≤ Model.card N :=
        fun τ h0 h1 => hNc ▸ (hμ.t_lt h0 h1).le
      have hN₀t : ∀ τ, aleph0 ≤ τ → τ < μ → SM.D.t τ ≤ Model.card N₀ :=
        fun τ h0 h1 => hN₀c ▸ (hμ.t_lt h0 h1).le
      have hs := htest β hβ p σ₀ hσ₀inf hσ₀l hj0 hN hN₀ (hNt _ hσ₀inf hσ₀μ) (hN₀t _ hσ₀inf hσ₀μ)
      have hσ' : max σ₀ ρ < μ := max_lt hσ₀μ hρμ
      have hr := SM.D.same_relevel hj0 hσ₀inf hρ (le_max_left _ _) (le_max_right _ _)
        (le_add_self.trans (le_max_left _ _)) hN hN₀ (hNt _ hσ₀inf hσ₀μ)
        (hN₀t _ hσ₀inf hσ₀μ) (hNt _ (hσ₀inf.trans (le_max_left _ _)) hσ')
        (hN₀t _ (hσ₀inf.trans (le_max_left _ _)) hσ') h₁ h₂ _ _ hs hjoint
        (Sum.map ULift.down id)
      convert hr using 2 <;> (rename_i c; cases c <;> rfl))
  exact ⟨P, h, h₀, hP, hh, hh₀, hPc, hcomm, fun i => hd ⟨i⟩⟩

end
end AEC
end

/-! ### From infra_10_7_st_uniq_support -/
section
/-!
# Support for `infra_10_7_st_uniq` (aec.tex 4084)

Small facts used to compare products of copies of `p₀` through λ₀-sections:
* `MinimalTypeData.realizes_strong`: strong maps over `M₀` preserve and reflect realizing `p₀`
  (Definition 10.3: "Strong embeddings over M₀ preserve and reflect both membership in P").
* `JointAgree.of_strong_list`: a strong embedding carrying one list and test onto another
  identifies their joint diagrams (Prop 4.2, `StabilizedTypeDiagram.of_strong`).
* `IsProductOverModel.restrict`: a product over a λ₀-model is a product over any λ₀-model strong
  in it (restriction of parameters).
* `exists_section_two`: two κ-models strong in `W` lie in one κ-section of `W` (Löwenheim–Skolem
  and coherence; aec.tex 4054 "Two sections lie in a third section of size λ₀").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem MinimalTypeData.realizes_strong {K : AbstractElementaryClass.{u}} (D : MinimalTypeData K)
    (hD : D.ProductAxioms) {M N : Model K.τ} (f : Language.Embedding K.τ D.M0.carrier M.carrier)
    (g : Language.Embedding K.τ M.carrier N.carrier) (hM : K.Mem M) (hN : K.Mem N)
    (hf : K.Strong f) (hg : K.Strong g) (x : M.carrier) :
    D.realizes N (g.comp f) (g x) ↔ D.realizes M f x := by
  have h := hD.map_strong M N f g [x] hM hN hf hg
  simp only [List.map_cons, List.map_nil] at h
  rw [← D.singleton N, ← D.singleton M]
  exact h.symm

theorem JointAgree.of_strong {K : AbstractElementaryClass.{u}} {SD : StabilizedTypeDiagram K}
    (lam : Cardinal.{u}) {n : ℕ} {β : Type u} {M N : Model K.τ}
    (f : Language.Embedding K.τ M.carrier N.carrier) (hf : K.Strong f)
    (x : Fin n → M.carrier) (y : Fin n → N.carrier) (hxy : ∀ i, f (x i) = y i)
    (Zm : β → M.carrier) (Zn : β → N.carrier) (hZ : ∀ b, f (Zm b) = Zn b) :
    JointAgree SD lam x y Zm Zn := by
  intro ρ h0 hρ hj hM hN hc1 hc2
  refine SD.of_strong hj hM hN hc1 hc2 _ _ f h0 hf ?_
  intro i
  cases i with
  | inl i => simp [hxy]
  | inr b => simp [hZ]

theorem JointAgree.of_strong_list {K : AbstractElementaryClass.{u}} {SD : StabilizedTypeDiagram K}
    (lam : Cardinal.{u}) {n : ℕ} {β : Type u} {M N : Model K.τ}
    (f : Language.Embedding K.τ M.carrier N.carrier) (hf : K.Strong f)
    (l1 : List M.carrier) (l2 : List N.carrier) (h1 : l1.length = n) (h2 : l2.length = n)
    (hl : l1.map f = l2) (Zm : β → M.carrier) (Zn : β → N.carrier)
    (hZ : ∀ b, f (Zm b) = Zn b) :
    JointAgree SD lam (l1.get ∘ Fin.cast h1.symm) (l2.get ∘ Fin.cast h2.symm) Zm Zn := by
  subst hl
  intro ρ h0 hρ hj hM hN hc1 hc2
  refine SD.of_strong hj hM hN hc1 hc2 _ _ f h0 hf ?_
  intro i
  cases i with
  | inl i => simp
  | inr b => simp [hZ]

theorem IsProductOverModel.restrict {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
    {A P Q : Model K.τ} {fP : Language.Embedding K.τ D.M0.carrier P.carrier}
    {e : Language.Embedding K.τ P.carrier Q.carrier} {w : List Q.carrier}
    (hw : IsProductOverModel D fP e w) {fa : Language.Embedding K.τ D.M0.carrier A.carrier}
    (c : Language.Embedding K.τ A.carrier P.carrier) (hcs : K.Strong c)
    (hc : ∀ m, c (fa m) = fP m) : IsProductOverModel D fa (e.comp c) w := by
  have hcomp : (e.comp c).comp fa = e.comp fP := by
    ext m; simp [hc]
  refine ⟨fun x hx => hcomp ▸ hw.1 x hx, fun i => ?_⟩
  obtain ⟨M', k, b, hM', hk, hb, hM'c, hkb, hprev, hout⟩ := hw.2 i
  exact ⟨M', k, b.comp c, hM', hk, K.strong_trans _ _ hcs hb, hM'c, fun x => by simp [hkb],
    hprev, hout⟩

theorem exists_section_two (K : AbstractElementaryClass.{u}) (κ : Cardinal.{u})
    (hls : lsNumber K ≤ κ) (hinf : aleph0 ≤ κ) {W M1 M2 : Model K.τ} (hW : K.Mem W)
    (f1 : Language.Embedding K.τ M1.carrier W.carrier)
    (f2 : Language.Embedding K.τ M2.carrier W.carrier) (hf1 : K.Strong f1) (hf2 : K.Strong f2)
    (h1 : Model.card M1 = κ) (h2 : Model.card M2 = κ) :
    ∃ (S : Model K.τ) (s : Language.Embedding K.τ S.carrier W.carrier)
      (f1' : Language.Embedding K.τ M1.carrier S.carrier)
      (f2' : Language.Embedding K.τ M2.carrier S.carrier),
      K.Mem S ∧ K.Strong s ∧ K.Strong f1' ∧ K.Strong f2' ∧ Model.card S = κ ∧
      (∀ x, s (f1' x) = f1 x) ∧ ∀ x, s (f2' x) = f2 x := by
  have hWc : κ ≤ Model.card W := by
    rw [← h1]; exact Cardinal.mk_le_of_injective f1.injective
  obtain ⟨S, s, hS, hs, hSc, hcov⟩ := exists_strong_hull_exact_card K κ hls hinf W hW hWc
    (Set.range f1 ∪ Set.range f2) (by
      refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
      · exact Cardinal.mk_range_le.trans h1.le
      · exact Cardinal.mk_range_le.trans h2.le)
  have c1 : ∀ x, ∃ y, s y = f1 x := fun x => hcov _ (Or.inl ⟨x, rfl⟩)
  have c2 : ∀ x, ∃ y, s y = f2 x := fun x => hcov _ (Or.inr ⟨x, rfl⟩)
  exact ⟨S, s, factorEmbedding f1 s c1, factorEmbedding f2 s c2, hS, hs,
    strongFactorEmbedding f1 s hf1 hs c1, strongFactorEmbedding f2 s hf2 hs c2, hSc,
    fun x => congrArg (fun e => e x) (factorEmbedding_comp f1 s c1),
    fun x => congrArg (fun e => e x) (factorEmbedding_comp f2 s c2)⟩

end
end AEC
end

/-! ### From infra_10_7_free_point -/
section
/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:35-36
- step: a nonalgebraic realization of p₀ over a λ₀-model realizes the free lift of p₀.
- excerpt: over every $M_{0} \leq_{K} A \in K$ of size \(λ_{0}\), there is exactly one nonalgebraic extension of $p_{0}$
- note: the bridge from the model-level data of Definition 10.3 to the tied free lift of
  Theorem 6.10, at the level λ₀ of the single-model scheme. Let `X → Y` be λ₀-objects containing
  the copy of `M₀`, `a` a realization of `p₀` outside `X` and `b` a realization of `p₀` outside
  `Y`. The tied free lift of `tp(a/X)` to `Y` exists (Theorem 6.10); its restriction to `X` is
  `tp(a/X)`, so it realizes `p₀` (strong maps preserve and reflect realizing `p₀`), and it is
  outside `Y` (Lemma 10.1). Proposition 10.2 (`MinimalTypeData.unique_ext`) identifies it with `b`
  over `Y`. No hypothesis is added: this is the paper's identification of "the unique
  nonalgebraic extension" with the free extension.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- `λ₀` is closed for the `ℵ₀`-recursion of the single-model data. -/
theorem lamClosed_rec0 (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) :
    D.lam0 ∈ recursionClosedLevels (singleModelData_of_categorical K) ℵ₀ :=
  (hD0.2.2.1 ℵ₀ le_rfl hD0.1).1

/-- `λ₀` is closed for the recursion at every infinite size below it. -/
theorem lamClosed_rec (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) {σ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ)
    (hσl : σ < D.lam0) :
    D.lam0 ∈ recursionClosedLevels (singleModelData_of_categorical K) σ :=
  (hD0.2.2.1 σ hσ hσl).1

/-- The singleton tuple of a point of `H`, over `X` along `incl`. -/
noncomputable def pointOver (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) {X H : SMObject K D.lam0}
    (incl : SystemArrow K oneVertexShape
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 X)
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 H))
    (a : H.model.carrier) :
    GaloisTypeRep K oneVertexShape (singleModelData_of_categorical K).scheme hD0.2.1 X :=
  ⟨D.lam0, hD0.2.1, H, incl, trivial, PUnit.{u + 1}, fun _ => H.occ a⟩

/-- **A nonalgebraic realization of `p₀` is the free lift (Proposition 10.2 with Theorem 6.10
and Lemma 10.1).** -/
theorem infra_10_7_free_point (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (X Y : SMObject K D.lam0)
    (f : SystemArrow K oneVertexShape
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 X)
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 Y))
    (c0 : Language.Embedding K.τ D.M0.carrier X.model.carrier) (hc0 : K.Strong c0)
    (Hp : SMObject K D.lam0)
    (ip : SystemArrow K oneVertexShape
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 X)
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 Hp))
    (a : Hp.model.carrier)
    (ha : D.realizes Hp.model ((ip.onVertex PUnit.unit).comp c0) a)
    (hna : ∀ x, ip.onVertex PUnit.unit x ≠ a)
    (Hq : SMObject K D.lam0)
    (iq : SystemArrow K oneVertexShape
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 Y)
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 Hq))
    (b : Hq.model.carrier)
    (hb : D.realizes Hq.model
      ((iq.onVertex PUnit.unit).comp ((f.onVertex PUnit.unit).comp c0)) b)
    (hnb : ∀ y, iq.onVertex PUnit.unit y ≠ b) :
    IsTiedFree f (pointOver K D hD0 ip a) (pointOver K D hD0 iq b) (Equiv.refl _) := by
  classical
  let P := singleModelData_of_categorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have h0 : ℵ₀ < D.lam0 := hD0.1
  have hrec : D.lam0 ∈ recursionClosedLevels P ℵ₀ := lamClosed_rec0 K D hD0
  have hls : lsNumber K ≤ D.lam0 := hD0.closedLevel.ls_lt.le
  let p : GaloisTypeRep K oneVertexShape P.scheme hμ X := pointOver K D hD0 ip a
  have hpidx : #p.idx ≤ ℵ₀ := by
    show #(PUnit.{u + 1}) ≤ ℵ₀
    exact Cardinal.mk_le_aleph0
  obtain ⟨y, ey, hyν, hS, hT⟩ :=
    infra_610_tied_free_lift P ℵ₀ le_rfl hμ hrec (Order.succ_le_of_lt h0) f trivial p rfl hpidx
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
  have hfreeM : General.IsTiedFreeMixed f p y ey :=
    fun seq {ι} Z Z0 h1 h2 h3 h4 => hT seq Z Z0 h1 h2 h3 h4
  have hpn : ∀ (i : p.idx) (x : ((P.scheme.asSystem hμ X).obj (p.val i).1).carrier),
      p.incl.onVertex (p.val i).1 x ≠ (p.val i).2 := fun i x hx => hna x hx
  obtain ⟨seq, ht, -, hlong⟩ := infra_78_exists_seq_ge P ℵ₀ le_rfl hμ hrec
    (Order.succ_le_of_lt h0) p rfl hpidx (t := 1) (lt_of_lt_of_le one_lt_aleph0 h0.le)
  have hcout : ∀ w : Y.model.carrier, iy.onVertex PUnit.unit w ≠ c := by
    intro w hw
    exact infra_10_1_remaining P.scheme P.isWorkingPackage f trivial le_rfl p y ey
      ⟨Equiv.refl _⟩ hpn seq hlong ht hfreeM (ey PUnit.unit) w hw
  -- the free lift realizes `p₀`: its restriction to `X` is `tp(a/X)`
  have hcreal : D.realizes Hy.model
      ((iy.onVertex PUnit.unit).comp ((f.onVertex PUnit.unit).comp c0)) c := by
    obtain ⟨ρ, hρ, top, f1, f2, -, -, hcomm, hv⟩ := hS
    have hv1 := hv (ey PUnit.unit)
    have hac : f1.onVertex PUnit.unit a = f2.onVertex PUnit.unit c := by
      have := congrArg (fun o : Occurrence K oneVertexShape (P.scheme.asSystem hρ top) => o.2)
        (show (⟨PUnit.unit, f1.onVertex PUnit.unit a⟩ :
            Occurrence K oneVertexShape (P.scheme.asSystem hρ top)) =
          ⟨PUnit.unit, f2.onVertex PUnit.unit c⟩ from hv1)
      exact this
    have hstr1 : K.Strong (f1.onVertex PUnit.unit) := f1.onVertex_strong PUnit.unit
    have hstr2 : K.Strong (f2.onVertex PUnit.unit) := f2.onVertex_strong PUnit.unit
    have hipc : K.Strong ((ip.onVertex PUnit.unit).comp c0) :=
      K.strong_trans _ _ hc0 (ip.onVertex_strong PUnit.unit)
    have hiyc : K.Strong ((iy.onVertex PUnit.unit).comp ((f.onVertex PUnit.unit).comp c0)) :=
      K.strong_trans _ _ (K.strong_trans _ _ hc0 (f.onVertex_strong PUnit.unit))
        (iy.onVertex_strong PUnit.unit)
    have h1 : D.realizes top.model
        ((f1.onVertex PUnit.unit).comp ((ip.onVertex PUnit.unit).comp c0))
        (f1.onVertex PUnit.unit a) :=
      (D.realizes_strong hD _ (f1.onVertex PUnit.unit) Hp.mem top.mem hipc hstr1 a).mpr ha
    have hemb : (f1.onVertex PUnit.unit).comp ((ip.onVertex PUnit.unit).comp c0) =
        (f2.onVertex PUnit.unit).comp
          ((iy.onVertex PUnit.unit).comp ((f.onVertex PUnit.unit).comp c0)) := by
      ext m
      exact DFunLike.congr_fun (hcomm PUnit.unit) (c0 m)
    rw [hemb, hac] at h1
    exact (D.realizes_strong hD _ (f2.onVertex PUnit.unit) Hy.mem top.mem hiyc hstr2 c).mp h1
  -- Proposition 10.2: the two nonalgebraic realizations over `Y` are identified
  have hfc : K.Strong ((f.onVertex PUnit.unit).comp c0) :=
    K.strong_trans _ _ hc0 (f.onVertex_strong PUnit.unit)
  obtain ⟨N, h1, h2, hN, hh1, hh2, hcb, hYY⟩ :=
    D.unique_ext Y.model ((f.onVertex PUnit.unit).comp c0) Hy.model Hq.model
      (iy.onVertex PUnit.unit) (iq.onVertex PUnit.unit) c b Y.mem hfc Y.card Hy.mem Hq.mem
      Hy.card Hq.card (iy.onVertex_strong PUnit.unit) (iq.onVertex_strong PUnit.unit)
      hcreal hb hcout hnb
  obtain ⟨S, s, g1, g2, hSm, hs, hg1, hg2, hSc, hsg1, hsg2⟩ :=
    exists_section_two K D.lam0 hls h0.le hN h1 h2 hh1 hh2 Hy.card Hq.card
  let So : SMObject K D.lam0 := SMObject.ofModel S hSm hSc
  let eS := SMObject.ofModelEquiv S hSm hSc
  have heS : K.Strong eS.toEmbedding := strong_of_equiv K eS hSm
  let F1 : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Hy) (P.scheme.asSystem hμ So) :=
    oneVertexArrow (eS.toEmbedding.comp g1) (K.strong_trans _ _ hg1 heS)
  let F2 : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Hq) (P.scheme.asSystem hμ So) :=
    oneVertexArrow (eS.toEmbedding.comp g2) (K.strong_trans _ _ hg2 heS)
  have hR : SameGaloisType y (pointOver K D hD0 iq b) (Equiv.refl idx) ey := by
    refine ⟨D.lam0, hμ, So, F1, F2, trivial, trivial, ?_, ?_⟩
    · intro v
      cases v
      ext w
      show eS (g1 (iy.onVertex PUnit.unit w)) = eS (g2 (iq.onVertex PUnit.unit w))
      congr 1
      apply s.injective
      exact (hsg1 _).trans ((hYY w).trans (hsg2 _).symm)
    · intro i
      show (⟨(val i).1, F1.onVertex (val i).1 (val i).2⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem hμ So)) =
        ⟨PUnit.unit, F2.onVertex PUnit.unit b⟩
      rw [hval i]
      refine Sigma.ext rfl (heq_of_eq ?_)
      show eS (g1 c) = eS (g2 b)
      congr 1
      apply s.injective
      exact (hsg1 _).trans (hcb.trans (hsg2 _).symm)
  have hidxlt : #idx < D.lam0 := by
    rw [← Cardinal.mk_congr ey]
    exact lt_of_le_of_lt hpidx h0
  have hmix : IsTiedFreeMixed f p y ey :=
    fun seq {ι} Z Z0 h1 h2 h3 h4 => hT seq Z Z0 h1 h2 h3 h4
  have hcopy := infra_612_tiedFreeMixed_copy f p y (pointOver K D hD0 iq b) ey ey hR le_rfl
    hidxlt hmix
  have he : ey.trans ey.symm = Equiv.refl p.idx := Equiv.self_trans_symm ey
  have hcopy' : IsTiedFreeMixed f p (pointOver K D hD0 iq b) (Equiv.refl p.idx) := by
    rw [← he]
    exact hcopy
  exact fun seq {ι} Z Z0 h1 h2 h3 h4 => hcopy' seq Z Z0 h1 h2 h3 h4

end
end AEC
end

/-! ### From infra_10_7_st_uniq_amalg -/
section
/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:355-357
- step: In particular D^K(x_j, Z) is determined by p₀ and tp(Z/M₀).
- note: uniqueness of products over one λ₀-model: each entry realizes the unique nonalgebraic
  extension of p₀ over a model containing the base and the earlier entries (Proposition 10.2:
  "over every M₀ ≤_K A ∈ K of size λ₀, there is exactly one nonalgebraic extension of p₀";
  Definition 10.3: "independent if its type over M₀ ... is the product of the corresponding
  copies of p₀"). Two products of the same length over the same λ₀-model have the same type over
  it; computed in λ₀-sections, so amalgamation at the closed level λ₀ applies.
- excerpt: The base-change identity in Proposition 6.12 therefore says that $ x_{j}$ has product with Z over $ M_{0}.$ In particular $ D^{K} (x_{j},$ Z) is determined by $ p_{0}$ and $ tp(Z/M_{0}).$
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Two equally long products of copies of `p₀` over the same λ₀-model `A`, in λ₀-models `X`
and `Y`, amalgamate over `A` with one list sent to the other. -/
theorem infra_10_7_st_uniq_amalg (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    (A X Y : Model K.τ) (fa : Language.Embedding K.τ D.M0.carrier A.carrier)
    (a : Language.Embedding K.τ A.carrier X.carrier) (b : Language.Embedding K.τ A.carrier Y.carrier)
    (hA : K.Mem A) (hX : K.Mem X) (hY : K.Mem Y) (hfa : K.Strong fa) (ha : K.Strong a)
    (hb : K.Strong b) (hAc : Model.card A = D.lam0) (hXc : Model.card X = D.lam0)
    (hYc : Model.card Y = D.lam0) (u : List X.carrier) (w : List Y.carrier)
    (hlen : u.length = w.length) (hu : IsProductOverModel D fa a u)
    (hw : IsProductOverModel D fa b w) :
    ∃ (P : Model K.τ) (p : Language.Embedding K.τ X.carrier P.carrier)
      (q : Language.Embedding K.τ Y.carrier P.carrier),
      K.Mem P ∧ K.Strong p ∧ K.Strong q ∧ Model.card P = D.lam0 ∧ (∀ x, p (a x) = q (b x)) ∧
      u.map p = w.map q := by
  classical
  have hinf : aleph0 ≤ D.lam0 := hD0.1.le
  have hL := hD0.closedLevel
  have key : ∀ k, k ≤ u.length → ∃ (P : Model K.τ) (p : Language.Embedding K.τ X.carrier P.carrier)
      (q : Language.Embedding K.τ Y.carrier P.carrier),
      K.Mem P ∧ K.Strong p ∧ K.Strong q ∧ Model.card P = D.lam0 ∧ (∀ x, p (a x) = q (b x)) ∧
      ∀ (j : ℕ) (hj : j < k) (h1 : j < u.length) (h2 : j < w.length), p u[j] = q w[j] := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨P, p, q, hP, hp, hq, hPc, hpq⟩ := hL.amalgamation A X Y a b hA hX hY ha hb hAc hXc hYc
      exact ⟨P, p, q, hP, hp, hq, hPc, hpq, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      have hk1 : k < u.length := hk
      have hk2 : k < w.length := hlen ▸ hk1
      obtain ⟨P, p, q, hP, hp, hq, hPc, hpq, hpre⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨Mu, ku, bu, hMu, hku, hbu, hMuc, hkbu, hprevu, houtu⟩ := hu.2 ⟨k, hk1⟩
      obtain ⟨Mw, kw, bw, hMw, hkw, hbw, hMwc, hkbw, hprevw, houtw⟩ := hw.2 ⟨k, hk2⟩
      have hcP : K.Strong ((p.comp a).comp fa) := K.strong_trans _ _ hfa (K.strong_trans _ _ ha hp)
      obtain ⟨R, ι, z, hR, hι, hRc, hz, hzout⟩ := D.exists_ext P ((p.comp a).comp fa) hP hcP hPc
      -- the entries realize `p₀` over the copy of `M₀` in `P`
      have hxr : D.realizes P ((p.comp a).comp fa) (p u[k]) :=
        (D.realizes_strong hD (a.comp fa) p hX hP (K.strong_trans _ _ hfa ha) hp _).mpr
          (hu.1 _ (List.getElem_mem hk1))
      have hyr : D.realizes P ((p.comp a).comp fa) (q w[k]) := by
        have h0 := (D.realizes_strong hD (b.comp fa) q hY hP (K.strong_trans _ _ hfa hb) hq _).mpr
          (hw.1 _ (List.getElem_mem hk2))
        have he : q.comp (b.comp fa) = (p.comp a).comp fa := by ext m; simp [hpq]
        rw [he] at h0; exact h0
      -- first identification: `u[k]` with `z` over the witness model of `u`
      have eu1 : (p.comp ku).comp (bu.comp fa) = (p.comp a).comp fa := by ext m; simp [hkbu]
      have eu2 : ((ι.comp p).comp ku).comp (bu.comp fa) = ι.comp ((p.comp a).comp fa) := by
        ext m; simp [hkbu]
      obtain ⟨W1, g1, g2, hW1, hg1, hg2, hg12, hagr1⟩ := D.unique_ext Mu (bu.comp fa) P R
        (p.comp ku) ((ι.comp p).comp ku) (p u[k]) z hMu (K.strong_trans _ _ hfa hbu) hMuc hP hR hPc hRc
        (K.strong_trans _ _ hku hp) (K.strong_trans _ _ hku (K.strong_trans _ _ hp hι))
        (by rw [eu1]; exact hxr) (by rw [eu2]; exact hz)
        (fun y h => houtu y (p.injective (by simpa using h)))
        (fun y h => hzout _ (by simpa using h))
      -- second identification: `w[k]` with `z` over the witness model of `w`
      have ew1 : (q.comp kw).comp (bw.comp fa) = (p.comp a).comp fa := by ext m; simp [hkbw, hpq]
      have ew2 : ((ι.comp q).comp kw).comp (bw.comp fa) = ι.comp ((p.comp a).comp fa) := by
        ext m; simp [hkbw, hpq]
      obtain ⟨W2, g1', g2', hW2, hg1', hg2', hg12', hagr2⟩ := D.unique_ext Mw (bw.comp fa) P R
        (q.comp kw) ((ι.comp q).comp kw) (q w[k]) z hMw (K.strong_trans _ _ hfa hbw) hMwc hP hR hPc hRc
        (K.strong_trans _ _ hkw hq) (K.strong_trans _ _ hkw (K.strong_trans _ _ hq hι))
        (by rw [ew1]; exact hyr) (by rw [ew2]; exact hz)
        (fun y h => houtw y (q.injective (by simpa using h)))
        (fun y h => hzout _ (by simpa using h))
      -- cut both amalgams to λ₀ and amalgamate them over `R`
      obtain ⟨S1, s1, e1, f1, hS1, hs1, he1, hf1, hS1c, hse1, hsf1⟩ :=
        exists_section_two K D.lam0 hls0 hinf hW1 g1 g2 hg1 hg2 hPc hRc
      obtain ⟨S2, s2, e2, f2, hS2, hs2, he2, hf2, hS2c, hse2, hsf2⟩ :=
        exists_section_two K D.lam0 hls0 hinf hW2 g1' g2' hg1' hg2' hPc hRc
      obtain ⟨P', t1, t2, hP', ht1, ht2, hP'c, ht⟩ := hL.amalgamation R S1 S2 f1 f2 hR hS1 hS2
        hf1 hf2 hRc hS1c hS2c
      have L1 : ∀ y, t1 (e1 (p (ku y))) = t2 (f2 (ι (p (ku y)))) := by
        intro y
        have : e1 (p (ku y)) = f1 (ι (p (ku y))) := s1.injective (by
          rw [hse1, hsf1]; simpa using hagr1 y)
        rw [this, ht]
      have L2 : ∀ y, t2 (e2 (q (kw y))) = t2 (f2 (ι (q (kw y)))) := by
        intro y
        have : e2 (q (kw y)) = f2 (ι (q (kw y))) := s2.injective (by
          rw [hse2, hsf2]; simpa using hagr2 y)
        rw [this]
      refine ⟨P', (t1.comp e1).comp p, (t2.comp e2).comp q, hP',
        K.strong_trans _ _ hp (K.strong_trans _ _ he1 ht1),
        K.strong_trans _ _ hq (K.strong_trans _ _ he2 ht2), hP'c, ?_, ?_⟩
      · intro x
        have h1 := L1 (bu x)
        have h2 := L2 (bw x)
        rw [hkbu] at h1; rw [hkbw] at h2
        simp only [Language.Embedding.comp_apply]
        rw [h1, h2, hpq]
      · intro j hj h1 h2
        simp only [Language.Embedding.comp_apply]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjk
        · obtain ⟨y, hy⟩ := hprevu ⟨j, h1⟩ (Fin.lt_def.mpr hjk)
          obtain ⟨y', hy'⟩ := hprevw ⟨j, h2⟩ (Fin.lt_def.mpr hjk)
          have e1' := L1 y
          have e2' := L2 y'
          simp only [List.get_eq_getElem] at hy hy'
          rw [hy] at e1'; rw [hy'] at e2'
          rw [e1', e2', hpre j hjk h1 h2]
        · subst hjk
          have hx : e1 (p u[j]) = f1 z := s1.injective (by rw [hse1, hsf1, hg12])
          have hy : e2 (q w[j]) = f2 z := s2.injective (by rw [hse2, hsf2, hg12'])
          rw [hx, hy, ht]
  obtain ⟨P, p, q, hP, hp, hq, hPc, hpq, hall⟩ := key u.length le_rfl
  refine ⟨P, p, q, hP, hp, hq, hPc, hpq, ?_⟩
  apply List.ext_getElem (by simp [hlen])
  intro j h1 h2
  simp only [List.getElem_map]
  exact hall j (by simpa using h1) (by simpa using h1) (by simpa using h2)

end
end AEC
end

/-! ### From infra_10_7_st_uniq_fresh -/
section
/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:316-317
- step: In particular D^K(x_j, Z) is determined by p₀ and tp(Z/M₀).
- note: over any λ₀-model containing a copy of M₀ there is a product of n copies of p₀, built by
  n successive nonalgebraic extensions (Proposition 10.2 / `MinimalTypeData.exists_ext`).
- excerpt: A product can be witnessed by successive free realizations in models containing all preceding entries.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Over a λ₀-model `P` with a copy of `M₀`, a product of `n` copies of `p₀` exists in a
λ₀-extension. -/
theorem infra_10_7_st_uniq_fresh (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    (P : Model K.τ) (fP : Language.Embedding K.τ D.M0.carrier P.carrier) (hP : K.Mem P)
    (hfP : K.Strong fP) (hPc : Model.card P = D.lam0) (n : ℕ) :
    ∃ (Q : Model K.τ) (e : Language.Embedding K.τ P.carrier Q.carrier) (w : List Q.carrier),
      K.Mem Q ∧ K.Strong e ∧ Model.card Q = D.lam0 ∧ w.length = n ∧
      IsProductOverModel D fP e w := by
  classical
  induction n with
  | zero =>
    refine ⟨P, Language.Embedding.refl K.τ P.carrier, [], hP, K.strong_refl _ hP, hPc, rfl, ?_, ?_⟩
    · intro x hx; cases hx
    · intro i; exact i.elim0
  | succ n ih =>
    obtain ⟨Q, e, w, hQ, he, hQc, hwl, hw1, hw2⟩ := ih
    have hef : K.Strong (e.comp fP) := K.strong_trans _ _ hfP he
    obtain ⟨Q', g, x, hQ', hg, hQ'c, hx, hxout⟩ := D.exists_ext Q (e.comp fP) hQ hef hQc
    refine ⟨Q', g.comp e, w.map g ++ [x], hQ', K.strong_trans _ _ he hg, hQ'c, by simp [hwl],
      ?_, ?_⟩
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
        exact (D.realizes_strong hD (e.comp fP) g hQ hQ' hef hg y0).mpr (hw1 y0 hy0)
      · rw [List.mem_singleton] at hy; subst hy; exact hx
    · intro i
      by_cases hi : (i : ℕ) < w.length
      · obtain ⟨M', k, b, hM', hk, hb, hM'c, hkb, hprev, hout⟩ := hw2 ⟨i, hi⟩
        refine ⟨M', g.comp k, b, hM', K.strong_trans _ _ hk hg, hb, hM'c,
          fun z => by simp [hkb], ?_, ?_⟩
        · intro j hj
          have hjw : (j : ℕ) < w.length := lt_trans (Fin.lt_def.mp hj) hi
          obtain ⟨y, hy⟩ := hprev ⟨j, hjw⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hj))
          refine ⟨y, ?_⟩
          simp only [List.get_eq_getElem, Language.Embedding.comp_apply] at hy ⊢
          rw [List.getElem_append_left (by simpa using hjw), List.getElem_map, hy]
        · intro y hy
          apply hout y
          simp only [List.get_eq_getElem, Language.Embedding.comp_apply] at hy ⊢
          rw [List.getElem_append_left (by simpa using hi), List.getElem_map] at hy
          exact g.injective hy
      · have hi' : (i : ℕ) = w.length := by
          have := i.2; simp at this; omega
        refine ⟨Q, g, e, hQ, hg, he, hQc, fun z => rfl, ?_, ?_⟩
        · intro j hj
          have hjw : (j : ℕ) < w.length := by have := Fin.lt_def.mp hj; omega
          refine ⟨w[(j : ℕ)], ?_⟩
          simp only [List.get_eq_getElem]
          rw [List.getElem_append_left (by simpa using hjw), List.getElem_map]
        · intro y
          simp only [List.get_eq_getElem]
          rw [List.getElem_append_right (by simp [hi'])]
          simpa [hi'] using hxout y

end
end AEC
end

/-! ### From infra_10_7_st_uniq_section -/
section
/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:355-357
- step: In particular D^K(x_j, Z) is determined by p₀ and tp(Z/M₀).
- note: a product over a λ₀-model is already a product inside any λ₀-section containing the base,
  the list and the witnessing models (aec.tex 4054: "These definitions do not depend on the
  section. Two sections lie in a third section of size λ₀, by the Löwenheim--Skolem axiom and
  coherence. The embeddings into that section preserve their types over M₀").
- excerpt: The base-change identity in Proposition 6.12 therefore says that $ x_{j}$ has product with Z over $ M_{0}.$ In particular $ D^{K} (x_{j},$ Z) is determined by $ p_{0}$ and $ tp(Z/M_{0}).$
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A product `u` over the λ₀-model `A` in `X` is a product inside a λ₀-section of `X`
containing `A`, `u`, and any further set `Ext` of size at most λ₀. -/
theorem infra_10_7_st_uniq_section (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    (A X : Model K.τ) (fa : Language.Embedding K.τ D.M0.carrier A.carrier)
    (a : Language.Embedding K.τ A.carrier X.carrier) (hA : K.Mem A) (hX : K.Mem X)
    (hfa : K.Strong fa) (ha : K.Strong a) (hAc : Model.card A = D.lam0)
    (u : List X.carrier) (hu : IsProductOverModel D fa a u) (Ext : Set X.carrier)
    (hExt : #Ext ≤ D.lam0) :
    ∃ (S : Model K.τ) (s : Language.Embedding K.τ S.carrier X.carrier)
      (a' : Language.Embedding K.τ A.carrier S.carrier) (u' : List S.carrier),
      K.Mem S ∧ K.Strong s ∧ K.Strong a' ∧ Model.card S = D.lam0 ∧ (∀ x, s (a' x) = a x) ∧
      u'.map s = u ∧ IsProductOverModel D fa a' u' ∧ ∀ y ∈ Ext, ∃ x, s x = y := by
  classical
  have hinf : aleph0 ≤ D.lam0 := hD0.1.le
  obtain ⟨hreal, hwit⟩ := hu
  choose M' k b hM' hk hb hM'c hkb hprev hout using hwit
  let T : Set X.carrier := ((Set.range a ∪ ⋃ i : ULift.{u} (Fin u.length), Set.range (k i.down)) ∪ {y | y ∈ u}) ∪ Ext
  have hU : #(⋃ i : ULift.{u} (Fin u.length), Set.range (k i.down)) ≤ D.lam0 := by
    refine (Cardinal.mk_iUnion_le _).trans ?_
    refine (mul_le_mul' (b := D.lam0) (d := D.lam0) ?_ ?_).trans
      (Cardinal.mul_eq_self hinf).le
    · exact Cardinal.mk_le_aleph0.trans hinf
    · exact ciSup_le' fun i => Cardinal.mk_range_le.trans (hM'c i.down).le
  have hT : #T ≤ D.lam0 := by
    refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ hExt)
    refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
    · refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ hU)
      exact Cardinal.mk_range_le.trans hAc.le
    · exact (List.finite_toSet u).lt_aleph0.le.trans hinf
  have hXc : D.lam0 ≤ Model.card X := by
    rw [← hAc]; exact Cardinal.mk_le_of_injective a.injective
  obtain ⟨S, s, hS, hs, hSc, hcov⟩ := exists_strong_hull_exact_card K D.lam0 hls0 hinf X hX hXc
    T hT
  have ca : ∀ x, ∃ y, s y = a x := fun x => hcov _ (Or.inl (Or.inl (Or.inl ⟨x, rfl⟩)))
  have ck : ∀ i x, ∃ y, s y = k i x := fun i x =>
    hcov _ (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨i⟩, x, rfl⟩))))
  have cu : ∀ y ∈ u, ∃ x, s x = y := fun y hy => hcov _ (Or.inl (Or.inr hy))
  let a' := factorEmbedding a s ca
  have ha' : K.Strong a' := strongFactorEmbedding a s ha hs ca
  have has : ∀ x, s (a' x) = a x := fun x => congrArg (fun e => e x) (factorEmbedding_comp a s ca)
  let k' : ∀ i, Language.Embedding K.τ (M' i).carrier S.carrier := fun i =>
    factorEmbedding (k i) s (ck i)
  have hk' : ∀ i, K.Strong (k' i) := fun i => strongFactorEmbedding (k i) s (hk i) hs (ck i)
  have hks : ∀ i x, s (k' i x) = k i x := fun i x =>
    congrArg (fun e => e x) (factorEmbedding_comp (k i) s (ck i))
  let u' : List S.carrier := u.attach.map fun y => Classical.choose (cu y.1 y.2)
  have hu'm : u'.map s = u := by
    simp only [u', List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val u]
    exact List.map_congr_left fun y _ => Classical.choose_spec (cu y.1 y.2)
  have hlen : u'.length = u.length := by simp [u']
  have hget : ∀ (j : ℕ) (h1 : j < u'.length) (h2 : j < u.length), s u'[j] = u[j] := by
    intro j h1 h2
    have := List.getElem_of_eq hu'm (by simpa using h1)
    simpa using this
  refine ⟨S, s, a', u', hS, hs, ha', hSc, has, hu'm, ⟨?_, ?_⟩, fun y hy => hcov _ (Or.inr hy)⟩
  · intro x hx
    have hfa' : K.Strong (a'.comp fa) := K.strong_trans _ _ hfa ha'
    refine (D.realizes_strong hD (a'.comp fa) s hS hX hfa' hs x).mp ?_
    have h1 : s.comp (a'.comp fa) = a.comp fa := by ext m; simp [has]
    rw [h1]
    exact hreal (s x) (by rw [← hu'm]; exact List.mem_map_of_mem hx)
  · intro i
    let i' : Fin u.length := Fin.cast hlen i
    refine ⟨M' i', k' i', b i', hM' i', hk' i', hb i', hM'c i', ?_, ?_, ?_⟩
    · intro x; apply s.injective; rw [hks, has, hkb]
    · intro j hj
      obtain ⟨y, hy⟩ := hprev i' (Fin.cast hlen j) (Fin.lt_def.mpr (Fin.lt_def.mp hj))
      refine ⟨y, s.injective ?_⟩
      rw [hks, hy]
      simp only [List.get_eq_getElem, Fin.val_cast]
      exact (hget _ _ _).symm
    · intro y hy
      apply hout i' y
      have := congrArg s hy
      rw [hks] at this
      rw [this]
      simp only [List.get_eq_getElem, Fin.val_cast]
      exact hget _ _ _

end
end AEC
end

/-! ### From infra_10_7_list_indep -/
section
/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:340-342
- step: Their finite sublists have product type over M₀.
- excerpt: Take a strong section $N \leq_K B $ of size \(λ_{0}\) containing $ M_{0},$ Z, and all the copies. Their finite sublists have product type over $ M_{0}.$
- note: a family of points of a λ₀-section `Ns ⊇ M₀` whose finite duplicate-free sublists are
  products of copies of `p₀` (Definition 10.3) is a product-independent list of singletons over
  `M₀` in the sense of Definition 7.10 (`ProductIndependentTied`), in the single-model scheme at
  λ₀. The product of a prefix with the next point is witnessed by the tower clause of
  Definition 10.3 (`ProductAxioms.tower`) and `infra_10_7_free_point`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A realization of `p₀` is not a point of `M₀` (`p₀` is nonalgebraic). -/
theorem MinimalTypeData.realizes_not_base {K : AbstractElementaryClass.{u}} (D : MinimalTypeData K)
    (hD : D.ProductAxioms) {N : Model K.τ} (f : Language.Embedding K.τ D.M0.carrier N.carrier)
    (hN : K.Mem N) (hf : K.Strong f) {v : N.carrier} (hv : D.realizes N f v) :
    ∀ m, f m ≠ v := by
  intro m hm
  subst hm
  have h := (D.realizes_strong hD (Language.Embedding.refl K.τ D.M0.carrier) f D.inM0 hN
    (K.strong_refl _ D.inM0) hf m).mp (by
      have he : f.comp (Language.Embedding.refl K.τ D.M0.carrier) = f := by
        ext x; rfl
      rw [he]; exact hv)
  exact D.nonalgebraic m h

/-- `M₀` as an object of the single-model scheme at `λ₀`. -/
noncomputable def M0obj (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K) :
    SMObject K D.lam0 :=
  SMObject.ofModel D.M0 D.inM0 D.card_eq

/-- The coding isomorphism of `M₀`. -/
noncomputable def M0equiv (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K) :
    D.M0.carrier ≃[K.τ] (M0obj K D).model.carrier :=
  SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq

theorem M0equiv_strong (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K) :
    K.Strong (M0equiv K D).toEmbedding :=
  strong_of_equiv K (M0equiv K D) D.inM0


/-- A strong map between λ₀-models as an arrow between their coding objects. -/
noncomputable def codedArrow (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {lam : Cardinal.{u}} (hl : lam ∈ (singleModelData_of_categorical K).eligible)
    {M N : Model K.τ} (hM : K.Mem M) (hN : K.Mem N) (hMc : Model.card M = lam)
    (hNc : Model.card N = lam) (g : Language.Embedding K.τ M.carrier N.carrier)
    (hg : K.Strong g) :
    SystemArrow K oneVertexShape
      ((singleModelData_of_categorical K).scheme.asSystem hl (SMObject.ofModel M hM hMc))
      ((singleModelData_of_categorical K).scheme.asSystem hl (SMObject.ofModel N hN hNc)) :=
  oneVertexArrow
    (((SMObject.ofModelEquiv N hN hNc).toEmbedding.comp g).comp
      (SMObject.ofModelEquiv M hM hMc).symm.toEmbedding)
    (K.strong_trans _ _
      (strong_of_equiv K (SMObject.ofModelEquiv M hM hMc).symm (SMObject.ofModel M hM hMc).mem)
      (K.strong_trans _ _ hg (strong_of_equiv K (SMObject.ofModelEquiv N hN hNc) hN)))

theorem codedArrow_apply (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {lam : Cardinal.{u}} (hl : lam ∈ (singleModelData_of_categorical K).eligible)
    {M N : Model K.τ} (hM : K.Mem M) (hN : K.Mem N) (hMc : Model.card M = lam)
    (hNc : Model.card N = lam) (g : Language.Embedding K.τ M.carrier N.carrier)
    (hg : K.Strong g) (x : M.carrier) :
    (codedArrow K hl hM hN hMc hNc g hg).onVertex PUnit.unit
        (SMObject.ofModelEquiv M hM hMc x) = SMObject.ofModelEquiv N hN hNc (g x) := by
  show SMObject.ofModelEquiv N hN hNc
      (g ((SMObject.ofModelEquiv M hM hMc).symm (SMObject.ofModelEquiv M hM hMc x))) = _
  rw [FirstOrder.Language.Equiv.symm_apply_apply]

/-- The list of singletons `(pt i)_{i ∈ δ}` of a λ₀-section `Ns ⊇ M₀`, over `M₀`. -/
noncomputable def ptList (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) (Ns : Model K.τ) (hNs : K.Mem Ns)
    (hNsc : Model.card Ns = D.lam0) (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier)
    (hfs : K.Strong fs) (δ : Type u) (pt : δ → Ns.carrier) :
    TupleList (singleModelData_of_categorical K).scheme hD0.2.1 (M0obj K D) where
  δ := δ
  host := SMObject.ofModel Ns hNs hNsc
  incl := codedArrow K hD0.2.1 D.inM0 hNs D.card_eq hNsc fs hfs
  incl_arrow := trivial
  indexAt := fun _ => PUnit.{u + 1}
  val := fun i _ => (SMObject.ofModel Ns hNs hNsc).occ (SMObject.ofModelEquiv Ns hNs hNsc (pt i))

instance ptList_finiteEach (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) (Ns : Model K.τ) (hNs : K.Mem Ns)
    (hNsc : Model.card Ns = D.lam0) (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier)
    (hfs : K.Strong fs) (δ : Type u) (pt : δ → Ns.carrier) :
    (ptList K D hD0 Ns hNs hNsc fs hfs δ pt).FiniteEach :=
  ⟨fun _ => inferInstanceAs (Finite PUnit.{u + 1})⟩

set_option maxHeartbeats 1600000 in
/-- **Finite sublists have product type over `M₀`** (Definition 10.3 read in Definition 7.10). -/
theorem infra_10_7_list_indep (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (Ns : Model K.τ)
    (hNs : K.Mem Ns) (hNsc : Model.card Ns = D.lam0)
    (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier) (hfs : K.Strong fs) (δ : Type u)
    (pt : δ → Ns.carrier)
    (hprod : ∀ l : List δ, l.Nodup → D.productCopies Ns fs (l.map pt)) :
    ProductIndependentTied (ptList K D hD0 Ns hNs hNsc fs hfs δ pt) := by
  classical
  let P := singleModelData_of_categorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  let L := ptList K D hD0 Ns hNs hNsc fs hfs δ pt
  let No : SMObject K D.lam0 := SMObject.ofModel Ns hNs hNsc
  let eN := SMObject.ofModelEquiv Ns hNs hNsc
  have heN : K.Strong eN.toEmbedding := strong_of_equiv K eN hNs
  have hreal : ∀ i, D.realizes Ns fs (pt i) := fun i =>
    (D.singleton Ns fs (pt i)).mp (by simpa using hprod [i] (List.nodup_singleton i))
  have key : ∀ (n : ℕ) (ix : Fin n → δ), Function.Injective ix →
      IsFiniteProductTied n (fun i => L.one (ix i)) (L.subConcat n ix) (Equiv.refl _) := by
    intro n
    induction n with
    | zero =>
      intro ix _
      show IsEmpty (Σ i : Fin 0, PUnit.{u + 1})
      infer_instance
    | succ n ih =>
      intro ix hinj
      refine ⟨L.subConcat n (fun i => ix i.castSucc), Equiv.refl _,
        ih _ (hinj.comp (Fin.castSucc_injective n)),
        (infra_612_sigmaLast (fun i : Fin (n + 1) => L.indexAt (ix i))).symm, ?_,
        fun i k => rfl, fun k => rfl⟩
      -- the model-level product and its tower
      let v : Ns.carrier := pt (ix (Fin.last n))
      let xs : List Ns.carrier := (List.ofFn fun i : Fin n => ix i.castSucc).map pt
      have hpc : D.productCopies Ns fs (xs ++ [v]) := by
        have h := hprod (List.ofFn ix) (List.nodup_ofFn.mpr hinj)
        rw [List.ofFn_succ', List.concat_eq_append, List.map_append] at h
        exact h
      obtain ⟨W, h, B', d0, dW, hW, hB', hh, hd0, hdW, hWc, hB'c, hcomp, hin, hout⟩ :=
        hD.tower Ns fs xs v hNs hfs hNsc hpc
      have hsel : ∀ s : Fin n, ∃ d, dW d = h (pt (ix s.castSucc)) := by
        intro s
        apply hin
        exact List.mem_map.mpr ⟨ix s.castSucc, (List.mem_ofFn' _ _).mpr ⟨s, rfl⟩, rfl⟩
      choose dsel hdsel using hsel
      let Wo : SMObject K D.lam0 := SMObject.ofModel W hW hWc
      let eW := SMObject.ofModelEquiv W hW hWc
      let Bo : SMObject K D.lam0 := SMObject.ofModel B' hB' hB'c
      let eB := SMObject.ofModelEquiv B' hB' hB'c
      have heW : K.Strong eW.toEmbedding := strong_of_equiv K eW hW
      let aXB := codedArrow K hμ D.inM0 hB' D.card_eq hB'c d0 hd0
      let aBW := codedArrow K hμ hB' hW hB'c hWc dW hdW
      let aNW := codedArrow K hμ hNs hW hNsc hWc h hh
      have hcompx : ∀ m, h (fs m) = dW (d0 m) := fun m => DFunLike.congr_fun hcomp m
      have hcomm : ∀ w : (M0obj K D).model.carrier,
          aNW.onVertex PUnit.unit (L.incl.onVertex PUnit.unit w) =
            aBW.onVertex PUnit.unit (aXB.onVertex PUnit.unit w) := by
        intro w
        obtain ⟨m, rfl⟩ := (M0equiv K D).surjective w
        have e1 : L.incl.onVertex PUnit.unit (M0equiv K D m) = eN (fs m) :=
          codedArrow_apply K hμ D.inM0 hNs D.card_eq hNsc fs hfs m
        have e2 : aXB.onVertex PUnit.unit (M0equiv K D m) = eB (d0 m) :=
          codedArrow_apply K hμ D.inM0 hB' D.card_eq hB'c d0 hd0 m
        rw [e1, e2]
        have e3 : aNW.onVertex PUnit.unit (eN (fs m)) = eW (h (fs m)) :=
          codedArrow_apply K hμ hNs hW hNsc hWc h hh (fs m)
        have e4 : aBW.onVertex PUnit.unit (eB (d0 m)) = eW (dW (d0 m)) :=
          codedArrow_apply K hμ hB' hW hB'c hWc dW hdW (d0 m)
        rw [e3, e4, hcompx]
      let x : GaloisTypeRep K oneVertexShape P.scheme hμ (M0obj K D) :=
        ⟨D.lam0, hμ, Bo, aXB, trivial, Σ _s : Fin n, PUnit.{u + 1},
          fun t => Bo.occ (eB (dsel t.1))⟩
      let y : GaloisTypeRep K oneVertexShape P.scheme hμ Bo := pointOver K D hD0 aBW (eW (h v))
      have hSx : SameGaloisType (L.subConcat n (fun i => ix i.castSucc)) x (Equiv.refl _)
          (Equiv.refl _) := by
        refine ⟨D.lam0, hμ, Wo, aNW, aBW, trivial, trivial, ?_, ?_⟩
        · intro u
          cases u
          ext w
          exact hcomm w
        · intro i
          refine Sigma.ext rfl (heq_of_eq ?_)
          show aNW.onVertex PUnit.unit (eN (pt (ix i.1.castSucc))) =
            aBW.onVertex PUnit.unit (eB (dsel i.1))
          rw [codedArrow_apply K hμ hNs hW hNsc hWc h hh,
            codedArrow_apply K hμ hB' hW hB'c hWc dW hdW, hdsel]
      have hvreal : D.realizes Ns fs v := hreal _
      have hfree : IsTiedFree aXB (L.one (ix (Fin.last n))) y (Equiv.refl _) := by
        refine infra_10_7_free_point K D hD hD0 (M0obj K D) Bo aXB (M0equiv K D).toEmbedding
          (M0equiv_strong K D) No L.incl (eN v) ?_ ?_ Wo aBW (eW (h v)) ?_ ?_
        · have he : (L.incl.onVertex PUnit.unit).comp (M0equiv K D).toEmbedding =
              eN.toEmbedding.comp fs := by
            ext m
            exact codedArrow_apply K hμ D.inM0 hNs D.card_eq hNsc fs hfs m
          exact (congrArg (fun e => D.realizes No.model e (eN v)) he).mpr
            ((D.realizes_strong hD fs eN.toEmbedding hNs No.mem hfs heN v).mpr hvreal)
        · intro w hw
          obtain ⟨m, rfl⟩ := (M0equiv K D).surjective w
          have e1 : L.incl.onVertex PUnit.unit (M0equiv K D m) = eN (fs m) :=
            codedArrow_apply K hμ D.inM0 hNs D.card_eq hNsc fs hfs m
          exact D.realizes_not_base hD fs hNs hfs hvreal m (eN.injective (e1.symm.trans hw))
        · have he : (aBW.onVertex PUnit.unit).comp
              ((aXB.onVertex PUnit.unit).comp (M0equiv K D).toEmbedding) =
              eW.toEmbedding.comp (h.comp fs) := by
            ext m
            show aBW.onVertex PUnit.unit (aXB.onVertex PUnit.unit (M0equiv K D m)) =
              eW (h (fs m))
            exact ((congrArg (aBW.onVertex PUnit.unit)
              (codedArrow_apply K hμ D.inM0 hB' D.card_eq hB'c d0 hd0 m)).trans
              (codedArrow_apply K hμ hB' hW hB'c hWc dW hdW (d0 m))).trans
              (congrArg eW (hcompx m).symm)
          have h1 : D.realizes W (h.comp fs) (h v) :=
            (D.realizes_strong hD fs h hNs hW hfs hh v).mpr hvreal
          exact (congrArg (fun e => D.realizes Wo.model e (eW (h v))) he).mpr
            ((D.realizes_strong hD (h.comp fs) eW.toEmbedding hW Wo.mem
              (K.strong_trans _ _ hfs hh) heW (h v)).mpr h1)
        · intro w hw
          obtain ⟨d, rfl⟩ := eB.surjective w
          have e1 : aBW.onVertex PUnit.unit (eB d) = eW (dW d) :=
            codedArrow_apply K hμ hB' hW hB'c hWc dW hdW d
          exact hout d (eW.injective (e1.symm.trans hw))
      refine ⟨x, Equiv.refl _, hSx, y, Equiv.refl _,
        fun seq {ι} Z Z0 h1 h2 h3 h4 => hfree seq Z Z0 h1 h2 h3 h4, ?_⟩
      refine ⟨D.lam0, hμ, Wo, aNW, SystemArrow.refl _, trivial, trivial, ?_, ?_⟩
      · intro u
        cases u
        ext w
        exact hcomm w
      · intro i
        rcases i with t | t
        · refine Sigma.ext rfl (heq_of_eq ?_)
          show aNW.onVertex PUnit.unit (eN (pt (ix t.1.castSucc))) =
            aBW.onVertex PUnit.unit (eB (dsel t.1))
          rw [codedArrow_apply K hμ hNs hW hNsc hWc h hh,
            codedArrow_apply K hμ hB' hW hB'c hWc dW hdW, hdsel]
        · refine Sigma.ext rfl (heq_of_eq ?_)
          show aNW.onVertex PUnit.unit (eN (pt (ix (Fin.last n)))) = eW (h v)
          rw [codedArrow_apply K hμ hNs hW hNsc hWc h hh]
  intro n ix hinj
  exact ⟨L.subConcat n ix, Equiv.refl _, key n ix hinj, SameGaloisType.refl _⟩

end
end AEC
end

/-! ### From infra_10_7_local_product -/
section
/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:352-356
- step: Z and x_j have product over A_j; by the identities of Proposition 6.12, x_j has product with Z.
- excerpt: For a later j \textless{} θ, its restriction to $ A_{j+1}$ is free over $ A_{j},$ so Z and $ x_{j}$ have product over $ A_{j}.$ The type of $ x_{j}$ over $ A_{j}$ is free from $ M_{0}.$ The base-change identity in Proposition 6.12 therefore says that $ x_{j}$ has product with Z over $ M_{0}.$
- note: the scheme-level core of the step, at the level λ₀. Over a λ₀-object `S0 ⊇ M₀` inside
  `T`: points `pt 0, …, pt (n-1)` of `T` realizing `p₀`, each outside a λ₀-object containing
  `S0` and the earlier points (so each is free over it, `infra_10_7_free_point`), and a bounded
  test `Z ⊆ T` whose type over an object `U ⊇ S0` containing all the points is tied free from
  `S0`. Then `tp(pt, Z / S0)` is the left-bracketed product `pt 0 ⊗ ⋯ ⊗ pt (n-1) ⊗ Z`; by
  symmetry and associativity of the binary product (`infra_10_7_product_exchange`) it is also
  `Z ⊗ pt 0 ⊗ ⋯ ⊗ pt (n-1)`, which is realized by `Z` followed by a fresh product `w` of copies
  of `p₀` over `T` (`infra_10_7_st_uniq_fresh`). Independence of the product from the choices
  (`infra_10_7_product_unique`) identifies the two realizations in one amalgam `W` over `S0`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Appending one coordinate to `k` coordinates. -/
def stE1 (k : ℕ) : ULift.{u} (Fin k) ⊕ PUnit.{u + 1} ≃ ULift.{u} (Fin (k + 1)) where
  toFun := Sum.elim (fun i => ⟨i.down.castSucc⟩) (fun _ => ⟨Fin.last k⟩)
  invFun := fun i => if h : i.down.val < k then Sum.inl ⟨⟨i.down.val, h⟩⟩ else Sum.inr PUnit.unit
  left_inv := by
    rintro (i | i)
    · simp
    · simp
  right_inv := by
    intro i
    by_cases h : i.down.val < k
    · simp [h]
    · simp only [h, dite_false, Sum.elim_inr]
      apply ULift.ext
      apply Fin.ext
      show k = i.down.val
      have := i.down.2
      omega

/-- Appending one coordinate to `k` coordinates followed by a test. -/
def stE4 (k : ℕ) (β : Type u) :
    (ULift.{u} (Fin k) ⊕ β) ⊕ PUnit.{u + 1} ≃ ULift.{u} (Fin (k + 1)) ⊕ β :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm β PUnit)).trans
    ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr (stE1 k) (Equiv.refl β))))

set_option maxHeartbeats 3200000 in
/-- **The test passes a product of free points (Proposition 6.12).** -/
theorem infra_10_7_local_product (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    (S0 T : SMObject K D.lam0)
    (inclT : SystemArrow K oneVertexShape
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 S0)
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 T))
    (c0 : Language.Embedding K.τ D.M0.carrier S0.model.carrier) (hc0 : K.Strong c0)
    (n : ℕ) (pt : ℕ → T.model.carrier)
    (hreal : ∀ k, k < n → D.realizes T.model ((inclT.onVertex PUnit.unit).comp c0) (pt k))
    (hstage : ∀ k, k < n → ∃ (Sk : SMObject K D.lam0)
      (f : SystemArrow K oneVertexShape
        ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 S0)
        ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 Sk))
      (g : SystemArrow K oneVertexShape
        ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 Sk)
        ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 T)),
      (∀ x, g.onVertex PUnit.unit (f.onVertex PUnit.unit x) = inclT.onVertex PUnit.unit x) ∧
      (∀ i, i < k → ∃ w, g.onVertex PUnit.unit w = pt i) ∧
      ∀ w, g.onVertex PUnit.unit w ≠ pt k)
    (β : Type u) (hβ : #β < D.lam0) (zt : β → T.model.carrier)
    (U : SMObject K D.lam0)
    (fU : SystemArrow K oneVertexShape
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 S0)
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 U))
    (gU : SystemArrow K oneVertexShape
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 U)
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 T))
    (hU : ∀ x, gU.onVertex PUnit.unit (fU.onVertex PUnit.unit x) = inclT.onVertex PUnit.unit x)
    (hUpt : ∀ k, k < n → ∃ w, gU.onVertex PUnit.unit w = pt k)
    (hZfree : IsTiedFree fU
      (⟨D.lam0, hD0.2.1, T, inclT, trivial, β, fun t => T.occ (zt t)⟩ :
        GaloisTypeRep K oneVertexShape (singleModelData_of_categorical K).scheme hD0.2.1 S0)
      (⟨D.lam0, hD0.2.1, T, gU, trivial, β, fun t => T.occ (zt t)⟩ :
        GaloisTypeRep K oneVertexShape (singleModelData_of_categorical K).scheme hD0.2.1 U)
      (Equiv.refl _)) :
    ∃ (Q : Model K.τ) (e : Language.Embedding K.τ T.model.carrier Q.carrier)
      (w : List Q.carrier) (W : Model K.τ)
      (φ1 : Language.Embedding K.τ T.model.carrier W.carrier)
      (φ2 : Language.Embedding K.τ Q.carrier W.carrier),
      K.Mem Q ∧ K.Mem W ∧ K.Strong e ∧ K.Strong φ1 ∧ K.Strong φ2 ∧ Model.card Q = D.lam0 ∧
      w.length = n ∧ IsProductOverModel D ((inclT.onVertex PUnit.unit).comp c0) e w ∧
      (∀ x, φ1 (inclT.onVertex PUnit.unit x) = φ2 (e (inclT.onVertex PUnit.unit x))) ∧
      (∀ t, φ1 (zt t) = φ2 (e (zt t))) ∧
      ∀ (k : ℕ) (hk : k < w.length), φ1 (pt k) = φ2 (w[k]) := by
  classical
  let P := singleModelData_of_categorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have h0 : ℵ₀ < D.lam0 := hD0.1
  let σ : Cardinal.{u} := max ℵ₀ #β
  have hσ : ℵ₀ ≤ σ := le_max_left _ _
  have hσl : σ < D.lam0 := max_lt h0 hβ
  have hrec : D.lam0 ∈ recursionClosedLevels P σ := lamClosed_rec K D hD0 hσ hσl
  have hσμ : Order.succ σ ≤ D.lam0 := Order.succ_le_of_lt hσl
  have h0rec : D.lam0 ∈ recursionClosedLevels P ℵ₀ := lamClosed_rec0 K D hD0
  have hfinσ : ∀ k : ℕ, #(ULift.{u} (Fin k)) ≤ σ := fun k =>
    (Cardinal.lt_aleph0_of_finite _).le.trans hσ
  have hunitσ : #(PUnit.{u + 1}) ≤ σ := (Cardinal.lt_aleph0_of_finite _).le.trans hσ
  have hβσ : #β ≤ σ := le_max_right _ _
  have hsumσ : ∀ k : ℕ, #(ULift.{u} (Fin k) ⊕ β) ≤ σ := fun k => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_le_of_le hσ (hfinσ k) hβσ
  let cT : Language.Embedding K.τ D.M0.carrier T.model.carrier :=
    (inclT.onVertex PUnit.unit).comp c0
  have hcT : K.Strong cT := K.strong_trans _ _ hc0 (inclT.onVertex_strong PUnit.unit)
  have hptout : ∀ k, k < n → ∀ w, inclT.onVertex PUnit.unit w ≠ pt k := by
    intro k hk w hw
    obtain ⟨Sk, f, g, hgf, -, hout⟩ := hstage k hk
    exact hout (f.onVertex PUnit.unit w) ((hgf w).trans hw)
  -- the tuples over `S0`
  let aK : ℕ → GaloisTypeRep K oneVertexShape P.scheme hμ S0 := fun k =>
    ⟨D.lam0, hμ, T, inclT, trivial, ULift.{u} (Fin k), fun i => T.occ (pt i.down.val)⟩
  let pK : ℕ → GaloisTypeRep K oneVertexShape P.scheme hμ S0 := fun k =>
    pointOver K D hD0 inclT (pt k)
  let zS : GaloisTypeRep K oneVertexShape P.scheme hμ S0 :=
    ⟨D.lam0, hμ, T, inclT, trivial, β, fun t => T.occ (zt t)⟩
  let zU : GaloisTypeRep K oneVertexShape P.scheme hμ U :=
    ⟨D.lam0, hμ, T, gU, trivial, β, fun t => T.occ (zt t)⟩
  let azK : ℕ → GaloisTypeRep K oneVertexShape P.scheme hμ S0 := fun k =>
    ⟨D.lam0, hμ, T, inclT, trivial, ULift.{u} (Fin k) ⊕ β,
      Sum.elim (fun i => T.occ (pt i.down.val)) (fun t => T.occ (zt t))⟩
  -- the chain-side products
  have P1 : ∀ k, k < n → IsProductTied (aK k) (pK k) (aK (k + 1)) (stE1 k) := by
    intro k hk
    obtain ⟨Sk, f, g, hgf, hin, hout⟩ := hstage k hk
    choose sel hsel using hin
    let x : GaloisTypeRep K oneVertexShape P.scheme hμ S0 :=
      ⟨D.lam0, hμ, Sk, f, trivial, ULift.{u} (Fin k),
        fun i => Sk.occ (sel i.down.val i.down.2)⟩
    let y : GaloisTypeRep K oneVertexShape P.scheme hμ Sk := pointOver K D hD0 g (pt k)
    have hSx : SameGaloisType (aK k) x (Equiv.refl _) (Equiv.refl _) := by
      refine ⟨D.lam0, hμ, T, SystemArrow.refl _, g, trivial, trivial, ?_, ?_⟩
      · intro v
        cases v
        ext w
        exact (hgf w).symm
      · intro i
        refine Sigma.ext rfl (heq_of_eq ?_)
        exact (hsel i.down.val i.down.2).symm
    have hfree : IsTiedFree f (pK k) y (Equiv.refl _) := by
      refine infra_10_7_free_point K D hD hD0 S0 Sk f c0 hc0 T inclT (pt k) (hreal k hk)
        (hptout k hk) T g (pt k) ?_ hout
      have he : (g.onVertex PUnit.unit).comp ((f.onVertex PUnit.unit).comp c0) = cT := by
        ext m
        exact hgf (c0 m)
      exact (congrArg (fun e => D.realizes T.model e (pt k)) he).mpr (hreal k hk)
    refine ⟨x, Equiv.refl _, hSx, y, Equiv.refl _,
      fun seq {ι} Z Z0 h1 h2 h3 h4 => hfree seq Z Z0 h1 h2 h3 h4, ?_⟩
    refine ⟨D.lam0, hμ, T, SystemArrow.refl _, SystemArrow.refl _, trivial, trivial, ?_, ?_⟩
    · intro v
      cases v
      ext w
      exact (hgf w).symm
    · intro i
      rcases i with i | i
      · refine Sigma.ext rfl (heq_of_eq ?_)
        exact (hsel i.down.val i.down.2).symm
      · rfl
  have P2 : ∀ k, k ≤ n → IsProductTied (aK k) zS (azK k) (Equiv.refl _) := by
    intro k hk
    choose selU hselU using hUpt
    let x : GaloisTypeRep K oneVertexShape P.scheme hμ S0 :=
      ⟨D.lam0, hμ, U, fU, trivial, ULift.{u} (Fin k),
        fun i => U.occ (selU i.down.val (lt_of_lt_of_le i.down.2 hk))⟩
    have hSx : SameGaloisType (aK k) x (Equiv.refl _) (Equiv.refl _) := by
      refine ⟨D.lam0, hμ, T, SystemArrow.refl _, gU, trivial, trivial, ?_, ?_⟩
      · intro v
        cases v
        ext w
        exact (hU w).symm
      · intro i
        refine Sigma.ext rfl (heq_of_eq ?_)
        exact (hselU i.down.val _).symm
    refine ⟨x, Equiv.refl _, hSx, zU, Equiv.refl _,
      fun seq {ι} Z Z0 h1 h2 h3 h4 => hZfree seq Z Z0 h1 h2 h3 h4, ?_⟩
    refine ⟨D.lam0, hμ, T, SystemArrow.refl _, SystemArrow.refl _, trivial, trivial, ?_, ?_⟩
    · intro v
      cases v
      ext w
      exact (hU w).symm
    · intro i
      rcases i with i | i
      · refine Sigma.ext rfl (heq_of_eq ?_)
        exact (hselU i.down.val _).symm
      · rfl
  have Qk : ∀ k, k < n → IsProductTied (azK k) (pK k) (azK (k + 1)) (stE4 k β) := fun k hk =>
    infra_10_7_product_exchange P σ hσ hμ hrec hσμ h0rec (aK k) (pK k) zS (aK (k + 1)) (azK k)
      (azK (k + 1)) (stE1 k) (Equiv.refl _) (Equiv.refl _) (stE4 k β) rfl rfl rfl rfl rfl rfl
      (hfinσ k) hunitσ hβσ (fun i => rfl) (fun t => rfl) (fun s => rfl) (P1 k hk)
      (P2 (k + 1) hk) (P2 k hk.le)
  -- the fresh product over `T`
  obtain ⟨Q, e, w, hQ, he, hQc, hwlen, hw⟩ :=
    infra_10_7_st_uniq_fresh K D hD hD0 hls0 T.model cT T.mem hcT T.card n
  let Qo : SMObject K D.lam0 := SMObject.ofModel Q hQ hQc
  let eQ := SMObject.ofModelEquiv Q hQ hQc
  have heQ : K.Strong eQ.toEmbedding := strong_of_equiv K eQ hQ
  let aTQ : SystemArrow K oneVertexShape (P.scheme.asSystem hμ T) (P.scheme.asSystem hμ Qo) :=
    oneVertexArrow (eQ.toEmbedding.comp e) (K.strong_trans _ _ he heQ)
  let inclQ : SystemArrow K oneVertexShape (P.scheme.asSystem hμ S0) (P.scheme.asSystem hμ Qo) :=
    SystemArrow.comp inclT aTQ
  let wk : ℕ → Q.carrier := fun k => w.getD k (e (pt 0))
  have hwk : ∀ k (hk : k < w.length), wk k = w[k] := fun k hk => List.getD_eq_getElem _ _ hk
  let zwK : ℕ → GaloisTypeRep K oneVertexShape P.scheme hμ S0 := fun k =>
    ⟨D.lam0, hμ, Qo, inclQ, trivial, ULift.{u} (Fin k) ⊕ β,
      Sum.elim (fun i => Qo.occ (eQ (wk i.down.val))) (fun t => Qo.occ (eQ (e (zt t))))⟩
  have Tk : ∀ k, k < n → IsProductTied (zwK k) (pK k) (zwK (k + 1)) (stE4 k β) := by
    intro k hk
    have hkw : k < w.length := hwlen ▸ hk
    obtain ⟨M', kk, b, hM', hkk, hb, hM'c, hkb, hprev, hout⟩ := hw.2 ⟨k, hkw⟩
    let Mo : SMObject K D.lam0 := SMObject.ofModel M' hM' hM'c
    let eM := SMObject.ofModelEquiv M' hM' hM'c
    have heM : K.Strong eM.toEmbedding := strong_of_equiv K eM hM'
    have heM' : K.Strong eM.symm.toEmbedding := strong_of_equiv K eM.symm Mo.mem
    let aSM : SystemArrow K oneVertexShape (P.scheme.asSystem hμ S0) (P.scheme.asSystem hμ Mo) :=
      oneVertexArrow ((eM.toEmbedding.comp b).comp (inclT.onVertex PUnit.unit))
        (K.strong_trans _ _ (inclT.onVertex_strong PUnit.unit) (K.strong_trans _ _ hb heM))
    let aMQ : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Mo) (P.scheme.asSystem hμ Qo) :=
      oneVertexArrow ((eQ.toEmbedding.comp kk).comp eM.symm.toEmbedding)
        (K.strong_trans _ _ heM' (K.strong_trans _ _ hkk heQ))
    have haMQ : ∀ y : M'.carrier, aMQ.onVertex PUnit.unit (eM y) = eQ (kk y) := by
      intro y
      show eQ (kk (eM.symm (eM y))) = eQ (kk y)
      rw [FirstOrder.Language.Equiv.symm_apply_apply]
    have hsel : ∀ i : ℕ, i < k → ∃ y, kk y = wk i := by
      intro i hi
      obtain ⟨y, hy⟩ := hprev ⟨i, hi.trans hkw⟩ (Fin.mk_lt_mk.mpr hi)
      exact ⟨y, hy.trans (hwk i (hi.trans hkw)).symm⟩
    choose ysel hysel using hsel
    let x : GaloisTypeRep K oneVertexShape P.scheme hμ S0 :=
      ⟨D.lam0, hμ, Mo, aSM, trivial, ULift.{u} (Fin k) ⊕ β,
        Sum.elim (fun i => Mo.occ (eM (ysel i.down.val i.down.2)))
          (fun t => Mo.occ (eM (b (zt t))))⟩
    let y : GaloisTypeRep K oneVertexShape P.scheme hμ Mo := pointOver K D hD0 aMQ (eQ (wk k))
    have hcomm : ∀ u : S0.model.carrier, inclQ.onVertex PUnit.unit u =
        aMQ.onVertex PUnit.unit (aSM.onVertex PUnit.unit u) := by
      intro u
      show eQ (e (inclT.onVertex PUnit.unit u)) =
        aMQ.onVertex PUnit.unit (eM (b (inclT.onVertex PUnit.unit u)))
      exact ((haMQ _).trans (congrArg eQ (hkb _))).symm
    have hSx : SameGaloisType (zwK k) x (Equiv.refl _) (Equiv.refl _) := by
      refine ⟨D.lam0, hμ, Qo, SystemArrow.refl _, aMQ, trivial, trivial, ?_, ?_⟩
      · intro v
        cases v
        ext u
        exact hcomm u
      · intro i
        rcases i with i | t
        · refine Sigma.ext rfl (heq_of_eq ?_)
          show eQ (wk i.down.val) = aMQ.onVertex PUnit.unit (eM (ysel i.down.val i.down.2))
          rw [haMQ, hysel]
        · refine Sigma.ext rfl (heq_of_eq ?_)
          show eQ (e (zt t)) = aMQ.onVertex PUnit.unit (eM (b (zt t)))
          rw [haMQ, hkb]
    have hfree : IsTiedFree aSM (pK k) y (Equiv.refl _) := by
      refine infra_10_7_free_point K D hD hD0 S0 Mo aSM c0 hc0 T inclT (pt k) (hreal k hk)
        (hptout k hk) Qo aMQ (eQ (wk k)) ?_ ?_
      · have hemb : (aMQ.onVertex PUnit.unit).comp ((aSM.onVertex PUnit.unit).comp c0) =
            eQ.toEmbedding.comp (e.comp cT) := by
          ext m
          exact (hcomm (c0 m)).symm
        have h1 : D.realizes Q (e.comp cT) (wk k) := by
          rw [hwk k hkw]
          exact hw.1 _ (List.getElem_mem hkw)
        exact (congrArg (fun em => D.realizes Qo.model em (eQ (wk k))) hemb).mpr
          ((D.realizes_strong hD (e.comp cT) eQ.toEmbedding hQ Qo.mem
            (K.strong_trans _ _ hcT he) heQ (wk k)).mpr h1)
      · intro u hu
        obtain ⟨u', rfl⟩ := eM.surjective u
        have h1 : eQ (kk u') = eQ (wk k) := (haMQ u').symm.trans hu
        exact hout u' ((eQ.injective h1).trans (hwk k hkw))
    refine ⟨x, Equiv.refl _, hSx, y, Equiv.refl _,
      fun seq {ι} Z Z0 h1 h2 h3 h4 => hfree seq Z Z0 h1 h2 h3 h4, ?_⟩
    refine ⟨D.lam0, hμ, Qo, SystemArrow.refl _, SystemArrow.refl _, trivial, trivial, ?_, ?_⟩
    · intro v
      cases v
      ext u
      exact hcomm u
    · intro i
      rcases i with (i | t) | i
      · refine Sigma.ext rfl (heq_of_eq ?_)
        show eQ (wk i.down.val) = aMQ.onVertex PUnit.unit (eM (ysel i.down.val i.down.2))
        rw [haMQ, hysel]
      · refine Sigma.ext rfl (heq_of_eq ?_)
        show eQ (e (zt t)) = aMQ.onVertex PUnit.unit (eM (b (zt t)))
        rw [haMQ, hkb]
      · rfl
  -- the two realizations have one type over `S0`
  have G : ∀ k, k ≤ n → SameGaloisType (azK k) (zwK k) (Equiv.refl _) (Equiv.refl _) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨D.lam0, hμ, Qo, aTQ, SystemArrow.refl _, trivial, trivial, ?_, ?_⟩
      · intro v
        cases v
        rfl
      · intro i
        rcases i with i | t
        · exact i.down.elim0
        · rfl
    | succ k ih =>
      intro hk
      have hU := infra_10_7_product_unique P σ hσ hμ hrec hσμ (azK k) (zwK k) (pK k)
        (azK (k + 1)) (zwK (k + 1)) (Equiv.refl _) (stE4 k β) (stE4 k β) rfl rfl rfl rfl rfl
        (hsumσ k) hunitσ (ih (Nat.le_of_succ_le hk)) (Qk k hk) (Tk k hk)
      have h2 := infra_612_sameGalois_trans_equiv hU (stE4 k β)
      refine infra_712u_sg_congr_right (infra_712_sg_congr_left h2
        (fun t => (stE4 k β).apply_symm_apply t)) (fun t => ?_)
      show (stE4 k β) ((Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)).symm
        ((stE4 k β).symm t)) = t
      rcases h : (stE4 k β).symm t with a | b
      · exact (congrArg (stE4 k β) h.symm).trans ((stE4 k β).apply_symm_apply t)
      · exact (congrArg (stE4 k β) h.symm).trans ((stE4 k β).apply_symm_apply t)
  obtain ⟨ρ, hρ, top, f1, f2, -, -, hcomm, hv⟩ := G n le_rfl
  refine ⟨Q, e, w, top.model, f1.onVertex PUnit.unit,
    (f2.onVertex PUnit.unit).comp eQ.toEmbedding, hQ, top.mem, he,
    f1.onVertex_strong PUnit.unit,
    K.strong_trans _ _ heQ (f2.onVertex_strong PUnit.unit), hQc, hwlen, hw, ?_, ?_, ?_⟩
  · intro u
    exact DFunLike.congr_fun (hcomm PUnit.unit) u
  · intro t
    have h := hv (Sum.inr t)
    exact congrArg (fun o : Occurrence K oneVertexShape (P.scheme.asSystem hρ top) => o.2)
      (show (⟨PUnit.unit, f1.onVertex PUnit.unit (zt t)⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem hρ top)) =
        ⟨PUnit.unit, f2.onVertex PUnit.unit (eQ (e (zt t)))⟩ from h)
  · intro k hk
    have h := hv (Sum.inl ⟨⟨k, hwlen ▸ hk⟩⟩)
    have h' := congrArg (fun o : Occurrence K oneVertexShape (P.scheme.asSystem hρ top) => o.2)
      (show (⟨PUnit.unit, f1.onVertex PUnit.unit (pt k)⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem hρ top)) =
        ⟨PUnit.unit, f2.onVertex PUnit.unit (eQ (wk k))⟩ from h)
    rw [← hwk k hk]
    exact h'

end
end AEC
end

/-! ### From infra_10_7_st_uniq -/
section
/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:327-328
- step: In particular D^K(x_j, Z) is determined by p₀ and tp(Z/M₀).
- note (Dec 8, interpretation): joint diagrams compared at every test size below λ₀ (aec.tex 4078 "the comparisons and local-character bounds used here fit below it"), not below μ.
- excerpt: The base-change identity in Proposition 6.12 therefore says that $ x_{j}$ has product with Z over $ M_{0}.$ In particular $ D^{K} (x_{j},$ Z) is determined by $ p_{0}$ and $ tp(Z/M_{0}).$
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Uniqueness of products (Proposition 6.12): two equally long lists of copies of `p₀`, each
having product with the same test `Z ⊆ B` over `M₀`, have the same joint diagram with `Z`. -/
theorem infra_10_7_st_uniq (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) :
    ∀ (μ : Cardinal.{u}), ClosedLevel K (singleModelData_of_categorical K).E (singleModelData_of_categorical K).D (singleModelData_of_categorical K).g μ →
    ∀ (B : PointedModel K D), Model.card B.M = μ → K.Mem B.M →
    ∀ (N N₀ : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier)
      (g₀ : Language.Embedding K.τ B.M.carrier N₀.carrier),
      K.Mem N → K.Mem N₀ → K.Strong g → K.Strong g₀ →
      ∀ (u : List N.carrier) (v : List N₀.carrier) (n : ℕ) (hu : u.length = n)
        (hv : v.length = n) (β : Type u) (Z : β → B.M.carrier),
        HasProductWithOverM0 D B g u Z → HasProductWithOverM0 D B g₀ v Z →
        JointAgree (singleModelData_of_categorical K).D D.lam0 (u.get ∘ Fin.cast hu.symm)
          (v.get ∘ Fin.cast hv.symm) (g ∘ Z) (g₀ ∘ Z) := by
  classical
  intro μ hμ B hBc hBm N N₀ g g₀ hN hN₀ hg hg₀ u v n hu hv β Z hP hP₀
  have hinf : aleph0 ≤ D.lam0 := hD0.1.le
  have hM0c : #D.M0.carrier = D.lam0 := D.card_eq
  have hBl : D.lam0 ≤ Model.card B.M := by
    rw [← hM0c]; exact Cardinal.mk_le_of_injective B.copy.injective
  have hcardM : ∀ M : Model K.τ, D.lam0 ≤ Model.card M → ∀ ρ, aleph0 ≤ ρ → ρ < D.lam0 →
      (singleModelData_of_categorical K).D.t ρ ≤ Model.card M :=
    fun M hM ρ h0 hρ => (hD0.closedLevel.t_lt h0 hρ).le.trans hM
  obtain ⟨N', h, A, fa, a, hN', hh, hA, hfa, ha, hAc, hac, hAZ, hprod⟩ := hP
  obtain ⟨N₀', h₀, A₀, fa₀, a₀, hN₀', hh₀, hA₀, hfa₀, ha₀, hA₀c, hac₀, hAZ₀, hprod₀⟩ := hP₀
  have hN'c : D.lam0 ≤ Model.card N' := by
    rw [← hAc]; exact Cardinal.mk_le_of_injective a.injective
  have hN₀'c : D.lam0 ≤ Model.card N₀' := by
    rw [← hA₀c]; exact Cardinal.mk_le_of_injective a₀.injective
  -- the test has size at most λ₀ (it lies in `A`)
  have hZc : #(Set.range Z) ≤ D.lam0 := by
    rw [← hAc]
    refine Cardinal.mk_le_of_injective
      (f := fun t : Set.range Z => Classical.choose (hAZ (Classical.choose t.2))) ?_
    intro t t' htt
    have e1 := Classical.choose_spec (hAZ (Classical.choose t.2))
    have e2 := Classical.choose_spec (hAZ (Classical.choose t'.2))
    have z1 := Classical.choose_spec t.2
    have z2 := Classical.choose_spec t'.2
    apply Subtype.ext
    rw [← z1, ← z2]
    apply g.injective; apply h.injective
    rw [← e1, ← e2]
    exact congrArg a htt
  -- a λ₀-section `C` of `B` containing the copy of `M₀` and `Z`
  obtain ⟨C, sC, hC, hsC, hCc, hcovC⟩ := exists_strong_hull_exact_card K D.lam0 hls0 hinf B.M
    hBm hBl (Set.range B.copy ∪ Set.range Z) (by
      refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ hZc)
      exact Cardinal.mk_range_le.trans hM0c.le)
  have hcm' : ∀ m, ∃ y, sC y = B.copy m := fun m => hcovC _ (Or.inl ⟨m, rfl⟩)
  let fm := factorEmbedding B.copy sC hcm'
  have hfm : ∀ m, sC (fm m) = B.copy m := fun m =>
    congrArg (fun e => e m) (factorEmbedding_comp B.copy sC hcm')
  have hfms : K.Strong fm := strongFactorEmbedding B.copy sC B.copy_strong hsC hcm'
  let cz : β → C.carrier := fun z => Classical.choose (hcovC _ (Or.inr ⟨z, rfl⟩))
  have hcz : ∀ z, sC (cz z) = Z z := fun z => Classical.choose_spec (hcovC _ (Or.inr ⟨z, rfl⟩))
  -- λ₀-sections of the two hosts containing the bases, the lists and `C`
  let eC : Language.Embedding K.τ C.carrier N'.carrier := (h.comp g).comp sC
  let eC₀ : Language.Embedding K.τ C.carrier N₀'.carrier := (h₀.comp g₀).comp sC
  have heC : K.Strong eC := K.strong_trans _ _ hsC (K.strong_trans _ _ hg hh)
  have heC₀ : K.Strong eC₀ := K.strong_trans _ _ hsC (K.strong_trans _ _ hg₀ hh₀)
  obtain ⟨S, s, a', u', hS, hs, ha', hSc, has, hu'm, hprod', hcovS⟩ :=
    infra_10_7_st_uniq_section K D hD hD0 hls0 A N' fa a hA hN' hfa ha hAc (u.map h) hprod
      (Set.range eC) (Cardinal.mk_range_le.trans hCc.le)
  obtain ⟨S₀, s₀, a₀', v', hS₀, hs₀, ha₀', hS₀c, has₀, hv'm, hprod₀', hcovS₀⟩ :=
    infra_10_7_st_uniq_section K D hD hD0 hls0 A₀ N₀' fa₀ a₀ hA₀ hN₀' hfa₀ ha₀ hA₀c (v.map h₀)
      hprod₀ (Set.range eC₀) (Cardinal.mk_range_le.trans hCc.le)
  have hcS' : ∀ x, ∃ y, s y = eC x := fun x => hcovS _ ⟨x, rfl⟩
  have hcS₀' : ∀ x, ∃ y, s₀ y = eC₀ x := fun x => hcovS₀ _ ⟨x, rfl⟩
  let cS := factorEmbedding eC s hcS'
  let cS₀ := factorEmbedding eC₀ s₀ hcS₀'
  have hcS : K.Strong cS := strongFactorEmbedding eC s heC hs hcS'
  have hcS₀ : K.Strong cS₀ := strongFactorEmbedding eC₀ s₀ heC₀ hs₀ hcS₀'
  have hcSa : ∀ x, s (cS x) = h (g (sC x)) := fun x =>
    congrArg (fun e => e x) (factorEmbedding_comp eC s hcS')
  have hcS₀a : ∀ x, s₀ (cS₀ x) = h₀ (g₀ (sC x)) := fun x =>
    congrArg (fun e => e x) (factorEmbedding_comp eC₀ s₀ hcS₀')
  -- amalgamate the two sections over `C` at the closed level λ₀
  obtain ⟨P, p, p₀, hP, hp, hp₀, hPc, hpp⟩ := hD0.closedLevel.amalgamation C S S₀ cS cS₀ hC hS
    hS₀ hcS hcS₀ hCc hSc hS₀c
  -- the bases see `M₀` through `C`
  have hfaC : ∀ m, a' (fa m) = cS (fm m) := by
    intro m; apply s.injective; rw [has, hcSa, hac, hfm]
  have hfaC₀ : ∀ m, a₀' (fa₀ m) = cS₀ (fm m) := by
    intro m; apply s₀.injective; rw [has₀, hcS₀a, hac₀, hfm]
  -- and they contain the test `Z` through `C`
  have hZA : ∀ z, ∃ y, a' y = cS (cz z) := by
    intro z; obtain ⟨y, hy⟩ := hAZ z
    exact ⟨y, s.injective (by rw [has, hcSa, hy, hcz])⟩
  have hZA₀ : ∀ z, ∃ y, a₀' y = cS₀ (cz z) := by
    intro z; obtain ⟨y, hy⟩ := hAZ₀ z
    exact ⟨y, s₀.injective (by rw [has₀, hcS₀a, hy, hcz])⟩
  -- a fresh product over `P`
  let fP : Language.Embedding K.τ D.M0.carrier P.carrier := (p.comp cS).comp fm
  have hfP : K.Strong fP := K.strong_trans _ _ hfms (K.strong_trans _ _ hcS hp)
  obtain ⟨Q, e, w, hQ, he, hQc, hwlen, hwprod⟩ :=
    infra_10_7_st_uniq_fresh K D hD hD0 hls0 P fP hP hfP hPc n
  have hwA := hwprod.restrict (fa := fa) (p.comp a') (K.strong_trans _ _ ha' hp)
    (fun m => by simp [fP, hfaC])
  have hwA₀ := hwprod.restrict (fa := fa₀) (p₀.comp a₀') (K.strong_trans _ _ ha₀' hp₀)
    (fun m => by simp [fP, hfaC₀, hpp])
  have hu'len : u'.length = n := by
    have := congrArg List.length hu'm; simp at this; omega
  have hv'len : v'.length = n := by
    have := congrArg List.length hv'm; simp at this; omega
  obtain ⟨P1, r, r', hP1, hr, hr', hP1c, hrr, hmap1⟩ :=
    infra_10_7_st_uniq_amalg K D hD hD0 hls0 A S Q fa a' (e.comp (p.comp a')) hA hS hQ hfa ha'
      (K.strong_trans _ _ (K.strong_trans _ _ ha' hp) he) hAc hSc hQc u' w (by omega)
      hprod' hwA
  obtain ⟨P2, r₀, r₀', hP2, hr₀, hr₀', hP2c, hrr₀, hmap2⟩ :=
    infra_10_7_st_uniq_amalg K D hD hD0 hls0 A₀ S₀ Q fa₀ a₀' (e.comp (p₀.comp a₀')) hA₀ hS₀ hQ
      hfa₀ ha₀' (K.strong_trans _ _ (K.strong_trans _ _ ha₀' hp₀) he) hA₀c hS₀c hQc v' w
      (by omega) hprod₀' hwA₀
  -- the test in each model
  let ZQ : β → Q.carrier := fun z => e (p (cS (cz z)))
  have hZ1 : ∀ z, r (cS (cz z)) = r' (ZQ z) := by
    intro z; obtain ⟨y, hy⟩ := hZA z
    have := hrr y; rw [hy] at this; simpa [ZQ, hy] using this
  have hZ2 : ∀ z, r₀ (cS₀ (cz z)) = r₀' (ZQ z) := by
    intro z; obtain ⟨y, hy⟩ := hZA₀ z
    have := hrr₀ y; rw [hy] at this
    simpa [ZQ, hy, hpp] using this
  have hwl : (w.map r').length = n := by simp [hwlen]
  have hwl₀ : (w.map r₀').length = n := by simp [hwlen]
  have hul : (u.map h).length = n := by simp [hu]
  have hvl : (v.map h₀).length = n := by simp [hv]
  have J1 := JointAgree.of_strong_list (SD := (singleModelData_of_categorical K).D) D.lam0 h hh
    u (u.map h) hu hul rfl (g ∘ Z) (fun z => h (g (Z z))) (fun z => rfl)
  have J2 := JointAgree.of_strong_list (SD := (singleModelData_of_categorical K).D) D.lam0 s hs
    u' (u.map h) hu'len hul hu'm (fun z => cS (cz z)) (fun z => h (g (Z z)))
    (fun z => by rw [hcSa, hcz])
  have J3 := JointAgree.of_strong_list (SD := (singleModelData_of_categorical K).D) D.lam0 r hr
    u' (w.map r') hu'len hwl hmap1 (fun z => cS (cz z)) (fun z => r' (ZQ z)) hZ1
  have J4 := JointAgree.of_strong_list (SD := (singleModelData_of_categorical K).D) D.lam0 r' hr'
    w (w.map r') hwlen hwl rfl ZQ (fun z => r' (ZQ z)) (fun z => rfl)
  have J1' := JointAgree.of_strong_list (SD := (singleModelData_of_categorical K).D) D.lam0 h₀
    hh₀ v (v.map h₀) hv hvl rfl (g₀ ∘ Z) (fun z => h₀ (g₀ (Z z))) (fun z => rfl)
  have J2' := JointAgree.of_strong_list (SD := (singleModelData_of_categorical K).D) D.lam0 s₀
    hs₀ v' (v.map h₀) hv'len hvl hv'm (fun z => cS₀ (cz z)) (fun z => h₀ (g₀ (Z z)))
    (fun z => by rw [hcS₀a, hcz])
  have J3' := JointAgree.of_strong_list (SD := (singleModelData_of_categorical K).D) D.lam0 r₀
    hr₀ v' (w.map r₀') hv'len hwl₀ hmap2 (fun z => cS₀ (cz z)) (fun z => r₀' (ZQ z)) hZ2
  have J4' := JointAgree.of_strong_list (SD := (singleModelData_of_categorical K).D) D.lam0 r₀'
    hr₀' w (w.map r₀') hwlen hwl₀ rfl ZQ (fun z => r₀' (ZQ z)) (fun z => rfl)
  have hSl : D.lam0 ≤ Model.card S := hSc.ge
  have hS₀l : D.lam0 ≤ Model.card S₀ := hS₀c.ge
  have hQl : D.lam0 ≤ Model.card Q := hQc.ge
  have hP1l : D.lam0 ≤ Model.card P1 := hP1c.ge
  have hP2l : D.lam0 ≤ Model.card P2 := hP2c.ge
  have K1 := ((J1.trans hN' (hcardM _ hN'c) J2.symm).trans hS (hcardM _ hSl) J3).trans hP1
    (hcardM _ hP1l) J4.symm
  have K2 := ((J1'.trans hN₀' (hcardM _ hN₀'c) J2'.symm).trans hS₀ (hcardM _ hS₀l) J3').trans
    hP2 (hcardM _ hP2l) J4'.symm
  exact K1.trans hQ (hcardM _ hQl) K2.symm

end
end AEC
end

/-! ### From infra_10_7_st_chain -/
section
/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:340-357
- step: Theorem 7.13 gives a continuous witness chain (A_i : i ≤ θ) inside a λ₀-section N.
- excerpt: Take a strong section $N \leq_K B $ of size \(λ_{0}\) containing $ M_{0},$ Z, and all the copies. Their finite sublists have product type over $ M_{0}.$ The independent-list and finite-domination conclusions of Theorem 7.13 give a continuous witness chain $ (A_{i}: i ≤$ θ) inside N, starting at $ M_{0},$ in which $ x_{i}$ is free over $ A_{i}$ from $ M_{0}$ and is included in $ A_{i+1}.$ One may keep the chain inside N: at each step primeness embeds the required all-dominated increment into N over its already placed base and the specified next list. At limits finite domination keeps the next finite list free, and unions remain strong in N.
- note (restated Dec 13, fidelity): the earlier statement also placed the test `Z` inside the
  union `A_θ` of the chain. The paper only places `M₀`, `Z` and the copies in the section `N`
  and then applies local character to `tp(Z/A_θ)`; that extra conjunct is dropped. The chain is
  now stated in the terms the paper uses: the witnessing chain of Definition 7.10
  (`TiedListWitnessingChain`, each mark tied free over its stage from `M₀`, all-dominated
  increments) for the list of the points of the copies, in the single-model scheme at λ₀. The
  list is indexed by `θ ×ₗ Fin n` (the points of `x_i` in order, `i < θ`): the stage of
  `(i, 0)` is `A_i` and the stages of `(i, k)` are the successive models containing the
  earlier points of `x_i`. `Lemma 7.12(1)` (`lemma_7_12_existence`) builds the chain inside the
  ambient of the list (`Infra712Rec.preChain` has `top := L.host`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The index of the points of the copies `x_i` (`i < θ`, each of length `n`), in order. -/
abbrev stIdx (θ : Cardinal.{u}) (n : ℕ) : Type u := θ.ord.ToType ×ₗ Fin n

/-- The point of index `(i, k)`. -/
def stPt {θ : Cardinal.{u}} {n : ℕ} {α : Type u} (xN : θ.ord.ToType → List α) (d : α) :
    stIdx θ n → α :=
  fun p => (xN (ofLex p).1).getD (ofLex p).2.val d

instance ptList_linearOrder (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) (Ns : Model K.τ) (hNs : K.Mem Ns)
    (hNsc : Model.card Ns = D.lam0) (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier)
    (hfs : K.Strong fs) (δ : Type u) [LinearOrder δ] (pt : δ → Ns.carrier) :
    LinearOrder (ptList K D hD0 Ns hNs hNsc fs hfs δ pt).δ :=
  inferInstanceAs (LinearOrder δ)

instance ptList_wellFoundedLT (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) (Ns : Model K.τ) (hNs : K.Mem Ns)
    (hNsc : Model.card Ns = D.lam0) (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier)
    (hfs : K.Strong fs) (δ : Type u) [LinearOrder δ] [WellFoundedLT δ] (pt : δ → Ns.carrier) :
    WellFoundedLT (ptList K D hD0 Ns hNs hNsc fs hfs δ pt).δ :=
  inferInstanceAs (WellFoundedLT δ)

/-- The level hypotheses of Lemma 7.12(1) hold at `λ₀`. -/
theorem lamClosed_712 (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD0 : D.LamClosed) (A : SMObject K D.lam0) :
    infra_712_existence_at (singleModelData_of_categorical K) hD0.2.1 A := by
  let P := singleModelData_of_categorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have h0 : ℵ₀ < D.lam0 := hD0.1
  have hμC : D.lam0 ∈ infra_615_closed P := by
    refine ⟨hμ, ?_⟩
    intro σ hσ hσμ β₀ hβ₀
    exact (hD0.2.2.1 σ hσ hσμ).1.2 β₀ hβ₀
  have hwide := lamClosed_wide_lt K D hD0
  have hw0 : ℵ₀ ≤ infra_75_wide P ℵ₀ := le_self_add
  exact lemma_7_12_existence P hμ hD0.2 hμC
    (infra_712_recursionClosed_of_615 hμC le_rfl h0) (Order.succ_le_of_lt h0)
    (infra_712_recursionClosed_of_615 hμC hw0 hwide) (Order.succ_le_of_lt hwide) A

/-- The points of jointly independent copies, read in a λ₀-section: every duplicate-free list of
them is a product of copies of `p₀`. -/
theorem infra_10_7_st_points_product {K : AbstractElementaryClass.{u}} (D : MinimalTypeData K)
    (hD : D.ProductAxioms) (B : PointedModel K D) (θ : Cardinal.{u})
    (x : θ.ord.ToType → List B.M.carrier) (n : ℕ) (hlen : ∀ i, (x i).length = n)
    (hind : ∀ l : List θ.ord.ToType, l.Nodup → FiniteIndependent D B.M B.copy (l.flatMap x))
    (Ns : Model K.τ) (s : Language.Embedding K.τ Ns.carrier B.M.carrier)
    (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier) (hNs : K.Mem Ns) (hs : K.Strong s)
    (hfs : K.Strong fs) (hNsc : Model.card Ns = D.lam0) (hsc : ∀ m, s (fs m) = B.copy m)
    (xN : θ.ord.ToType → List Ns.carrier) (hxN : ∀ i, (xN i).map s = x i) (d : Ns.carrier)
    (l : List (stIdx θ n)) (hl : l.Nodup) :
    D.productCopies Ns fs (l.map (stPt xN d)) := by
  classical
  have hlenN : ∀ i, (xN i).length = n := fun i => by
    have := congrArg List.length (hxN i)
    rw [List.length_map] at this
    exact this.trans (hlen i)
  have hcomp : s.comp fs = B.copy := by
    ext m; exact hsc m
  have hfull : ∀ l' : List θ.ord.ToType, l'.Nodup → D.productCopies Ns fs (l'.flatMap xN) := by
    intro l' hl'
    refine (hind l' hl').product Ns fs s (l'.flatMap xN) hNs hfs hs hNsc hcomp ?_
    rw [List.map_flatMap]
    exact List.flatMap_congr (fun i _ => hxN i)
  let l' : List θ.ord.ToType := (l.map fun p => (ofLex p).1).dedup
  have hl' : l'.Nodup := List.nodup_dedup _
  have hF := hfull l' hl'
  have hFn : (l'.flatMap xN).Nodup := hD.nodup Ns fs _ hF
  obtain ⟨hFn1, hFn2⟩ := List.nodup_flatMap.mp hFn
  have hmemblock : ∀ p : stIdx θ n, stPt xN d p ∈ xN (ofLex p).1 := by
    intro p
    have hk : (ofLex p).2.val < (xN (ofLex p).1).length := by
      rw [hlenN]; exact (ofLex p).2.2
    show (xN (ofLex p).1).getD (ofLex p).2.val d ∈ xN (ofLex p).1
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  have hmeml' : ∀ p ∈ l, (ofLex p).1 ∈ l' := by
    intro p hp
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hsub : l.map (stPt xN d) ⊆ l'.flatMap xN := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact List.mem_flatMap.mpr ⟨(ofLex p).1, hmeml' p hp, hmemblock p⟩
  have hinj : ∀ p ∈ l, ∀ q ∈ l, stPt xN d p = stPt xN d q → p = q := by
    intro p hp q hq hpq
    have hi : (ofLex p).1 = (ofLex q).1 := by
      by_contra hne
      have : Std.Symm (fun a b : θ.ord.ToType => List.Disjoint (xN a) (xN b)) :=
        ⟨fun a b hab => hab.symm⟩
      have hdis := hFn2.forall (hmeml' p hp) (hmeml' q hq) hne
      exact (List.disjoint_left.mp hdis (hmemblock p)) (hpq ▸ hmemblock q)
    have hkp : (ofLex p).2.val < (xN (ofLex p).1).length := by
      rw [hlenN]; exact (ofLex p).2.2
    have hkq : (ofLex q).2.val < (xN (ofLex p).1).length := by
      rw [hlenN]; exact (ofLex q).2.2
    have hpq' : (xN (ofLex p).1)[(ofLex p).2.val] = (xN (ofLex p).1)[(ofLex q).2.val] := by
      have h1 : stPt xN d p = (xN (ofLex p).1)[(ofLex p).2.val] :=
        List.getD_eq_getElem _ _ hkp
      have h2 : stPt xN d q = (xN (ofLex p).1)[(ofLex q).2.val] := by
        show (xN (ofLex q).1).getD (ofLex q).2.val d = _
        rw [← hi]
        exact List.getD_eq_getElem _ _ hkq
      rw [← h1, ← h2]; exact hpq
    have hk : (ofLex p).2.val = (ofLex q).2.val :=
      (List.Nodup.getElem_inj_iff (hFn1 _ (hmeml' p hp))).mp hpq'
    have : ofLex p = ofLex q := Prod.ext hi (Fin.ext hk)
    exact ofLex.injective this
  have hpsn : (l.map (stPt xN d)).Nodup := List.Nodup.map_on hinj hl
  obtain ⟨l2, hperm, hsubl⟩ := List.subperm_of_subset hpsn hsub
  exact hD.perm Ns fs l2 _ hperm (hD.sublist Ns fs l2 _ hsubl hF)

/-- **The witnessing chain of the copies (Lemma 7.12(1) / Theorem 7.13).** A λ₀-section
`Ns ≤ B` containing `M₀`, `Z` and the copies `x_i`, and a witnessing chain with all-dominated
increments for the list of the points of the copies over `M₀`. -/
theorem infra_10_7_st_chain (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    (B : PointedModel K D) (hB : K.Mem B.M) (hcard : D.lam0 < Model.card B.M)
    (β : Type u) (Z : β → B.M.carrier) (θ : Cardinal.{u}) (hθ : θ.IsRegular) (hZ : #β < θ)
    (hθ0 : θ < D.lam0) (x : θ.ord.ToType → List B.M.carrier) (n : ℕ)
    (hlen : ∀ i, (x i).length = n)
    (hind : ∀ l : List θ.ord.ToType, l.Nodup → FiniteIndependent D B.M B.copy (l.flatMap x)) :
    ∃ (Ns : Model K.τ) (s : Language.Embedding K.τ Ns.carrier B.M.carrier)
      (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier)
      (xN : θ.ord.ToType → List Ns.carrier) (hNs : K.Mem Ns) (hfs : K.Strong fs)
      (hNsc : Model.card Ns = D.lam0) (d : Ns.carrier),
      K.Strong s ∧ (∀ m, s (fs m) = B.copy m) ∧ (∀ z, ∃ y, s y = Z z) ∧
      (∀ i, (xN i).map s = x i) ∧
      ∃ C : TiedListWitnessingChain
          (ptList K D hD0 Ns hNs hNsc fs hfs (stIdx θ n) (stPt xN d)),
        C.AllDominatedIncrement := by
  classical
  have hinf : aleph0 ≤ D.lam0 := hD0.1.le
  have hM0c : #D.M0.carrier = D.lam0 := D.card_eq
  have hθinf : aleph0 ≤ θ := hθ.aleph0_le
  -- the points of the copies
  let pts : θ.ord.ToType × Fin n → B.M.carrier :=
    fun p => (x p.1).get (Fin.cast (hlen p.1).symm p.2)
  have hidxc : #(θ.ord.ToType × Fin n) ≤ D.lam0 := by
    have he : #(θ.ord.ToType × Fin n) = θ * n := by simp
    rw [he]
    exact (Cardinal.mul_lt_of_lt hinf hθ0 ((Cardinal.natCast_lt_aleph0 (n := n)).trans_le hinf)).le
  have hSc : #(Set.range B.copy ∪ Set.range Z ∪ Set.range pts : Set B.M.carrier) ≤ D.lam0 := by
    refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
    · refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
      · exact Cardinal.mk_range_le.trans hM0c.le
      · exact Cardinal.mk_range_le.trans (hZ.trans hθ0).le
    · exact Cardinal.mk_range_le.trans hidxc
  obtain ⟨Ns, s, hNs, hs, hNsc, hcov⟩ := exists_strong_hull_exact_card K D.lam0 hls0 hinf B.M hB
    hcard.le _ hSc
  have hcm : ∀ m, ∃ y, s y = B.copy m := fun m => hcov _ (Or.inl (Or.inl ⟨m, rfl⟩))
  let fs := factorEmbedding B.copy s hcm
  have hfsc : ∀ m, s (fs m) = B.copy m := fun m =>
    congrArg (fun e => e m) (factorEmbedding_comp B.copy s hcm)
  have hfs : K.Strong fs := strongFactorEmbedding B.copy s B.copy_strong hs hcm
  have hNsne : Nonempty Ns.carrier := by
    have : Nonempty D.M0.carrier := by
      rw [← Cardinal.mk_ne_zero_iff, hM0c]
      exact (Cardinal.aleph0_pos.trans_le hinf).ne'
    exact this.map fs
  let d : Ns.carrier := Classical.choice hNsne
  let r : B.M.carrier → Ns.carrier := fun y => if h : ∃ c, s c = y then Classical.choose h else d
  have hr : ∀ y, (∃ c, s c = y) → s (r y) = y := by
    intro y hy
    have : r y = Classical.choose hy := dite_eq_left_of_eq_true (eq_true hy)
    rw [this]
    exact Classical.choose_spec hy
  let xN : θ.ord.ToType → List Ns.carrier := fun i => (x i).map r
  have hxN : ∀ i, (xN i).map s = x i := by
    intro i
    show ((x i).map r).map s = x i
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (x i)]
    refine List.map_congr_left (fun y hy => ?_)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
    refine hr _ (hcov _ (Or.inr ⟨(i, ⟨k, (hlen i) ▸ hk⟩), rfl⟩))
  have hprod := infra_10_7_st_points_product D hD B θ x n hlen hind Ns s fs hNs hs hfs hNsc hfsc
    xN hxN d
  have hPI := infra_10_7_list_indep K D hD hD0 Ns hNs hNsc fs hfs (stIdx θ n) (stPt xN d) hprod
  have hδ : #(ptList K D hD0 Ns hNs hNsc fs hfs (stIdx θ n) (stPt xN d)).δ ≤ D.lam0 := by
    show #(θ.ord.ToType ×ₗ Fin n) ≤ D.lam0
    exact (Cardinal.mk_congr (ofLex (α := θ.ord.ToType × Fin n))).le.trans hidxc
  obtain ⟨C, hC⟩ := lamClosed_712 K D hD0 (M0obj K D)
    (ptList K D hD0 Ns hNs hNsc fs hfs (stIdx θ n) (stPt xN d)) hδ hPI
  exact ⟨Ns, s, fs, xN, hNs, hfs, hNsc, d, hs, hfsc,
    fun z => hcov _ (Or.inl (Or.inr ⟨z, rfl⟩)), hxN, C, hC⟩

end
end AEC
end

/-! ### From infra_10_7_st_local -/
section
/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:351-364
- step: local character for tp(Z/A_θ), then the product identities of Proposition 6.12.
- excerpt: Since cf(θ) \textgreater{} \textbar Z\textbar, local character applies to $ tp(Z/A_{θ}).$ It is free from some $ A_{i}.$ For a later j \textless{} θ, its restriction to $ A_{j+1}$ is free over $ A_{j},$ so Z and $ x_{j}$ have product over $ A_{j}.$ The type of $ x_{j}$ over $ A_{j}$ is free from $ M_{0}.$ The base-change identity in Proposition 6.12 therefore says that $ x_{j}$ has product with Z over $ M_{0}.$ In particular $ D^{K} (x_{j},$ Z) is determined by $ p_{0}$ and $ tp(Z/M_{0}).$
- note (restated Dec 13, fidelity): the earlier form assumed `Z ⊆ A_θ` and only used regularity
  of `θ`. The paper places `Z` in the section `N` and applies local character to `tp(Z/A_θ)`;
  this is now what is proved. Tied local character (`infra_78_tied_local`, Proposition 6.13) on
  the stages below the top of the witnessing chain of `infra_10_7_st_chain` (cofinality `θ >
  |Z|`) gives a stage `S0` from which `tp(Z/A_θ)` is free. For a block `j` beyond that stage,
  each point of `x_j` is outside its stage (Lemma 10.1 for the free mark), and
  `infra_10_7_local_product` identifies `(x_j, Z)` over `S0` with `Z` followed by a fresh
  product of copies of `p₀` over a λ₀-model containing `M₀` and `Z`. The identification is
  amalgamated with `B` over the section (`infra_78_tuple_amalgam_large_categorical`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Products of copies of `p₀` over a λ₀-model are preserved by strong maps of the host. -/
theorem IsProductOverModel.map {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
    (hD : D.ProductAxioms) {A Q N' : Model K.τ}
    {fa : Language.Embedding K.τ D.M0.carrier A.carrier}
    {e : Language.Embedding K.τ A.carrier Q.carrier} {w : List Q.carrier}
    (hw : IsProductOverModel D fa e w) (ψ : Language.Embedding K.τ Q.carrier N'.carrier)
    (hψ : K.Strong ψ) (hQ : K.Mem Q) (hN' : K.Mem N') (hfa : K.Strong fa) (he : K.Strong e) :
    IsProductOverModel D fa (ψ.comp e) (w.map ψ) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (D.realizes_strong hD (e.comp fa) ψ hQ hN' (K.strong_trans _ _ hfa he) hψ y).mpr
      (hw.1 y hy)
  · intro i
    have hi : i.val < w.length := i.2.trans_eq (List.length_map _)
    obtain ⟨M', k, b, hM', hk, hb, hMc, hkb, hprev, hout⟩ := hw.2 ⟨i.val, hi⟩
    refine ⟨M', ψ.comp k, b, hM', K.strong_trans _ _ hk hψ, hb, hMc,
      fun z => congrArg ψ (hkb z), ?_, ?_⟩
    · intro j hj
      have hjw : j.val < w.length := j.2.trans_eq (List.length_map _)
      obtain ⟨y, hy⟩ := hprev ⟨j.val, hjw⟩ (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hj))
      refine ⟨y, ?_⟩
      show ψ (k y) = (w.map ψ).get j
      rw [hy]
      simp
    · intro y hy
      apply hout y
      apply ψ.injective
      have : ψ (k y) = (w.map ψ).get i := hy
      rw [this]
      simp

set_option maxHeartbeats 3200000 in
/-- **A copy has product with the test (local character and Proposition 6.12).** For the
witnessing chain of `infra_10_7_st_chain`, some copy `x_j` is a product of copies of `p₀` over a
λ₀-model containing `M₀` and `Z`. -/
theorem infra_10_7_st_local (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    (B : PointedModel K D) (hB : K.Mem B.M) (hcard : D.lam0 < Model.card B.M)
    (hcat : Categorical K (Model.card B.M))
    (β : Type u) (Z : β → B.M.carrier) (θ : Cardinal.{u}) (hθ : θ.IsRegular) (hZ : #β < θ)
    (hθ0 : θ < D.lam0) (x : θ.ord.ToType → List B.M.carrier) (n : ℕ)
    (hlen : ∀ i, (x i).length = n)
    (hind : ∀ l : List θ.ord.ToType, l.Nodup → FiniteIndependent D B.M B.copy (l.flatMap x))
    (Ns : Model K.τ) (s : Language.Embedding K.τ Ns.carrier B.M.carrier)
    (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier)
    (xN : θ.ord.ToType → List Ns.carrier) (hNs : K.Mem Ns) (hfs : K.Strong fs)
    (hNsc : Model.card Ns = D.lam0) (d : Ns.carrier)
    (hs : K.Strong s) (hsc : ∀ m, s (fs m) = B.copy m) (hsZ : ∀ z, ∃ y, s y = Z z)
    (hxN : ∀ i, (xN i).map s = x i)
    (C : TiedListWitnessingChain
      (ptList K D hD0 Ns hNs hNsc fs hfs (stIdx θ n) (stPt xN d))) :
    ∃ j, HasProductWithOverM0 D B (Language.Embedding.refl K.τ B.M.carrier) (x j) Z := by
  classical
  let P := singleModelData_of_categorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have h0 : ℵ₀ < D.lam0 := hD0.1
  have hθinf : ℵ₀ ≤ θ := hθ.aleph0_le
  have hne : Nonempty θ.ord.ToType := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]
    exact (Cardinal.aleph0_pos.trans_le hθinf).ne'
  have hnomax : NoMaxOrder θ.ord.ToType := Cardinal.noMaxOrder hθinf
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- no points: the section itself is the base
    obtain ⟨j⟩ := hne
    have hxj : x j = [] := List.length_eq_zero_iff.mp ((hlen j).trans hn)
    refine ⟨j, B.M, Language.Embedding.refl K.τ B.M.carrier, Ns, fs, s, hB,
      K.strong_refl _ hB, hNs, hfs, hs, hNsc, fun m => hsc m, fun z => hsZ z, ?_⟩
    rw [hxj]
    exact ⟨fun y hy => (List.not_mem_nil hy).elim, fun i => i.elim0⟩
  -- the chain data
  let L := ptList K D hD0 Ns hNs hNsc fs hfs (stIdx θ n) (stPt xN d)
  let No : SMObject K D.lam0 := SMObject.ofModel Ns hNs hNsc
  let eN := SMObject.ofModelEquiv Ns hNs hNsc
  have heN : K.Strong eN.toEmbedding := strong_of_equiv K eN hNs
  let T : SMObject K D.lam0 := C.top
  let gT : Language.Embedding K.τ Ns.carrier T.model.carrier :=
    (C.listToTop.onVertex PUnit.unit).comp eN.toEmbedding
  have hgT : K.Strong gT := K.strong_trans _ _ heN (C.listToTop.onVertex_strong PUnit.unit)
  have hlenN : ∀ i, (xN i).length = n := fun i => by
    have := congrArg List.length (hxN i)
    rw [List.length_map] at this
    exact this.trans (hlen i)
  have hrealN : ∀ p : stIdx θ n, D.realizes Ns fs (stPt xN d p) := fun p =>
    (D.singleton Ns fs _).mp (by
      simpa using infra_10_7_st_points_product D hD B θ x n hlen hind Ns s fs hNs hs hfs hNsc hsc
        xN hxN d [p] (List.nodup_singleton p))
  let PT : stIdx θ n → T.model.carrier := fun p => gT (stPt xN d p)
  have hrealT : ∀ p, D.realizes T.model (gT.comp fs) (PT p) := fun p =>
    (D.realizes_strong hD fs gT hNs T.mem hfs hgT _).mpr (hrealN p)
  -- the copy of `M₀` through the stages
  have hinto : ∀ (t : WithTop L.δ) (m : D.M0.carrier),
      C.toTop.onVertex PUnit.unit ((C.step (le_top : t ≤ ⊤)).onVertex PUnit.unit
        ((C.into t).onVertex PUnit.unit (M0equiv K D m))) = gT (fs m) := by
    intro t m
    have h1 := DFunLike.congr_fun (C.into_step (le_top : t ≤ ⊤) PUnit.unit) (M0equiv K D m)
    have h2 := DFunLike.congr_fun (C.comm_A PUnit.unit) (M0equiv K D m)
    have h3 : L.incl.onVertex PUnit.unit (M0equiv K D m) = eN (fs m) :=
      codedArrow_apply K hμ D.inM0 hNs D.card_eq hNsc fs hfs m
    exact (congrArg (C.toTop.onVertex PUnit.unit) h1).trans
      (h2.trans (congrArg (C.listToTop.onVertex PUnit.unit) h3))
  -- marks are the points
  have hmarkTop : ∀ p : L.δ,
      C.toTop.onVertex PUnit.unit (C.mark p ⊤ (WithTop.coe_lt_top p) PUnit.unit).2 = PT p := by
    intro p
    have h := C.mark_spec p PUnit.unit
    exact congrArg (fun o : Occurrence K oneVertexShape (P.scheme.asSystem hμ T) => o.2) h
  have hmark : ∀ (p : L.δ) (t : WithTop L.δ) (h : (p : WithTop L.δ) < t),
      C.toTop.onVertex PUnit.unit ((C.step (le_top : t ≤ ⊤)).onVertex PUnit.unit
        (C.mark p t h PUnit.unit).2) = PT p := by
    intro p t h
    have h1 := C.mark_step p h (le_top : t ≤ ⊤) PUnit.unit
    have h2 : (C.step (le_top : t ≤ ⊤)).onVertex PUnit.unit (C.mark p t h PUnit.unit).2 =
        (C.mark p ⊤ (WithTop.coe_lt_top p) PUnit.unit).2 :=
      congrArg (fun o : Occurrence K oneVertexShape (P.scheme.asSystem hμ (C.stage ⊤)) => o.2) h1
    rw [h2]
    exact hmarkTop p
  -- each point is outside its stage (Lemma 10.1 for the free mark)
  have hfreeout : ∀ (p : L.δ) (w : (C.stage (p : WithTop L.δ)).model.carrier),
      C.toTop.onVertex PUnit.unit ((C.step (le_top : (p : WithTop L.δ) ≤ ⊤)).onVertex PUnit.unit
        w) ≠ PT p := by
    intro p w hw
    let pT : GaloisTypeRep K oneVertexShape P.scheme hμ (C.stage (p : WithTop L.δ)) :=
      asTuple (C.step (le_top : (p : WithTop L.δ) ≤ ⊤)) (C.step_arrow _)
        (C.mark p ⊤ (WithTop.coe_lt_top p))
    let pR := pT.restrict (C.into (p : WithTop L.δ)) (C.into_arrow _)
    have hfreeM : General.IsTiedFreeMixed (C.into (p : WithTop L.δ)) pR pT (Equiv.refl _) :=
      fun seq {ι} Z Z0 h1 h2 h3 h4 => C.free p seq Z Z0 h1 h2 h3 h4
    have hpidx : #pR.idx ≤ ℵ₀ := by
      show #(PUnit.{u + 1}) ≤ ℵ₀
      exact Cardinal.mk_le_aleph0
    have hpn : ∀ (i : pR.idx) (y : ((P.scheme.asSystem hμ (M0obj K D)).obj (pR.val i).1).carrier),
        pR.incl.onVertex (pR.val i).1 y ≠ (pR.val i).2 := by
      intro i y hy
      obtain ⟨m, rfl⟩ := (M0equiv K D).surjective y
      have h1 : C.toTop.onVertex PUnit.unit
          ((C.step (le_top : (p : WithTop L.δ) ≤ ⊤)).onVertex PUnit.unit
            ((C.into (p : WithTop L.δ)).onVertex PUnit.unit (M0equiv K D m))) =
          C.toTop.onVertex PUnit.unit (C.mark p ⊤ (WithTop.coe_lt_top p) PUnit.unit).2 :=
        congrArg (C.toTop.onVertex PUnit.unit) hy
      rw [hinto, hmarkTop] at h1
      exact D.realizes_not_base hD fs hNs hfs (hrealN p) m (gT.injective h1)
    obtain ⟨seq, ht, -, hlong⟩ := infra_78_exists_seq_ge P ℵ₀ le_rfl hμ (lamClosed_rec0 K D hD0)
      (Order.succ_le_of_lt h0) pR rfl hpidx (t := 1) (lt_of_lt_of_le one_lt_aleph0 h0.le)
    have hout := infra_10_1_remaining P.scheme P.isWorkingPackage (C.into (p : WithTop L.δ))
      (C.into_arrow _) le_rfl pR pT (Equiv.refl _) ⟨Equiv.refl _⟩ hpn seq hlong ht hfreeM
      PUnit.unit w
    exact hout ((C.toTop.onVertex PUnit.unit).injective (hw.trans (hmarkTop p).symm))
  -- the top stage is a limit of the stages below it
  obtain ⟨j0⟩ := hne
  let q0 : L.δ := (toLex (j0, (⟨0, hn⟩ : Fin n)) : stIdx θ n)
  have hex : ∃ i : WithTop L.δ, i < ⊤ := ⟨(q0 : WithTop L.δ), WithTop.coe_lt_top _⟩
  have hnc : ∀ i : WithTop L.δ, ¬ i ⋖ ⊤ := by
    intro i hi
    obtain ⟨p, rfl⟩ := WithTop.ne_top_iff_exists.mp hi.lt.ne
    obtain ⟨a', ha'⟩ := exists_gt (ofLex (p : stIdx θ n)).1
    let q : L.δ := (toLex (a', (⟨0, hn⟩ : Fin n)) : stIdx θ n)
    have hpq : p < q := Prod.Lex.lt_iff.mpr (Or.inl ha')
    exact hi.2 (WithTop.coe_lt_coe.mpr hpq) (WithTop.coe_lt_top q)
  let CC := infra_711_belowChain C ⊤ hnc hex
  -- the test over the top stage
  choose zN hzN using hsZ
  let zT : GaloisTypeRep K oneVertexShape P.scheme hμ (C.stage ⊤) :=
    ⟨D.lam0, hμ, T, C.toTop, trivial, β, fun t => T.occ (gT (zN t))⟩
  let σ : Cardinal.{u} := max ℵ₀ #β
  have hσ : ℵ₀ ≤ σ := le_max_left _ _
  have hβl : #β < D.lam0 := hZ.trans hθ0
  have hσl : σ < D.lam0 := max_lt h0 hβl
  have hcof : #zT.idx < CC.δ.cof := by
    show #β < (Ordinal.type (fun a b : {i : WithTop L.δ // i < ⊤} => a < b)).cof
    rw [Ordinal.cof_type]
    refine lt_of_lt_of_le hZ ?_
    rw [Order.le_cof_iff]
    intro S hS
    have hsel : ∀ y : S, ∃ p : L.δ, (p : WithTop L.δ) = y.1.1 := fun y =>
      WithTop.ne_top_iff_exists.mp y.1.2.ne
    choose F hF using hsel
    have hcofin : IsCofinal (Set.range fun y : S => (ofLex (F y : stIdx θ n)).1) := by
      intro a
      let qa : L.δ := (toLex (a, (⟨0, hn⟩ : Fin n)) : stIdx θ n)
      let ea : {i : WithTop L.δ // i < ⊤} := ⟨(qa : WithTop L.δ), WithTop.coe_lt_top _⟩
      obtain ⟨y, hyS, hle⟩ := hS ea
      refine ⟨_, ⟨⟨y, hyS⟩, rfl⟩, ?_⟩
      have h1 : (qa : WithTop L.δ) ≤ (F ⟨y, hyS⟩ : WithTop L.δ) :=
        le_of_le_of_eq (show (qa : WithTop L.δ) ≤ y.1 from hle) (hF ⟨y, hyS⟩).symm
      have h2 : qa ≤ F ⟨y, hyS⟩ := WithTop.coe_le_coe.mp h1
      rcases Prod.Lex.le_iff.mp h2 with h3 | h3
      · exact h3.le
      · exact h3.1.le
    have hθc : θ = Order.cof θ.ord.ToType := ((Ordinal.cof_toType _).trans hθ.cof_ord).symm
    exact hθc.le.trans ((Order.cof_le hcofin).trans Cardinal.mk_range_le)
  obtain ⟨i, hi, hfreeZ⟩ := infra_78_tied_local P σ hσ hμ (lamClosed_rec K D hD0 hσ hσl)
    (Order.succ_le_of_lt hσl) CC zT rfl (le_max_right _ _) hcof
  let ei := Ordinal.enum (α := {i : WithTop L.δ // i < ⊤}) (· < ·) ⟨i, hi⟩
  let s0 : WithTop L.δ := ei.1
  have hs0 : s0 < ⊤ := ei.2
  obtain ⟨p0, hp0⟩ := WithTop.ne_top_iff_exists.mp hs0.ne
  obtain ⟨j, hj⟩ := exists_gt (ofLex (p0 : stIdx θ n)).1
  let qk : Fin n → L.δ := fun k => (toLex (j, k) : stIdx θ n)
  have hs0q : ∀ k, s0 < ((qk k : L.δ) : WithTop L.δ) := by
    intro k
    rw [← hp0]
    exact WithTop.coe_lt_coe.mpr (Prod.Lex.lt_iff.mpr (Or.inl hj))
  -- the data of `infra_10_7_local_product`
  let inclT : SystemArrow K oneVertexShape (P.scheme.asSystem hμ (C.stage s0))
      (P.scheme.asSystem hμ T) := SystemArrow.comp (C.step hs0.le) C.toTop
  let c0 : Language.Embedding K.τ D.M0.carrier (C.stage s0).model.carrier :=
    ((C.into s0).onVertex PUnit.unit).comp (M0equiv K D).toEmbedding
  have hc0 : K.Strong c0 :=
    K.strong_trans _ _ (M0equiv_strong K D) ((C.into s0).onVertex_strong PUnit.unit)
  have hinclc0 : ∀ m, inclT.onVertex PUnit.unit (c0 m) = gT (fs m) := fun m => hinto s0 m
  have hcT : (inclT.onVertex PUnit.unit).comp c0 = gT.comp fs := by
    ext m
    exact hinclc0 m
  let pt : ℕ → T.model.carrier := fun k => gT ((xN j).getD k d)
  have hreal : ∀ k, k < n → D.realizes T.model ((inclT.onVertex PUnit.unit).comp c0) (pt k) := by
    intro k hk
    rw [hcT]
    exact hrealT (qk ⟨k, hk⟩)
  have hstage : ∀ k, k < n → ∃ (Sk : SMObject K D.lam0)
      (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ (C.stage s0))
        (P.scheme.asSystem hμ Sk))
      (g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Sk) (P.scheme.asSystem hμ T)),
      (∀ y, g.onVertex PUnit.unit (f.onVertex PUnit.unit y) = inclT.onVertex PUnit.unit y) ∧
      (∀ i, i < k → ∃ w, g.onVertex PUnit.unit w = pt i) ∧
      ∀ w, g.onVertex PUnit.unit w ≠ pt k := by
    intro k hk
    refine ⟨C.stage ((qk ⟨k, hk⟩ : L.δ) : WithTop L.δ), C.step (hs0q ⟨k, hk⟩).le,
      SystemArrow.comp (C.step (le_top : ((qk ⟨k, hk⟩ : L.δ) : WithTop L.δ) ≤ ⊤)) C.toTop,
      ?_, ?_, ?_⟩
    · intro y
      exact congrArg (C.toTop.onVertex PUnit.unit)
        (DFunLike.congr_fun (C.step_comp (hs0q ⟨k, hk⟩).le le_top PUnit.unit) y)
    · intro i hik
      have hlt : ((qk ⟨i, hik.trans hk⟩ : L.δ) : WithTop L.δ) <
          ((qk ⟨k, hk⟩ : L.δ) : WithTop L.δ) :=
        WithTop.coe_lt_coe.mpr (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, Fin.mk_lt_mk.mpr hik⟩))
      exact ⟨_, hmark (qk ⟨i, hik.trans hk⟩) _ hlt⟩
    · intro w
      exact hfreeout (qk ⟨k, hk⟩) w
  have hUpt : ∀ k, k < n → ∃ w, C.toTop.onVertex PUnit.unit w = pt k := fun k hk =>
    ⟨_, hmarkTop (qk ⟨k, hk⟩)⟩
  obtain ⟨Q, e, w, W, φ1, φ2, hQ, hW, he, hφ1, hφ2, hQc, hwlen, hw, hS0, hZW, hptW⟩ :=
    infra_10_7_local_product K D hD hD0 hls0 (C.stage s0) T inclT c0 hc0 n pt hreal hstage β hβl
      (fun t => gT (zN t)) (C.stage ⊤) (C.step hs0.le) C.toTop (fun y => rfl) hUpt hfreeZ
  -- a λ₀-section of the amalgam, and its amalgam with `B` over the section `Ns`
  obtain ⟨S', s', g1, g2, hS', hs', hg1, hg2, hS'c, hsg1, hsg2⟩ :=
    exists_section_two K D.lam0 hls0 h0.le hW φ1 φ2 hφ1 hφ2 T.card hQc
  have hf0 : K.Strong (g1.comp gT) := K.strong_trans _ _ hgT hg1
  obtain ⟨Pm, r0, r1, hPm, hr0, hr1, -, hr, -⟩ :=
    infra_78_tuple_amalgam_large_categorical (E := P.E) (D := P.D) (g := P.g) hD0.closedLevel
      (le_refl ℵ₀) h0 (α := PEmpty.{u + 1}) (by simp) Ns S' B.M (g1.comp gT) s
      PEmpty.elim PEmpty.elim hNs hS' hB hf0 hs hNsc hS'c hcard.le hcat (by
        intro β' _ ρ hρ0 hρ p hjoint h₀ h₁
        have hNt : P.D.t ρ ≤ Model.card Ns := (hD0.closedLevel.t_lt hρ0 hρ).le.trans hNsc.ge
        have a1 : P.D.same hjoint hNs hS' hNt h₀ (Sum.elim PEmpty.elim p)
            (Sum.elim PEmpty.elim (fun b => (g1.comp gT) (p b))) := by
          refine P.D.of_strong hjoint hNs hS' hNt h₀ _ _ (g1.comp gT) hρ0 hf0 ?_
          rintro (i | b)
          · exact i.elim
          · rfl
        have a2 : P.D.same hjoint hNs hB hNt h₁ (Sum.elim PEmpty.elim p)
            (Sum.elim PEmpty.elim (fun b => s (p b))) := by
          refine P.D.of_strong hjoint hNs hB hNt h₁ _ _ s hρ0 hs ?_
          rintro (i | b)
          · exact i.elim
          · rfl
        exact P.D.trans hjoint hS' hNs hB h₀ hNt h₁ _ _ _
          (P.D.symm hjoint hNs hS' hNt h₀ _ _ a1) a2)
  have I1 : ∀ y, g1 (inclT.onVertex PUnit.unit y) = g2 (e (inclT.onVertex PUnit.unit y)) :=
    fun y => s'.injective ((hsg1 _).trans ((hS0 y).trans (hsg2 _).symm))
  have I2 : ∀ t, g1 (gT (zN t)) = g2 (e (gT (zN t))) :=
    fun t => s'.injective ((hsg1 _).trans ((hZW t).trans (hsg2 _).symm))
  have I3 : ∀ (k : ℕ) (hk : k < w.length), g1 (pt k) = g2 (w[k]) :=
    fun k hk => s'.injective ((hsg1 _).trans ((hptW k hk).trans (hsg2 _).symm))
  let ψ : Language.Embedding K.τ Q.carrier Pm.carrier := r0.comp g2
  have hψ : K.Strong ψ := K.strong_trans _ _ hg2 hr0
  have hfa : K.Strong (gT.comp fs) := K.strong_trans _ _ hfs hgT
  refine ⟨j, Pm, r1, T.model, gT.comp fs, ψ.comp e, hPm, hr1, T.mem, hfa,
    K.strong_trans _ _ he hψ, T.card, ?_, ?_, ?_⟩
  · intro m
    show r0 (g2 (e (gT (fs m)))) = r1 (B.copy m)
    have e1 : g1 (gT (fs m)) = g2 (e (gT (fs m))) :=
      (congrArg g1 (hinclc0 m)).symm.trans
        ((I1 (c0 m)).trans (congrArg (fun y => g2 (e y)) (hinclc0 m)))
    exact (congrArg r0 e1.symm).trans ((hr (fs m)).trans (congrArg r1 (hsc m)))
  · intro z
    refine ⟨gT (zN z), ?_⟩
    show r0 (g2 (e (gT (zN z)))) = r1 (Z z)
    exact (congrArg r0 (I2 z).symm).trans ((hr (zN z)).trans (congrArg r1 (hzN z)))
  · have hmap : (x j).map r1 = w.map ψ := by
      apply List.ext_getElem
      · rw [List.length_map, List.length_map, hlen j, hwlen]
      · intro k h1 h2
        rw [List.length_map] at h1 h2
        have hkN : k < (xN j).length := by rw [hlenN j, ← hlen j]; exact h1
        rw [List.getElem_map, List.getElem_map]
        have hxk : (x j)[k] = s ((xN j)[k]) := by
          have := hxN j
          simp only [← this, List.getElem_map]
        have hptk : pt k = gT ((xN j)[k]) := congrArg gT (List.getD_eq_getElem _ _ hkN)
        show r1 ((x j)[k]) = r0 (g2 (w[k]))
        exact (congrArg r1 hxk).trans ((hr _).symm.trans
          (congrArg r0 ((congrArg g1 hptk.symm).trans (I3 k h2))))
    rw [hmap]
    have hw' : IsProductOverModel D (gT.comp fs) e w := hcT ▸ hw
    exact hw'.map hD ψ hψ hQ hPm hfa he

end
end AEC
end
