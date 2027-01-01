module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.Infra_10_4
public import AEC.Section4.StableDiagramConstruction
public import AEC.Section4.ClosedLevels
public import AEC.Section2.FiniteHull
public import AEC.Section10.Infra_10_7_s0

@[expose] public section
/-! ### From infra_10_5_card -/
section
/-!
# Hole tip `infra_10_5_card`

Theorem 10.5(3): finite closure has size at most `λ₀`, and infinite closure is bounded by
`|F| + λ₀`. A finite set of points sits in one strong section of size `λ₀`, and every point
of its closure is forced into that section.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal Function

theorem infra_10_5_card (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : lsNumber K ≤ D.lam0) :
    let P := {x | InPointSet D M incl x}
    let cl := pointClosure D M incl
    (∀ F : Set M.carrier, F.Finite → F ⊆ P → #(cl F) ≤ D.lam0) ∧
    (∀ F : Set M.carrier, F ⊆ P → #(cl F) ≤ #F + D.lam0) := by
  classical
  intro P cl
  have hinf0 : ℵ₀ ≤ D.lam0 := by
    obtain ⟨N, g, a, _, _, hN, _, hmiss⟩ :=
      D.exists_ext D.M0 (Language.Embedding.refl K.τ D.M0.carrier) D.inM0
        (K.strong_refl _ D.inM0) D.card_eq
    have hns : ¬ Surjective (⇑g) := fun hs => by
      obtain ⟨b, hb⟩ := hs a
      exact hmiss b hb
    by_contra hsmall
    have hlt : #D.M0.carrier < ℵ₀ := by
      have hmk : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
      rw [hmk]
      exact lt_of_not_ge hsmall
    have hltN : #N.carrier < ℵ₀ := by
      have hmk : #N.carrier = D.lam0 := by simpa [Model.card] using hN
      rw [hmk]
      exact lt_of_not_ge hsmall
    haveI : Finite D.M0.carrier := mk_lt_aleph0_iff.mp hlt
    haveI : Finite N.carrier := mk_lt_aleph0_iff.mp hltN
    have heq : #D.M0.carrier = #N.carrier := by
      have h1 : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
      have h2 : #N.carrier = D.lam0 := by simpa [Model.card] using hN
      exact h1.trans h2.symm
    have eeqv : D.M0.carrier ≃ N.carrier := Classical.choice (Cardinal.eq.mp heq)
    haveI : Fintype D.M0.carrier := Fintype.ofFinite _
    haveI : Fintype N.carrier := Fintype.ofFinite _
    exact hns ((Finite.injective_iff_surjective_of_equiv eeqv).mp g.injective)
  have forces_mono {F G : Set M.carrier} {x : M.carrier} (hFG : F ⊆ G)
      (h : Forces D M incl F x) : Forces D M incl G x := by
    intro N g f0 b hN hg hf0 hcardN hcomp hb hcov W f Dmod d0 dW hW hDm hf hdW hcardW hcardD
      hface hhit
    exact h N g f0 b hN hg hf0 hcardN hcomp hb (fun a ha => hcov a (hFG ha))
      W f Dmod d0 dW hW hDm hf hdW hcardW hcardD hface
      (fun a ha c hc => hhit a (hFG ha) c hc)
  have forced_of_closure {F : Set M.carrier} {x : M.carrier}
      (hxcl : x ∈ cl F) : Forces D M incl F x := by
    have hxcl' : InPointSet D M incl x ∧ InClosure (pointIndep D M incl) F x := by
      simpa [cl, pointClosure] using hxcl
    obtain ⟨F', hF'sub, _, hInf⟩ := hxcl'.2
    obtain ⟨S, hmax, hnot⟩ := hInf
    obtain ⟨ys, hI, hys⟩ := hmax.2.1
    have hSeq : S = {y | y ∈ ys} := by
      ext z
      change z ∈ S ↔ z ∈ ys
      exact hys z
    have hnot' : ¬ IndependentlyExtends (pointIndep D M incl) x {y | y ∈ ys} := by
      simpa [hSeq] using hnot
    have hForS : Forces D M incl {y | y ∈ ys} x :=
      Classical.not_not.mp
        ((infra_10_4_omit_to_indep K D hD M incl hM hstrong hcard ys x hI hxcl'.1).mt hnot')
    have hsub : {y | y ∈ ys} ⊆ F := by
      intro z hz
      exact hF'sub (hmax.1 ((hys z).mpr hz))
    exact forces_mono hsub hForS
  have section_of (A : Set M.carrier) (hA : #A ≤ D.lam0) :
      ∃ (N : Model K.τ) (g : Language.Embedding K.τ N.carrier M.carrier),
        K.Mem N ∧ K.Strong g ∧ Model.card N = D.lam0 ∧ ∀ a ∈ A, ∃ n, g n = a :=
    exists_strong_hull_exact_card K D.lam0 hls0 hinf0 M hM hcard A hA
  have finite_bound (F : Set M.carrier) (hFin : F.Finite) (hFP : F ⊆ P) :
      #(cl F) ≤ D.lam0 := by
    let genD : Set M.carrier := Set.range incl ∪ F
    have hgenD : #genD ≤ D.lam0 := by
      have hrange : #(Set.range incl) ≤ D.lam0 := by
        have hmk : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
        exact mk_range_le.trans (le_of_eq hmk)
      have hFcard : #F ≤ D.lam0 := hFin.lt_aleph0.le.trans hinf0
      calc #genD ≤ #(Set.range incl) + #F := mk_union_le _ _
        _ ≤ D.lam0 + D.lam0 := add_le_add hrange hFcard
        _ = D.lam0 := add_eq_self hinf0
    obtain ⟨Dmod, gD, hDmem, hgD, hcardD, hcovD⟩ := section_of genD hgenD
    have hcovIncl : ∀ z0, ∃ d, gD d = incl z0 :=
      fun z0 => hcovD (incl z0) (Set.mem_union_left F (Set.mem_range_self z0))
    let fD := factorEmbedding incl gD hcovIncl
    have hcompD : gD.comp fD = incl := factorEmbedding_comp incl gD hcovIncl
    have in_section {x : M.carrier} (hx : x ∈ cl F) : ∃ d, gD d = x := by
      have hFor := forced_of_closure hx
      let genN : Set M.carrier := Set.range gD ∪ {x}
      have hgenN : #genN ≤ D.lam0 := by
        have hrange : #(Set.range gD) ≤ D.lam0 := by
          have hmk : #Dmod.carrier = D.lam0 := by simpa [Model.card] using hcardD
          exact mk_range_le.trans (le_of_eq hmk)
        have hsing : #({x} : Set M.carrier) ≤ D.lam0 := by
          rw [mk_singleton]
          exact one_le_aleph0.trans hinf0
        calc #genN ≤ #(Set.range gD) + #({x} : Set M.carrier) := mk_union_le _ _
          _ ≤ D.lam0 + D.lam0 := add_le_add hrange hsing
          _ = D.lam0 := add_eq_self hinf0
      obtain ⟨Nx, gN, hNmem, hgN, hcardN, hcovN⟩ := section_of genN hgenN
      have hfacD : ∀ d, ∃ n, gN n = gD d :=
        fun d => hcovN (gD d) (Set.mem_union_left {x} (Set.mem_range_self d))
      let dW := factorEmbedding gD gN hfacD
      have hdW : gN.comp dW = gD := factorEmbedding_comp gD gN hfacD
      have hdWs : K.Strong dW := strong_factorEmbedding gD gN hgD hgN hfacD
      obtain ⟨b, hb⟩ := hcovN x (Set.mem_union_right (Set.range gD) (Set.mem_singleton x))
      have hinclN : ∀ z0, ∃ n, gN n = incl z0 := by
        intro z0
        refine ⟨dW (fD z0), ?_⟩
        have h1 := congrFun (congrArg DFunLike.coe hdW) (fD z0)
        have h2 := congrFun (congrArg DFunLike.coe hcompD) z0
        exact h1.trans h2
      let fN := factorEmbedding incl gN hinclN
      have hfNs : K.Strong fN := strong_factorEmbedding incl gN hstrong hgN hinclN
      have hcompN : gN.comp fN = incl := factorEmbedding_comp incl gN hinclN
      have hface : (Language.Embedding.refl K.τ Nx.carrier).comp fN = dW.comp fD := by
        ext z0
        apply gN.injective
        simp only [Language.Embedding.comp_apply, Language.Embedding.refl_apply]
        have hleft := congrFun (congrArg DFunLike.coe hcompN) z0
        have hmid := congrFun (congrArg DFunLike.coe hdW) (fD z0)
        have hright := congrFun (congrArg DFunLike.coe hcompD) z0
        exact hleft.trans (hmid.trans hright).symm
      have hcovF : ∀ a ∈ F, ∃ c, gN c = a := by
        intro a ha
        obtain ⟨d, hd⟩ := hcovD a (Set.mem_union_right (Set.range incl) ha)
        exact hfacD d |>.imp fun _ hn => hn.trans hd
      have hhit : ∀ a ∈ F, ∀ c, gN c = a → ∃ d, dW d = c := by
        intro a ha c hc
        obtain ⟨d, hd⟩ := hcovD a (Set.mem_union_right (Set.range incl) ha)
        have hgd := congrFun (congrArg DFunLike.coe hdW) d
        simp only [Language.Embedding.comp_apply] at hgd
        exact ⟨d, gN.injective (hgd.trans (hd.trans hc.symm))⟩
      obtain ⟨d, hd⟩ := hFor Nx gN fN b hNmem hgN hfNs hcardN hcompN hb hcovF Nx
        (Language.Embedding.refl K.τ Nx.carrier) Dmod fD dW hNmem hDmem
        (K.strong_refl _ hNmem) hdWs hcardN hcardD hface hhit
      exact ⟨d, by
        have happ := congrFun (congrArg DFunLike.coe hdW) d
        simp only [Language.Embedding.comp_apply] at happ
        rw [hd] at happ
        exact (hb.symm.trans happ).symm⟩
    let φ : cl F → Dmod.carrier := fun z => Classical.choose (in_section z.2)
    have hinj : Injective φ := by
      intro z1 z2 hφ
      apply Subtype.ext
      have h1 := Classical.choose_spec (in_section z1.2)
      have h2 := Classical.choose_spec (in_section z2.2)
      rw [← h1, ← h2]
      exact congrArg (⇑gD) hφ
    have hmk : #Dmod.carrier = D.lam0 := by simpa [Model.card] using hcardD
    exact (mk_le_of_injective hinj).trans (le_of_eq hmk)
  refine ⟨finite_bound, ?_⟩
  intro F hFP
  by_cases hFin : F.Finite
  · exact (finite_bound F hFin hFP).trans (le_add_left le_rfl)
  · let S := {z // z ∈ F}
    have hInf : F.Infinite := hFin
    haveI : Infinite S := by
      rw [Set.infinite_coe_iff]
      exact hInf
    have hSinf : ℵ₀ ≤ #S := aleph0_le_mk S
    let fam (t : Finset S) : Set M.carrier := cl (Subtype.val '' (t : Set S))
    have hsub : cl F ⊆ ⋃ t : Finset S, fam t := by
      intro x hx
      have hx' : InPointSet D M incl x ∧ InClosure (pointIndep D M incl) F x := by
        simpa [cl, pointClosure] using hx
      obtain ⟨G, hGF, hGfin, hG⟩ := hx'.2
      haveI : Fintype G := hGfin.fintype
      let t : Finset S := (Finset.univ : Finset G).map
        ⟨fun z => ⟨z.1, hGF z.2⟩, fun a b h => by
          apply Subtype.ext
          simpa using congrArg (fun s : S => (s : M.carrier)) h⟩
      have himage : Subtype.val '' (t : Set S) = G := by
        ext z
        constructor
        · rintro ⟨s, hs, rfl⟩
          obtain ⟨g, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hs)
          exact g.2
        · intro hz
          let g : G := ⟨z, hz⟩
          refine ⟨⟨z, hGF hz⟩, ?_, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨g, Finset.mem_univ g, rfl⟩)
      have hxG : x ∈ cl G := by
        have hcl : InClosure (pointIndep D M incl) G x := ⟨G, subset_rfl, hGfin, hG⟩
        simpa [cl, pointClosure] using And.intro hx'.1 hcl
      have hxfam : x ∈ fam t := by simpa [fam, himage] using hxG
      exact Set.mem_iUnion.mpr ⟨t, hxfam⟩
    have hfam (t : Finset S) : #(fam t) ≤ D.lam0 := by
      have hFin' : (Subtype.val '' (t : Set S)).Finite := (t : Set S).toFinite.image _
      have hsubP : Subtype.val '' (t : Set S) ⊆ P := by
        intro z hz
        obtain ⟨s, -, rfl⟩ := hz
        exact hFP s.2
      exact finite_bound _ hFin' hsubP
    have hcover : #(⋃ t, fam t) ≤ #S * D.lam0 := by
      have hsum : #(⋃ t, fam t) ≤ sum fun t : Finset S => #(fam t) := mk_iUnion_le_sum_mk
      have hleSum : (sum fun t : Finset S => #(fam t)) ≤ sum fun _ : Finset S => D.lam0 :=
        sum_le_sum (fun t => #(fam t)) (fun _ => D.lam0) fun t => hfam t
      have hconst : sum (fun _ : Finset S => D.lam0) = #(Finset S) * D.lam0 := sum_const' _ _
      have hcard : #(Finset S) = #S := mk_finset_of_infinite S
      exact (hsum.trans hleSum).trans (le_of_eq (hconst.trans (by rw [hcard])))
    have hunion : #(cl F) ≤ #S * D.lam0 :=
      (mk_le_mk_of_subset hsub).trans hcover
    have hmul : #S * D.lam0 = max #S D.lam0 := mul_eq_max hSinf hinf0
    have hmax : max #S D.lam0 ≤ #S + D.lam0 := by
      refine max_le ?_ ?_
      · exact le_add_right le_rfl
      · exact le_add_left le_rfl
    have hFS : #S = #F := rfl
    exact (hunion.trans (le_of_eq hmul)).trans (hmax.trans_eq (by rw [hFS]))

end
end AEC
end

/-! ### From infra_10_5_indep_subset -/
section
/-!
A subset of an independent set of points is independent.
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

private theorem map_filter_pull {α β : Type u} (e : α → β)
    (p : β → Prop) [DecidablePred p] (l : List β) (h : ∀ a ∈ l, ∃ c, e c = a) :
    ((pullList e l h).filter (fun b => p (e b))).map e = l.filter p := by
  induction l with
  | nil => simp [pullList]
  | cons a as ih =>
    have ha : a ∈ a :: as := by simp
    simp only [pullList]
    have hspec := Classical.choose_spec (h a ha)
    have htail := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    simp only [List.map_cons, List.filter_cons]
    by_cases hp : p a
    · simp [hp, hspec, htail]
    · simp [hp, hspec, htail]

theorem infra_10_5_indep_subset (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : lsNumber K ≤ D.lam0)
    {A B : Set M.carrier} (hAB : A ⊆ B) (hB : pointIndep D M incl B) :
    pointIndep D M incl A := by
  classical
  obtain ⟨ys, hI, hys⟩ := hB
  let zs := ys.filter (fun z => z ∈ A)
  have hsubl : zs.Sublist ys := by simpa [zs] using List.filter_sublist ys (fun z => z ∈ A)
  have hinf : ℵ₀ ≤ D.lam0 := (hasLSTBound_lsNumber K).1.trans hls0
  refine ⟨zs, ?_, ?_⟩
  · refine ⟨hI.nodup.sublist hsubl, ?_, ?_⟩
    · intro a ha
      exact hI.inP a (List.Sublist.subset hsubl ha)
    · intro N f g ws hN hf hg hcardN hcomp hmap
      let covered : Set M.carrier := Set.range g ∪ {z | z ∈ ys}
      have hrange : #(Set.range (⇑g)) ≤ D.lam0 := by
        calc
          #(Set.range (⇑g)) ≤ #(N.carrier) := Cardinal.mk_range_le
          _ = Model.card N := by simp [Model.card]
          _ = D.lam0 := hcardN
      have hyscard : #({z : M.carrier | z ∈ ys} : Set _) ≤ ℵ₀ :=
        le_of_lt (Set.Finite.lt_aleph0 (List.finite_toSet ys))
      have hcovle : #covered ≤ D.lam0 := by
        refine (Cardinal.mk_union_le _ _).trans ?_
        exact Cardinal.add_le_of_le hinf hrange (hyscard.trans hinf)
      obtain ⟨H, e, hHmem, he, hcardH, hcover⟩ :=
        exists_strong_hull_exact_card K D.lam0 hls0 hinf M hM hcard covered hcovle
      have himg : ∀ a, ∃ b, e b = g a := fun a => hcover (g a) (Or.inl ⟨a, rfl⟩)
      let g' := factorEmbedding (L := K.τ) g e himg
      have hfac : e.comp g' = g := factorEmbedding_comp (L := K.τ) g e himg
      have hg' : K.Strong g' := K.coherence g' g e hg he hfac
      have hfH : K.Strong (g'.comp f) := K.strong_trans f g' hf hg'
      have hface : e.comp (g'.comp f) = incl := by
        ext a
        change (e.comp g') (f a) = incl a
        rw [hfac]
        exact congrFun (congrArg DFunLike.coe hcomp) a
      have hcovys : ∀ a ∈ ys, ∃ b, e b = a := fun a ha => hcover a (Or.inr ha)
      let ysH := pullList (⇑e) ys hcovys
      have hysH : ysH.map e = ys := pullList_map (⇑e) ys hcovys
      have hprodH : D.productCopies H (g'.comp f) ysH :=
        hI.product H (g'.comp f) e ysH hHmem hfH he hcardH hface hysH
      let zsH := ysH.filter (fun b => e b ∈ A)
      have hsubH : zsH.Sublist ysH := by
        simpa [zsH] using List.filter_sublist ysH (fun b => e b ∈ A)
      have hprodZH : D.productCopies H (g'.comp f) zsH :=
        hD.sublist H (g'.comp f) zsH ysH hsubH hprodH
      have hzsH : zsH.map e = zs := by
        simpa [zsH, zs] using map_filter_pull (⇑e) (fun a => a ∈ A) ys hcovys
      have hws : ws.map g' = zsH := by
        apply List.map_injective_iff.mpr e.injective
        calc
          (ws.map g').map e = ws.map (e.comp g') := by simp [List.map_map, Function.comp]
          _ = ws.map g := by simp [hfac]
          _ = zs := hmap
          _ = zsH.map e := hzsH.symm
      exact (hD.map_strong N H f g' ws hN hHmem hf hg').mpr (by simpa [hws] using hprodZH)
  · intro w
    constructor
    · intro hw
      exact List.mem_filter.mpr ⟨(hys w).mp (hAB hw), by simpa using hw⟩
    · intro hw
      exact decide_eq_true_eq.mp (List.mem_filter.mp hw).2

end
end AEC
end

/-! ### From infra_10_5_omit_union -/
section
/-!
- result: Theorem 10.5 (The geometry of the minimal type)
- source: source/openai-tex/build/sections/10-geometry.tex:184-194
- step: If x independently extends S, the avoiding dominated model from Lemma 10.4 can be adjoined while retaining F, x.
- excerpt: Proof. Choose a maximal independent subset S of a finite F. Every y ∈ F \S fails to independently extend S, so Lemma 10.4 says that every model containing S in the actual configuration must contain all of F. A point that fails to independently extend S is therefore forced by F. If x independently extends S, the avoiding dominated model from Lemma 10.4 can be adjoined while retaining F, x. It contains F by the preceding observation and omits x. Thus F does not force x. This proves the first assertion and its independence of the choice of S.

Proof (aec.tex 4022, Lemma 10.4 converse, and 4040). Put `S`, the points `G` forced by `S`, and
`x` in one section `N` of size `λ₀` (`infra_10_4_section`); there `S, x` is a product
(`infra_10_4_pair_product`). By the construction of the product `tp(S/M₀) ⊗ p₀`
(`ProductAxioms.tower`, Proposition 6.12) some amalgam `W` of `N` contains a model `B ≥ M₀` of
size `λ₀` with the copy of `S` but not the copy of `x` ("a coupling witnessing that S does not
force x", 4024). `B` contains the copies of `G`, because `S` forces them ("It contains F by the
preceding observation and omits x", 4040). So `G ∪ S` does not force `x`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_5_omit_union (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : lsNumber K ≤ D.lam0)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hx : InPointSet D M incl x)
    (hindep : IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs})
    (G : Set M.carrier) (hG : G.Finite) (hGP : G ⊆ {z | InPointSet D M incl z})
    (hxG : x ∉ G) (hfor : ∀ y ∈ G, Forces D M incl {y | y ∈ xs} y) :
    ¬ Forces D M incl (G ∪ {y | y ∈ xs}) x := by
  intro hFor
  obtain ⟨N, g, f0, b, hN, hg, hf0, hcardN, hcomp, hb, hcov⟩ :=
    infra_10_4_section K D M incl hM hstrong hcard hls0 (G ∪ {y | y ∈ xs})
      (hG.union (List.finite_toSet xs)) x
  obtain ⟨ys, hys, hprod⟩ := infra_10_4_pair_product K D hD M incl xs x hI hindep N g f0 b hN hg
    hf0 hcardN hcomp hb (fun a ha => hcov a (Or.inr ha))
  obtain ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hcardW, hcardB, hface, hS, hout⟩ :=
    hD.tower N f0 ys b hN hf0 hcardN hprod
  -- `B` contains the copy of `S`
  have hSB : ∀ a ∈ {y | y ∈ xs}, ∀ c, g c = a → ∃ d, dW d = h c := by
    intro a ha c hc
    have hmem : a ∈ ys.map g := by rw [hys]; exact ha
    obtain ⟨c', hc', hgc'⟩ := List.mem_map.mp hmem
    have : c' = c := g.injective (hgc'.trans hc.symm)
    subst this
    exact hS c' hc'
  -- ... hence of `G`, forced by `S`
  have hGB : ∀ a ∈ G, ∀ c, g c = a → ∃ d, dW d = h c := by
    intro a ha c hc
    exact hfor a ha N g f0 c hN hg hf0 hcardN hcomp hc (fun a' ha' => hcov a' (Or.inr ha'))
      W h B d0 dW hW hB hh hdW hcardW hcardB hface hSB
  obtain ⟨d, hd⟩ := hFor N g f0 b hN hg hf0 hcardN hcomp hb hcov W h B d0 dW hW hB hh hdW
    hcardW hcardB hface (fun a ha c hc => ha.elim (fun haG => hGB a haG c hc)
      (fun haS => hSB a haS c hc))
  exact hout d hd

end
end AEC
end

/-! ### From infra_10_5_pregeom_ext -/
section
/-!
Extensivity for `cl_M`: every `F ⊆ P(M)` satisfies `F ⊆ cl_M(F)`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

private theorem finiteIndependent_singleton_pregeom_ext {K : AbstractElementaryClass.{u}} (D : MinimalTypeData K)
    (hD : D.ProductAxioms) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (hM : K.Mem M)
    {x : M.carrier} (hx : InPointSet D M incl x) : FiniteIndependent D M incl [x] := by
  refine ⟨List.nodup_singleton x, fun a ha => by simp at ha; simpa [ha] using hx, ?_⟩
  intro N f g ys hN hf hg _ hcomp hys
  have hlen : ys.length = 1 := by simpa using congrArg List.length hys
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hb : g b = x := by simpa using hys
  obtain ⟨N0, f0, g0, b0, hN0, hf0, hg0, _, hcomp0, hb0, hr0⟩ := hx
  have hreal : D.realizes M incl x := by
    have hiff := hD.map_strong N0 M f0 g0 [b0] hN0 hM hf0 hg0
    have hleft : D.productCopies N0 f0 [b0] := (D.singleton N0 f0 b0).mpr hr0
    have hright : D.productCopies M (g0.comp f0) [g0 b0] := hiff.mp hleft
    simpa [hcomp0, hb0, D.singleton] using hright
  have hiff := hD.map_strong N M f g [b] hN hM hf hg
  have hright : D.productCopies M (g.comp f) [g b] := by
    simpa [hcomp, hb, D.singleton] using hreal
  exact hiff.mpr hright

theorem infra_10_5_pregeom_ext (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M) :
    ∀ F : Set M.carrier, F ⊆ {x | InPointSet D M incl x} → F ⊆ pointClosure D M incl F := by
  intro F hFP x hxF
  have hxP : InPointSet D M incl x := hFP hxF
  have hI : FiniteIndependent D M incl [x] :=
    finiteIndependent_singleton_pregeom_ext D hD M incl hM hxP
  have hS : pointIndep D M incl ({x} : Set M.carrier) :=
    ⟨[x], hI, fun z => by simp [List.mem_singleton, Set.mem_singleton_iff]⟩
  have hnot : ¬ IndependentlyExtends (pointIndep D M incl) x ({x} : Set M.carrier) := by
    intro hext
    exact hext.1 (Set.mem_singleton x)
  have hmax : MaximallyIndependent (pointIndep D M incl) ({x} : Set M.carrier) {x} := by
    refine ⟨subset_rfl, hS, ?_⟩
    intro y hy hext
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    exact hext.1 (hyx ▸ Set.mem_singleton x)
  have hcl : InClosure (pointIndep D M incl) F x :=
    ⟨{x}, Set.singleton_subset_iff.mpr hxF, Set.finite_singleton x, ⟨{x}, hmax, hnot⟩⟩
  simpa [pointClosure] using And.intro hxP hcl

end
end AEC
end

/-! ### From infra_10_5_pres -/
section
/-!
Strong embeddings over `M₀` preserve and reflect finite closure, because they preserve and
reflect finite independence.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal



theorem realizes_of_point {K : AbstractElementaryClass.{u}} (D : MinimalTypeData K)
    (hD : D.ProductAxioms) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (hM : K.Mem M)
    {x : M.carrier} (hx : InPointSet D M incl x) : D.realizes M incl x := by
  obtain ⟨N0, f0, g0, b0, hN0, hf0, hg0, _, hcomp0, hb0, hr0⟩ := hx
  have hiff := hD.map_strong N0 M f0 g0 [b0] hN0 hM hf0 hg0
  have hleft : D.productCopies N0 f0 [b0] := (D.singleton N0 f0 b0).mpr hr0
  have hright : D.productCopies M (g0.comp f0) [g0 b0] := hiff.mp hleft
  simpa [hcomp0, hb0, D.singleton] using hright

theorem point_of_image (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms)
    (M M' : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
    (f : Language.Embedding K.τ M.carrier M'.carrier)
    (hM : K.Mem M) (hM' : K.Mem M') (hstrong : K.Strong incl) (hf : K.Strong f)
    (hcomp : f.comp incl = incl') (hcard : D.lam0 ≤ Model.card M) (hls0 : lsNumber K ≤ D.lam0)
    {a : M.carrier} (ha : InPointSet D M' incl' (f a)) : InPointSet D M incl a := by
  classical
  have hreal : D.realizes M' incl' (f a) := realizes_of_point D hD M' incl' hM' ha
  have hinf : ℵ₀ ≤ D.lam0 := (hasLSTBound_lsNumber K).1.trans hls0
  let covered : Set M.carrier := Set.range (⇑incl) ∪ {a}
  have hrange : #(Set.range (⇑incl)) ≤ D.lam0 := by
    calc
      #(Set.range (⇑incl)) ≤ #(D.M0.carrier) := Cardinal.mk_range_le
      _ = Model.card D.M0 := by simp [Model.card]
      _ = D.lam0 := D.card_eq
  have hcovle : #covered ≤ D.lam0 := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    refine Cardinal.add_le_of_le hinf hrange ?_
    exact (le_of_lt (Set.Finite.lt_aleph0 (Set.finite_singleton a))).trans hinf
  obtain ⟨H, i, hH, hi, hcardH, hcover⟩ :=
    exists_strong_hull_exact_card K D.lam0 hls0 hinf M hM hcard covered hcovle
  have himg : ∀ d, ∃ b, i b = incl d := fun d => hcover (incl d) (Or.inl ⟨d, rfl⟩)
  let fH := factorEmbedding (L := K.τ) incl i himg
  have hfHcomp : i.comp fH = incl := factorEmbedding_comp (L := K.τ) incl i himg
  have hfH : K.Strong fH := K.coherence fH incl i hstrong hi hfHcomp
  obtain ⟨b, hb⟩ := hcover a (Or.inr rfl)
  have hiffH := hD.map_strong H M fH i [b] hH hM hfH hi
  have hiffM := hD.map_strong M M' incl f [a] hM hM' hstrong hf
  have hprodM : D.productCopies M incl [a] := by
    have hprod' : D.productCopies M' (f.comp incl) [f a] := by
      simpa [hcomp, D.singleton] using hreal
    exact hiffM.mpr hprod'
  have hprodH : D.productCopies H fH [b] :=
    hiffH.mpr (by simpa [hfHcomp, hb, D.singleton] using hprodM)
  exact ⟨H, fH, i, b, hH, hfH, hi, hcardH, hfHcomp, hb,
    (D.singleton H fH b).mp (by simpa [D.singleton] using hprodH)⟩

private theorem indep_reflect (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms)
    (M M' : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
    (f : Language.Embedding K.τ M.carrier M'.carrier)
    (hM : K.Mem M) (hM' : K.Mem M') (hf : K.Strong f) (hcomp : f.comp incl = incl')
    (F : List M.carrier) (hpts : ∀ a ∈ F, InPointSet D M incl a)
    (hI : FiniteIndependent D M' incl' (F.map f)) : FiniteIndependent D M incl F := by
  refine ⟨(List.nodup_map_iff f.injective).mp hI.nodup, hpts, ?_⟩
  intro N f0 g ys hN hf0 hg hcardN hface hmap
  have hg' : K.Strong (f.comp g) := K.strong_trans g f hg hf
  have hface' : (f.comp g).comp f0 = incl' := by
    rw [show (f.comp g).comp f0 = f.comp (g.comp f0) from rfl, hface, hcomp]
  have hmap' : ys.map (f.comp g) = F.map f := by
    calc
      ys.map (f.comp g) = (ys.map g).map f := by simp [List.map_map, Function.comp]
      _ = F.map f := by simp [hmap]
  exact hI.product N f0 (f.comp g) ys hN hf0 hg' hcardN hface' hmap'

theorem point_image (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms)
    (M M' : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
    (f : Language.Embedding K.τ M.carrier M'.carrier)
    (hM : K.Mem M) (hM' : K.Mem M') (hstrong : K.Strong incl) (hf : K.Strong f)
    (hcomp : f.comp incl = incl')
    {a : M.carrier} (ha : InPointSet D M incl a) : InPointSet D M' incl' (f a) := by
  obtain ⟨N0, f0, g0, b0, hN0, hf0, hg0, hcard0, hcomp0, hb0, hr0⟩ := ha
  refine ⟨N0, f0, f.comp g0, b0, hN0, hf0, K.strong_trans g0 f hg0 hf, hcard0, ?_, ?_, hr0⟩
  · rw [show (f.comp g0).comp f0 = f.comp (g0.comp f0) from rfl, hcomp0, hcomp]
  · simp [hb0]

theorem pointIndep_map_iff (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms)
    (M M' : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
    (f : Language.Embedding K.τ M.carrier M'.carrier)
    (hM : K.Mem M) (hM' : K.Mem M') (hstrong : K.Strong incl) (hf : K.Strong f)
    (hcomp : f.comp incl = incl') (hcard : D.lam0 ≤ Model.card M) (hls0 : lsNumber K ≤ D.lam0)
    (S : Set M.carrier) :
    pointIndep D M incl S ↔ pointIndep D M' incl' (f '' S) := by
  classical
  constructor
  · intro hS
    obtain ⟨ys, hI, hys⟩ := hS
    refine ⟨ys.map f, ?_, ?_⟩
    · simpa [hcomp] using
        infra_10_7_image K D hD M M' incl f hM hM' hstrong hf hcard hls0 ys hI
    · intro z
      constructor
      · intro hz
        obtain ⟨a, ha, rfl⟩ := hz
        exact List.mem_map.mpr ⟨a, (hys a).mp ha, rfl⟩
      · intro hz
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
        exact ⟨a, (hys a).mpr ha, rfl⟩
  · intro hImg
    obtain ⟨zs, hI, hzs⟩ := hImg
    have hpre : ∀ z ∈ zs, ∃ a, f a = z := by
      intro z hz
      have hzS : z ∈ f '' S := (hzs z).mpr hz
      obtain ⟨a, _, rfl⟩ := hzS
      exact ⟨a, rfl⟩
    let ys := pullList (⇑f) zs hpre
    have hys : ys.map f = zs := pullList_map (⇑f) zs hpre
    have hpts : ∀ a ∈ ys, InPointSet D M incl a := by
      intro a ha
      have hfa : f a ∈ zs := by
        have : f a ∈ ys.map f := List.mem_map.mpr ⟨a, ha, rfl⟩
        simpa [hys] using this
      exact point_of_image K D hD M M' incl incl' f hM hM' hstrong hf hcomp hcard hls0
        (hI.inP (f a) hfa)
    have hIy : FiniteIndependent D M incl ys :=
      indep_reflect K D hD M M' incl incl' f hM hM' hf hcomp ys hpts (by simpa [hys] using hI)
    have hset : ∀ z, z ∈ S ↔ z ∈ ys := by
      intro z
      constructor
      · intro hz
        have hfz : f z ∈ zs := (hzs (f z)).mp ⟨z, hz, rfl⟩
        have hfz' : f z ∈ ys.map f := by simpa [hys] using hfz
        obtain ⟨a, ha, hfa⟩ := List.mem_map.mp hfz'
        exact f.injective hfa ▸ ha
      · intro hz
        have hfz : f z ∈ zs := by
          have : f z ∈ ys.map f := List.mem_map.mpr ⟨z, hz, rfl⟩
          simpa [hys] using this
        obtain ⟨a, ha, hfa⟩ := (hzs (f z)).mpr hfz
        exact f.injective hfa ▸ ha
    refine ⟨ys, hIy, ?_⟩
    intro z
    exact hset z

private theorem inclosure_reflect {α β : Type u} (f : α → β) (hf : Function.Injective f)
    {indepA : Set α → Prop} {indepB : Set β → Prop}
    (hpres : ∀ S : Set α, indepA S ↔ indepB (f '' S)) {F : Set α} {x : α}
    (hx : InClosure indepB (f '' F) (f x)) : InClosure indepA F x := by
  obtain ⟨G, hGF, hGfin, hG⟩ := hx
  let F0 : Set α := {a | a ∈ F ∧ f a ∈ G}
  have hGF0 : G = f '' F0 := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, haF, rfl⟩ := hGF hz
      exact ⟨a, ⟨haF, hz⟩, rfl⟩
    · intro hz
      obtain ⟨a, ha, rfl⟩ := hz
      exact ha.2
  have hF0fin : F0.Finite :=
    Set.Finite.of_finite_image (by simpa [hGF0] using hGfin)
      (Set.injOn_of_injective hf)
  obtain ⟨T, hT, hnot⟩ := hG
  let S0 : Set α := {a | a ∈ F0 ∧ f a ∈ T}
  have hTS : T = f '' S0 := by
    ext z
    constructor
    · intro hz
      have hzG : z ∈ G := hT.1 hz
      obtain ⟨a, ha, rfl⟩ := ((Set.ext_iff.mp hGF0) z).mp hzG
      exact ⟨a, ⟨ha, hz⟩, rfl⟩
    · intro hz
      obtain ⟨a, ha, rfl⟩ := hz
      exact ha.2
  have hmax : MaximallyIndependent indepA F0 S0 := by
    have hmax' : MaximallyIndependent indepB (f '' F0) (f '' S0) := by
      simpa [hGF0, hTS] using hT
    exact (MaximallyIndependent.image f hf hpres).mpr hmax'
  have hnot' : ¬ IndependentlyExtends indepA x S0 := by
    have hnotImg : ¬ IndependentlyExtends indepB (f x) (f '' S0) := by
      simpa [hTS] using hnot
    exact (IndependentlyExtends.image f hf hpres).not.mpr hnotImg
  exact ⟨F0, fun a ha => ha.1, hF0fin, ⟨S0, hmax, hnot'⟩⟩

theorem infra_10_5_pres (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : lsNumber K ≤ D.lam0) :
    ∀ (M' : Model K.τ) (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
        (f : Language.Embedding K.τ M.carrier M'.carrier),
        K.Mem M' → K.Strong incl' → K.Strong f → f.comp incl = incl' →
        ∀ F : Set M.carrier, F.Finite → F ⊆ {x | InPointSet D M incl x} →
          ∀ x, x ∈ {x | InPointSet D M incl x} →
            (x ∈ pointClosure D M incl F ↔ f x ∈ pointClosure D M' incl' (f '' F)) := by
  intro M' incl' f hM' hstrong' hf hcomp F hFin hFP x hx
  have hpres : ∀ S : Set M.carrier,
      pointIndep D M incl S ↔ pointIndep D M' incl' (f '' S) :=
    fun S => pointIndep_map_iff K D hD M M' incl incl' f hM hM' hstrong hf hcomp hcard hls0 S
  constructor
  · intro hxcl
    have hxpair : InPointSet D M incl x ∧ InClosure (pointIndep D M incl) F x := by
      simpa [pointClosure] using hxcl
    refine ?_
    have hx' : InPointSet D M' incl' (f x) :=
      point_image K D hD M M' incl incl' f hM hM' hstrong hf hcomp hxpair.1
    have hcl' : InClosure (pointIndep D M' incl') (f '' F) (f x) :=
      InClosure.image (⇑f) f.injective hpres hxpair.2
    simpa [pointClosure] using And.intro hx' hcl'
  · intro hxcl
    have hxpair : InPointSet D M' incl' (f x) ∧
        InClosure (pointIndep D M' incl') (f '' F) (f x) := by
      simpa [pointClosure] using hxcl
    have hxP : InPointSet D M incl x := by simpa using hx
    have hcl : InClosure (pointIndep D M incl) F x :=
      inclosure_reflect (⇑f) f.injective hpres hxpair.2
    simpa [pointClosure] using And.intro hxP hcl

end
end AEC
end

/-! ### From infra_10_5_forced_retained -/
section
/-!
If `x` independently extends a finite independent list `xs` and every point of a finite
`G ⊆ P(M)` is forced by `xs`, the avoiding model of `xs` can be chosen to retain `G` and
still omit `x`. Thus `G` does not force `x`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem forces_mono {K : AbstractElementaryClass.{u}} (D : MinimalTypeData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    {F G : Set M.carrier} {x : M.carrier} (hFG : F ⊆ G)
    (h : Forces D M incl F x) : Forces D M incl G x := by
  intro N g f0 b hN hg hf0 hcardN hcomp hb hcov W f Dmod d0 dW hW hDm hf hdW hcardW hcardD
    hface hhit
  exact h N g f0 b hN hg hf0 hcardN hcomp hb (fun a ha => hcov a (hFG ha))
    W f Dmod d0 dW hW hDm hf hdW hcardW hcardD hface
    (fun a ha c hc => hhit a (hFG ha) c hc)

theorem infra_10_5_forced_retained (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : lsNumber K ≤ D.lam0)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hx : InPointSet D M incl x)
    (hindep : IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs})
    (G : Set M.carrier) (hG : G.Finite) (hGP : G ⊆ {z | InPointSet D M incl z})
    (hxG : x ∉ G) (hfor : ∀ y ∈ G, Forces D M incl {y | y ∈ xs} y) :
    ¬ Forces D M incl G x := by
  intro hFor
  exact infra_10_5_omit_union K D hD M incl hM hstrong hcard hls0 xs x hI hx hindep G hG hGP hxG hfor
    (forces_mono D M incl Set.subset_union_left hFor)

end
end AEC
end
