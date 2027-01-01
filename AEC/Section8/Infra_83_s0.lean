module

public import AEC.Section8.Lemma83GeneralStages
public import AEC.Section8.OrderColimit83
public import AEC.Section8.ComponentwiseIso
public import AEC.Section8.TiedAlongGeneral
public import AEC.Section8.HullColorsFormula83
public import AEC.Section7.Infra_79s_s1
public import AEC.Section7.GeneralPackage
public import AEC.Section7.Infra_79s_s0_a
public import AEC.Section6.infra_613s_trans
public import AEC.Section8.Lemma83GeneralBundle
public import AEC.Section8.RemoveArity83
public import AEC.Section6.BoundedProducts
public import AEC.Section7.Infra_75s_a
public import AEC.Section8.Infra_82_s0
public import AEC.Section8.MarkedPairScheme
public import AEC.Section6.Infra_67s
public import AEC.Section6.infra_615s_level_iso
public import AEC.Section7.ClosureLevelT
public import AEC.Section8.LSNested83
public import AEC.Section2.FiniteHull
public import AEC.Section8.NestedLists83
public import AEC.Section4.Prop43BAF

@[expose] public section
/-! ### From infra_83_chart_order_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: in an expanded sample the chart orders are linear orders on the chart sorts.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The chart sorts of the evaluation (3346 "sorts for the orders and charts"): kind `0` is the
chart `J`, kind `1` the chart `Z`, kind `2` the `W` part of the chart `J + W`. -/
def SampleLangData83G.InK {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (D : SampleLangData83G W P R) {M : Type u} [D.L.Structure M] (t : Fin 3) (x : M) : Prop :=
  Language.Structure.RelMap (D.isChart t) ![x] ∧
    (t = 2 → ¬ Language.Structure.RelMap (D.isChart 0) ![x])

/-- The chart order of kind `t` (3346 "sorts for the orders"). -/
def SampleLangData83G.LtK {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (D : SampleLangData83G W P R) {M : Type u} [D.L.Structure M] (t : Fin 3) (x y : M) : Prop :=
  Language.Structure.RelMap (D.chartLt t) ![x, y]

/-- A relation read off an order through an injective map is a strict total order. -/
theorem sto_of_chart {M T : Type u} [LinearOrder T] (c : T → M) (hc : Function.Injective c)
    (p : M → Prop) (hp : ∀ x, p x → x ∈ Set.range c) (r : M → M → Prop)
    (hr : ∀ a b, r (c a) (c b) ↔ a < b) :
    IsStrictTotalOrder {x : M // p x} (fun a b => r a.1 b.1) := by
  classical
  let φ : {x : M // p x} → T := fun x => (hp x.1 x.2).choose
  have hφ : ∀ x, c (φ x) = x.1 := fun x => (hp x.1 x.2).choose_spec
  have key : ∀ a b : {x : M // p x}, r a.1 b.1 ↔ φ a < φ b := fun a b => by
    rw [← hr, hφ, hφ]
  have inj : Function.Injective φ := fun a b h => Subtype.ext (by rw [← hφ a, ← hφ b, h])
  exact { trichotomous := fun a b h1 h2 => inj (le_antisymm
            (not_lt.1 fun h => h2 ((key b a).2 h)) (not_lt.1 fun h => h1 ((key a b).2 h)))
          irrefl := fun a h => lt_irrefl _ ((key a a).1 h)
          trans := fun a b d h1 h2 => (key a d).2 (((key a b).1 h1).trans ((key b d).1 h2)) }

/-- English (Lemma 8.3 proof, 3346): "Expand a sample by sorts for the orders and charts". In an
admissible structure (an expanded sample, `SL.expands`) each chart order is a strict linear order
on its chart sort: the chart sorts are the images of `J`, `Z` and `J + W` with their orders
(`SampleLangData83G.Expands`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): first leaf of the evaluation template
(`infra_83_eval_template_general`); the chart orders `J_H, Z_H, W_H` are read off these sorts. -/
theorem infra_83_chart_order_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (SL : SampleLang83G W P R) (M : Type u) [SL.L.Structure M] (hM : SL.Adm M) (t : Fin 3) :
    IsStrictTotalOrder {x : M // SL.InK t x} (fun a b => SL.LtK t a.1 b.1) := by
  obtain ⟨μ, -, Sm, occ, -, -, -, -, -, -, -, ⟨cJ, cZ, cL, iJ, iZ, iL, -, c0, c1, c2, l0, l1, l2, -⟩, -⟩ :=
    SL.expands M hM
  fin_cases t
  · exact sto_of_chart cJ iJ _ (fun x hx => (c0 x).1 hx.1) _ l0
  · exact sto_of_chart cZ iZ _ (fun x hx => (c1 x).1 hx.1) _ l1
  · exact sto_of_chart cL iL _ (fun x hx => (c2 x).1 hx.1) _ l2

end
end AEC
end

/-! ### From infra_83_colMap_functor -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the order maps of the chart colimits are functorial.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

/-- Order embeddings between finite ordinals of the same size are equal. -/
theorem fin_emb_eq83 {a b : ℕ} (hab : a = b) (e1 e2 : Fin a ↪o Fin b) : e1 = e2 := by
  subst hab
  exact DFunLike.coe_injective ((StrictMono.eq_id e1.strictMono).trans
    (StrictMono.eq_id e2.strictMono).symm)

/-- Equal index sets of the same size as `s` receive `ι_s x` along any order cast. -/
theorem iota_cast83 {H : ℕ → Type u} [∀ k, LinearOrder (H k)]
    (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → H k ↪o H l)
    (hid : ∀ k (p : H k), h (idEmb (α := Fin (k + 1))) p = p)
    (hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : H k), h (e.trans f) p = h f (h e p))
    {I J : Type u} [LinearOrder I] [LinearOrder J] {s : OCol83.Idx I} {t1 t2 : OCol83.Idx J}
    (h12 : t1 = t2)
    (hc : t1.1.card = s.1.card) (e1 : Fin (s.1.card.pred + 1) ↪o Fin (t1.1.card.pred + 1))
    (e2 : Fin (s.1.card.pred + 1) ↪o Fin (t2.1.card.pred + 1)) (x : H s.1.card.pred) :
    OCol83.iota (OCol83.phiH h J) (OCol83.phiH_comp h hcomp J) (OCol83.phiH_id h hid J) t1 (h e1 x) =
      OCol83.iota (OCol83.phiH h J) (OCol83.phiH_comp h hcomp J) (OCol83.phiH_id h hid J) t2 (h e2 x) := by
  subst h12
  rw [fin_emb_eq83 (by rw [hc]) e1 e2]

/-- English (Lemma 8.3, 3339): "a fixed set-sized finitary term template F^b" (a template is
functorial in order embeddings, Definition 5.2). The order maps `OCol83.colMap` of the chart colimit
over the nonempty finite subsets send the identity to the identity and compose.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(`onOrder_id`/`onOrder_comp` of `F^b`); model-independent, about the shared `OCol83`. -/
theorem infra_83_colMap_functor {H : ℕ → Type u} [∀ k, LinearOrder (H k)]
    (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → H k ↪o H l)
    (hid : ∀ k (p : H k), h (idEmb (α := Fin (k + 1))) p = p)
    (hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
      (p : H k), h (e.trans f) p = h f (h e p)) :
    (∀ (I : Type u) [LinearOrder I],
      OCol83.colMap h hid hcomp (OrderIso.refl I).toOrderEmbedding =
        (OrderIso.refl _).toOrderEmbedding) ∧
    (∀ (I I' I'' : Type u) [LinearOrder I] [LinearOrder I'] [LinearOrder I'']
      (f : I ↪o I') (g : I' ↪o I''),
      OCol83.colMap h hid hcomp (f.trans g) =
        (OCol83.colMap h hid hcomp f).trans (OCol83.colMap h hid hcomp g)) := by
  refine ⟨fun I _ => ?_, fun I I' I'' _ _ _ f g => ?_⟩
  · refine DFunLike.ext _ _ fun j => ?_
    obtain ⟨s, x, rfl⟩ := OCol83.iota_surj _ _ (OCol83.phiH_id h hid I) j
    rw [OCol83.colMap_iota]
    conv_rhs => rw [← hid _ x]
    exact iota_cast83 h hid hcomp (s := s) (Subtype.ext (by ext a; simp [imageIndex]))
      (imageIndex_card (OrderIso.refl I).toOrderEmbedding s) _ _ x
  · refine DFunLike.ext _ _ fun j => ?_
    obtain ⟨s, x, rfl⟩ := OCol83.iota_surj _ _ (OCol83.phiH_id h hid I) j
    rw [RelEmbedding.trans_apply, OCol83.colMap_iota, OCol83.colMap_iota, OCol83.colMap_iota,
      ← hcomp]
    exact iota_cast83 h hid hcomp (s := s) (imageIndex_trans f g s)
      (imageIndex_card (f.trans g) s) _ _ x

end
end AEC
end

/-! ### From infra_83_eval_colours_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Evaluate the extracted term data on H: the homogeneous colours on H.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A finite set of size at most `#α` maps strictly increasingly into `α`. -/
theorem Hull83.exists_strictMonoOn_finset {I α : Type u} [LinearOrder I] [LinearOrder α]
    [Nonempty α] (U : Finset I) (hU : (U.card : Cardinal.{u}) ≤ #α) :
    ∃ φ : I → α, StrictMonoOn φ U := by
  classical
  obtain ⟨p, hp⟩ := Cardinal.le_mk_iff_exists_set.1 hU
  obtain ⟨t, -, ht⟩ := Cardinal.mk_set_eq_nat_iff_finset.1 hp
  refine ⟨fun a => if h : a ∈ U then t.orderEmbOfFin ht ((U.orderIsoOfFin rfl).symm ⟨a, h⟩)
    else Classical.arbitrary α, ?_⟩
  intro a ha b hb hab
  have ha' : a ∈ U := ha
  have hb' : b ∈ U := hb
  simp only [ha', hb', ↓reduceDIte]
  exact (t.orderEmbOfFin ht).strictMono
    ((U.orderIsoOfFin rfl).symm.strictMono (show (⟨a, ha'⟩ : U) < ⟨b, hb'⟩ from hab))

/-- Bundles along a map strictly increasing on a finite set `U` are the bundles of the image. -/
theorem Hull83.bundleOf_comp_strictMonoOn {I α M : Type u} [LinearOrder I] [LinearOrder α]
    {r : ℕ} (base : α → Fin r → M) (φ : I → α) (U : Finset I) (hφ : StrictMonoOn φ U)
    (s : Finset I) (hs : s ⊆ U) {m : ℕ} (h : s.card = m) :
    ∃ h' : (s.image φ).card = m,
      Hull83.bundleOf (fun a => base (φ a)) s h = Hull83.bundleOf base (s.image φ) h' := by
  classical
  have hφs : StrictMonoOn φ s := hφ.mono (Finset.coe_subset.2 hs)
  have h' : (s.image φ).card = m := by rw [Finset.card_image_of_injOn hφs.injOn, h]
  refine ⟨h', ?_⟩
  have hf : (fun i => φ (s.orderEmbOfFin h i)) = (s.image φ).orderEmbOfFin h' := by
    apply Finset.orderEmbOfFin_unique h'
    · intro x
      exact Finset.mem_image_of_mem _ (s.orderEmbOfFin_mem h x)
    · intro x y hxy
      exact hφs (Finset.mem_coe.2 (s.orderEmbOfFin_mem h x))
        (Finset.mem_coe.2 (s.orderEmbOfFin_mem h y)) ((s.orderEmbOfFin h).strictMono hxy)
  funext p
  show base (φ (s.orderEmbOfFin h p.1)) p.2 = base ((s.image φ).orderEmbOfFin h' p.1) p.2
  rw [← hf]

/-- The homogeneous colours realized along one order `I`: an `SL.L`-structure with an
`I`-indexed sequence, injective in each slot, whose increasing bundles have the colours. -/
structure EvalOn83G {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (SL : SampleLang83G W P R) (Hc : Hulls83G SL) (I : Type u) [LinearOrder I] : Type (u + 1) where
  E : Type u
  str : SL.L.Structure E
  sq : I → Fin SL.r → E
  inj : ∀ i, Function.Injective fun a => sq a i
  ev : ∀ (m : ℕ) (hm : 0 < m) (s : Finset I) (h : s.card = m),
    @Hull83.tpCode SL.L E str _ (Hull83.bundleOf sq s h) = Hc.c m hm

/-- **Ehrenfeucht-Mostowski realization of the colours** (aec.tex 3360-3363): the ultraproduct,
over an ultrafilter on the finite subsets of `I` extending the cofinite cones, of actual homogeneous
admissible samples (`Hc.hc`) into which each finite `U ⊆ I` is mapped increasingly. Łoś's theorem
(Mathlib `Ultraproduct.realize_formula_cast`) gives every bundle the colour of the samples. -/
theorem evalOn83G_nonempty {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (SL : SampleLang83G W P R) (Hc : Hulls83G SL) (I : Type u) [LinearOrder I] :
    Nonempty (EvalOn83G SL Hc I) := by
  classical
  have hU : ∀ U : Finset I, ∃ (Sm : Hull83.ColorSample (Hull83.TpColorB SL.L SL.r)) (M : Type u)
      (_ : SL.L.Structure M) (base : Sm.α → Fin SL.r → M) (φ : I → Sm.α),
      (∀ i, Function.Injective fun a => base a i) ∧
      (∀ (m : ℕ) (t : Finset Sm.α) (h : t.card = m),
        Sm.col m t = Hull83.tpCode (Hull83.bundleOf base t h)) ∧
      Hull83.Homog Sm (max U.card 2) Hc.c ∧ StrictMonoOn φ U ∧ Nonempty M := by
    intro U
    obtain ⟨Sm, ⟨M, inst, ⟨hAdm, -⟩, base, hinj, hcol⟩, hκ, hhom⟩ :=
      Hc.hc (max U.card 2) ((max U.card 2 : ℕ) : Cardinal.{u})
    have hne : Nonempty Sm.α := by
      rw [← Cardinal.mk_ne_zero_iff]
      intro h0
      rw [h0] at hκ
      have h1 : max U.card 2 ≤ 0 := by exact_mod_cast hκ
      omega
    obtain ⟨φ, hφ⟩ := Hull83.exists_strictMonoOn_finset U
      (le_trans (by exact_mod_cast le_max_left _ _) hκ)
    have hM : Nonempty M := by
      obtain ⟨μ, -, Sm', occ, -, -, -, -, -, -, -, ⟨cJ, -⟩, -⟩ := SL.expands M hAdm
      exact ⟨cJ (Classical.arbitrary _)⟩
    exact ⟨Sm, M, inst, base, φ, hinj, hcol, hhom, hφ, hM⟩
  choose Sm M inst base φ hinj hcol hhom hφ hne using hU
  let _i : ∀ U, SL.L.Structure (M U) := inst
  have _ne : ∀ U, Nonempty (M U) := hne
  let 𝒰 : Ultrafilter (Finset I) := Ultrafilter.of Filter.atTop
  have hev : ∀ s : Finset I, ∀ᶠ U in (𝒰 : Filter (Finset I)), s ⊆ U := fun s =>
    Ultrafilter.of_le _ (Filter.eventually_ge_atTop s)
  let sq : I → Fin SL.r → (𝒰 : Filter (Finset I)).Product M := fun a j =>
    ((fun U => base U (φ U a) j : ∀ U, M U) : (𝒰 : Filter (Finset I)).Product M)
  refine ⟨⟨(𝒰 : Filter (Finset I)).Product M, inferInstance, sq, ?_, ?_⟩⟩
  · intro j a a' h
    by_contra hne'
    have h2 := (Language.Ultraproduct.realize_formula_cast
      (Language.Term.equal (Language.Term.var 0) (Language.Term.var 1) : SL.L.Formula (Fin 2))
      ![fun U => base U (φ U a) j, fun U => base U (φ U a') j]).1 (by
        simp only [Language.Formula.realize_equal, Language.Term.realize_var]
        exact h)
    obtain ⟨U, hU1, hU2⟩ := (h2.and (hev {a, a'})).exists
    simp only [Language.Formula.realize_equal, Language.Term.realize_var] at hU1
    have h3 := hinj U j hU1
    exact hne' ((hφ U).injOn (Finset.mem_coe.2 (hU2 (by simp)))
      (Finset.mem_coe.2 (hU2 (by simp))) h3)
  · intro m hm s h
    ext ψ
    have key : ∀ᶠ U in (𝒰 : Filter (Finset I)),
        (ψ.Realize (fun p => base U (φ U (s.orderEmbOfFin h p.1)) p.2) ↔ ψ ∈ Hc.c m hm) := by
      filter_upwards [hev s] with U hsU
      obtain ⟨h', heq⟩ := Hull83.bundleOf_comp_strictMonoOn (base U) (φ U) U (hφ U) s hsU h
      have hmU : m ≤ max U.card 2 := by
        rw [← h]; exact le_trans (Finset.card_le_card hsU) (le_max_left _ _)
      rw [← hhom U m hm hmU _ h', hcol U m _ h', ← heq]
      exact Iff.rfl
    show ψ.Realize (fun p => (((fun U => base U (φ U (s.orderEmbOfFin h p.1)) p.2 : ∀ U, M U)) :
      (𝒰 : Filter (Finset I)).Product M)) ↔ ψ ∈ Hc.c m hm
    rw [Language.Ultraproduct.realize_formula_cast]
    constructor
    · intro hr
      by_contra hn
      obtain ⟨U, h1, h2⟩ := (hr.and key).exists
      exact hn (h2.1 h1)
    · intro hψ
      filter_upwards [key] with U hU
      exact hU.2 hψ

/-- English (Lemma 8.3 proof, aec.tex 3360-3363): "The finite-arity extraction used in Theorem 2.6
chooses compatible colors at all finite arities while retaining arbitrarily large homogeneous
samples. ... Let H be a well-order of a sufficiently closed input size λ, and evaluate the extracted
term data on H." The coherent colours of `Hc` are realized along every well-order `H` at a tail of
levels of `R` (Ehrenfeucht-Mostowski: every finite part is realized in an actual homogeneous
sample). REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): first piece of
`infra_83_evaluate_on_H_general`. -/
theorem infra_83_eval_colours_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (SL : SampleLang83G W P R) (Hc : Hulls83G SL) :
    Nonempty (EvalCol83G SL Hc) := by
  classical
  let T : Set Cardinal.{u} :=
    {μ | μ ∈ R ∧ ℵ₀ < μ ∧ SL.L.card < μ ∧ ∀ v, #(SL.fs.Lab v) < μ}
  have hT : Tail W.eligible T := by
    refine ⟨fun μ hμ => hR.1 hμ.1, fun κ => ?_⟩
    let κL : Cardinal.{u} := ⨆ v, #(SL.fs.Lab v)
    have hκL : ∀ v, #(SL.fs.Lab v) ≤ κL := fun v => le_ciSup Cardinal.bddAbove_of_small v
    obtain ⟨μ, hle, hμ⟩ := hR.2.1 (max κ (Order.succ (max ℵ₀ (max SL.L.card κL))))
    have h2 : Order.succ (max ℵ₀ (max SL.L.card κL)) ≤ μ := le_trans (le_max_right _ _) hle
    have h3 : max ℵ₀ (max SL.L.card κL) < μ :=
      lt_of_lt_of_le (Order.lt_succ_of_not_isMax (not_isMax _)) h2
    exact ⟨μ, le_trans (le_max_left _ _) hle, hμ, lt_of_le_of_lt (le_max_left _ _) h3,
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) h3,
      fun v => lt_of_le_of_lt (((hκL v).trans (le_max_right _ _)).trans (le_max_right _ _)) h3⟩
  let e : ∀ (I : Type u) [LinearOrder I], EvalOn83G SL Hc I := fun I _ =>
    Classical.choice (evalOn83G_nonempty SL Hc I)
  exact ⟨{
    T := T
    hT := hT
    hTEligible := by
      refine ⟨fun μ hμ => hR.1 hμ.1, hT.2, ⟨?_⟩⟩
      intro f hf hstrict
      have hsupR : sSup (Set.range f) ∈ R :=
        hR.2.2.sup f (fun n => (hf n).1) hstrict
      have h0le : f 0 ≤ sSup (Set.range f) :=
        le_csSup bddAbove_of_small (Set.mem_range_self 0)
      refine ⟨hsupR, ?_, ?_, ?_⟩
      · exact lt_of_lt_of_le (hf 0).2.1 h0le
      · exact lt_of_lt_of_le (hf 0).2.2.1 h0le
      · intro v
        exact lt_of_lt_of_le ((hf 0).2.2.2 v) h0le
    hTR := fun μ hμ => hμ.1
    hTL := fun μ hμ => hμ.2
    EH := fun I _ _ _ _ => (e I).E
    lstr := fun I _ _ _ _ => (e I).str
    seq := fun I _ _ _ _ => (e I).sq
    seq_inj := fun I _ _ _ _ => (e I).inj
    evaluates := fun I _ _ _ _ => (e I).ev
  }⟩

end
end AEC
end

/-! ### From infra_83_homogeneous_hulls_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Homogeneous finite hulls.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, "Homogeneous finite hulls", 3360): "The finite-arity extraction used
in Theorem 2.6 chooses compatible colors at all finite arities while retaining arbitrarily large
homogeneous samples." REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): restated from a trivially true support stub to a stage of the general `Template83G` (`Lemma83GeneralStages`). -/
theorem infra_83_homogeneous_hulls_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (SL : SampleLang83G W P R) : Nonempty (Hulls83G SL) := by
  -- the model-independent colour extraction (`Hull83.tpB_coherent_colors_demand`), applied to
  -- the arbitrarily large admissible samples under the joint size/saturation demand
  -- REPAIR OF STUB DECOMPOSITION (Dec 9): with the chart-slot formulas, by the formula form
  -- `Hull83.tpB_coherent_colors_formula2_demand` (ordinal-indexed samples)
  obtain ⟨c, hcW, hJ, hcoh, hθ, hρ⟩ :=
    Hull83.tpB_coherent_colors_formula2_demand SL.sat SL.slotθ SL.slotρ SL.large
  exact ⟨⟨c, fun n κ => (hcW n κ).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩, hcoh, hcW, hJ, hθ, hρ⟩⟩

end
end AEC
end

/-! ### From infra_83_isolation_matched_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Bounded horizontal arity: isolation from a matched actual sample tuple (any scheme).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Isolation from a matched sample tuple, at levels of `T`** (proof of Lemma 8.3, "Bounded
horizontal arity", aec.tex 3381-3385): for `A' ≤ Y'` at `ν` and an actual pair `A ≤ U` at
`l ≥ ν` with `toA : A' → A` ("The host-order embedding identifies u with u_* and embeds X_H into
X"), `ν` retractions `r_i : U → A` almost fixing `A`, a tuple `u_* = dU` of `U` identified with
`u = d'` over `A'` whose retraction images lie in `toA[A']` ("The images of u_* under the λ selected
actual retractions belong to the embedded X_H") and whose type over `A` is isolated relative to its
first part ("The actual sample pair is all-dominated"): then `tp(u/A')` is isolated relative to its
first part ("Apply Lemma 7.6 to (7) ... It follows that tp(b, c/X_H) is isolated relative to b").
The any-scheme form of the conclusion of `infra_83_isolation_of_matched_tuple`. -/
def MatchedIsolation83 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (T : Set Cardinal.{u}) : Prop :=
  ∀ ν l (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ∈ T → l ∈ T → ν ≤ l →
  ∀ (A U : W.Object l hl) (A' Y' : W.Object ν hν)
    (toA : SystemArrow K S (W.asSystem hν A') (W.asSystem hl A))
    (htoA : W.permitted (X := A') (Y := A) toA)
    (incl : SystemArrow K S (W.asSystem hl A) (W.asSystem hl U))
    (hincl : W.permitted (X := A) (Y := U) incl)
    (incl' : SystemArrow K S (W.asSystem hν A') (W.asSystem hν Y'))
    (hincl' : W.permitted (X := A') (Y := Y') incl')
    {ι : Type u} (r : ι → SystemArrow K S (W.asSystem hl U) (W.asSystem hl A)),
    (∀ i, W.permitted (X := U) (Y := A) (r i)) → #ι = ν →
    (∀ a : Occurrence K S (W.asSystem hl A),
      Finite {i : ι // (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2}) →
    ∀ {uIdx cIdx : Type u} (d' : uIdx ⊕ cIdx → Occurrence K S (W.asSystem hν Y'))
      (dU : uIdx ⊕ cIdx → Occurrence K S (W.asSystem hl U)),
    #(uIdx ⊕ cIdx) < ν →
    (∀ i s, ∃ y, toA.onVertex (dU s).1 y = (r i).onVertex (dU s).1 (dU s).2) →
    SameGaloisType (asTuple incl' hincl' d') ((asTuple incl hincl dU).restrict toA htoA)
      (Equiv.refl _) (Equiv.refl _) →
    IsRelativelyIsolated (uIdx := uIdx) (cIdx := cIdx) (asTuple incl hincl dU) (Equiv.refl _) →
    IsRelativelyIsolated (uIdx := uIdx) (cIdx := cIdx) (asTuple incl' hincl' d') (Equiv.refl _)

theorem MatchedIsolation83.mono {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {T R : Set Cardinal.{u}} (h : MatchedIsolation83 W T) (hRT : R ⊆ T) :
    MatchedIsolation83 W R :=
  fun ν l hν hl hνR hlR => h ν l hν hl (hRT hνR) (hRT hlR)

/-- **Lemma 6.17 for a short tuple, any scheme** (aec.tex 3383: "Choose a test bound χ < λ above
the costs for the arity of u, and retain a set of κ selected retractions with χ + ℵ₀ < κ < λ. Their
images of u_* form a bounded list in X_H. For each Z ⊆ X with |Z| ≤ χ, all but at most |Z| + ℵ₀ of
these retractions fix Z pointwise. At every other index, diagram preservation identifies the
diagram of its image of u_* with Z with the diagram of u_* with Z. ... That Lemma gives (7). Only
images of the tested tuple have been placed in X_H"): only the images of `d` lie in `toA[A']`, and
the lower type is the restriction of `tp(d/A)` (no arrow of a whole upper object `U'`). The proof
of `general_lemma_6_17_at` with `U' := U`, `toU := id`; the any-scheme port of
`infra_83_tied_from_retractions_tuple`. -/
theorem general_tied_from_retractions_tuple83 {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {T5 : Set Cardinal.{u}} (C : General.LevelClosure W T5) {μ ν : Cardinal.{u}}
    {hμe : μ ∈ W.eligible} {hνe : ν ∈ W.eligible} (hνC : ν ∈ testingClosed C Order.succ)
    (A U : W.Object μ hμe) (A' : W.Object ν hνe)
    (toA : SystemArrow K S (W.asSystem _ A') (W.asSystem _ A))
    (incl : SystemArrow K S (W.asSystem _ A) (W.asSystem _ U)) (hνμ : ν ≤ μ)
    (htoA : W.permitted (X := A') (Y := A) toA) (hincl : W.permitted (X := A) (Y := U) incl)
    {ι : Type u} (r : ι → SystemArrow K S (W.asSystem _ U) (W.asSystem _ A))
    (hι : #ι = ν) (hr : ∀ i, W.permitted (X := U) (Y := A) (r i))
    (halmost : ∀ a : Occurrence K S (W.asSystem _ A),
      Finite {i : ι // (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2})
    {dIdx : Type u} (d : dIdx → Occurrence K S (W.asSystem _ U)) (hd : #dIdx < ν)
    (himg : ∀ i j, ∃ y, toA.onVertex (d j).1 y = (r i).onVertex (d j).1 (d j).2) :
    General.IsTiedFreeMixed toA ((asTuple incl hincl d).restrict toA htoA)
      (asTuple incl hincl d) (Equiv.refl dIdx) := by
  classical
  intro seq β Z Z0 hlong hβτ hβν hmove
  have hν0 := hνC.2.1
  let χ := #β + ℵ₀
  have hχ0 : ℵ₀ ≤ χ := le_add_self
  have hχν : χ < ν := add_lt_of_lt hν0.le hβν hν0
  have hκν := hνC.2.2 χ hχ0 hχν
  obtain ⟨κ, hκ, e, -⟩ := infra_617_pick_subindex hι hκν.le
  let I (k : κ) (j : dIdx) : Occurrence K S (W.asSystem _ A') :=
    ⟨(d j).1, (himg (e k) j).choose⟩
  have hI (k : κ) (j : dIdx) : toA.mapOcc (I k j) = (r (e k)).mapOcc (d j) :=
    congrArg (Sigma.mk (d j).1) (himg (e k) j).choose_spec
  let xs : (seq.κIndex × dIdx) ⊕ (κ × dIdx) → Occurrence K S (W.asSystem _ A') :=
    Sum.elim (fun p => seq.family p.1 p.2) (fun p => I p.1 p.2)
  have hxs : #((seq.κIndex × dIdx) ⊕ (κ × dIdx)) < ν := by
    rw [mk_sum, lift_id, lift_id]
    apply add_lt_of_lt hν0.le seq.concat_bounded
    rw [mk_prod, lift_id, lift_id, hκ]
    exact mul_lt_of_lt hν0.le hκν hd
  obtain ⟨Z1, hrows⟩ := retMoveRows (δ := dIdx) hW C hνC.1 hν0 hνμ toA htoA xs Z hxs hβν
  let p := (asTuple incl hincl d).restrict toA htoA
  let exc (Y : β → Occurrence K S (W.asSystem _ A')) : Set seq.κIndex :=
    {i | ¬ W.DiagramEq (X := U) (Y := A') (typeJoint (p := p) Y) (seqJoint (seq.family i) Y)}
  obtain ⟨i, hi0, hi1⟩ := infra_78_exists_outside_two (exc Z0) (exc Z1) hχ0
    (seq.few_exceptions Z0 hβτ) (seq.few_exceptions Z1 hβτ) ((add_le_add hβτ le_rfl).trans_lt hlong)
  simp only [exc, Set.mem_ofPred_eq, not_not] at hi0 hi1
  have M := hrows ⟨fun j => .inl (i, j), by intro _ _ h; simpa using h⟩
  have lower := W.diagram_trans _ _ _ _ _ _ hi0 (hmove i)
  have lower := W.diagram_trans _ _ _ _ _ _ lower (W.diagram_symm _ _ _ _ M)
  have lower := W.diagram_trans _ _ _ _ _ _ lower (W.diagram_symm _ _ _ _ hi1)
  let bad (Y : β → Occurrence K S (W.asSystem _ A)) : Set κ :=
    ⋃ b, {k | (r (e k)).onVertex (Y b).1 (incl.onVertex (Y b).1 (Y b).2) ≠ (Y b).2}
  have hbad (Y : β → Occurrence K S (W.asSystem _ A)) : #(bad Y) ≤ χ := by
    apply (mk_iUnion_le _).trans
    refine (mul_le_mul' (self_le_add_right _ _) (ciSup_le' fun b => ?_)).trans (mul_eq_self hχ0).le
    apply le_trans _ hχ0
    let F := {k : κ // (r (e k)).onVertex (Y b).1 (incl.onVertex (Y b).1 (Y b).2) ≠ (Y b).2}
    haveI := halmost (Y b)
    haveI : Finite F := Finite.of_injective
      (fun k : F => (⟨e k.1, k.2⟩ : {j : ι // (r j).onVertex (Y b).1
        (incl.onVertex (Y b).1 (Y b).2) ≠ (Y b).2}))
      (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))
    exact (lt_aleph0_of_finite F).le
  obtain ⟨k, hk, hk1⟩ := infra_78_exists_outside_two (bad Z) (bad (toA.mapOcc ∘ Z1))
    hχ0 (hbad _) (hbad _) (hκ ▸ Order.lt_succ χ)
  have fix {Y : β → Occurrence K S (W.asSystem _ A)} (hy : k ∉ bad Y) (b : β) :
      (r (e k)).mapOcc (incl.mapOcc (Y b)) = Y b := by
    apply congrArg (Sigma.mk (Y b).1)
    exact not_not.mp fun h => hy (Set.mem_iUnion.mpr ⟨b, h⟩)
  have hlen : #(dIdx ⊕ β) < ν := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hν0.le hd hβν
  have hlenμ := hlen.trans_le hνμ
  have L := W.diagram_preserved U A (r (e k)) (hr _) (typeJoint (p := p) Z1) hlenμ hlenμ
  have P := W.diagram_preserved A' A toA htoA (seqJoint (I k) Z1) hlen hlenμ
  have E : W.DiagramEq (X := U) (Y := A') (typeJoint (p := p) Z1) (seqJoint (I k) Z1) := by
    have eqPush : (fun j : dIdx ⊕ β => (r (e k)).mapOcc (typeJoint (p := p) Z1 j)) =
        (fun j => toA.mapOcc (seqJoint (I k) Z1 j)) := by
      funext j; cases j with
      | inl j => exact (hI k j).symm
      | inr b => exact fix hk1 b
    exact W.diagram_trans _ _ _ _ _ _ L (W.diagram_symm _ _ _ _ (eqPush.symm ▸ P))
  let q := asTuple incl hincl d
  have R : W.DiagramEq (X := U) (Y := A) (typeJoint (p := q) Z)
      (seqJoint (toA.mapOcc ∘ I k) Z) := by
    have H := W.diagram_preserved U A (r (e k)) (hr _) (typeJoint (p := q) Z) hlenμ hlenμ
    convert H using 1
    funext j; cases j with
    | inl j => exact hI k j
    | inr b => exact (fix hk b).symm
  have N := hrows ⟨fun j => .inr (k, j), by intro _ _ h; simpa using h⟩
  have hanch : typeJoint (p := q) Z = infra_612_anchored (Equiv.refl dIdx) q.incl q.val Z :=
    funext fun j => by cases j <;> rfl
  exact W.diagram_trans _ _ _ _ _ _ lower (W.diagram_trans _ _ _ _ _ _ E
    (W.diagram_trans _ _ _ _ _ _ N (W.diagram_symm _ _ _ _ (hanch ▸ R))))

/-- **Isolation from a matched sample tuple, any scheme** (aec.tex 3381-3385; the any-scheme port
of `infra_83_isolation_of_matched_tuple`): at sufficiently closed levels ("Choose a test bound
χ < λ above the costs for the arity of u, and retain a set of κ selected retractions with
χ + ℵ₀ < κ < λ ... That Lemma gives (7)", Lemma 6.11; "Apply Lemma 7.6 to (7); its fragment bound
is below λ by closure"). REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): third piece
of `infra_83_bounded_arity_isolation_general`; its closed levels are intersected into `R` in
`infra_83_values_general` (3363 "Let H be a well-order of a sufficiently closed input size λ"). -/
theorem infra_83_isolation_matched_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (hpack : IsWorkingPackage W) (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧ MatchedIsolation83 W T := by
  classical
  obtain ⟨C⟩ := general_levelClosure W hpack T5 hT5
  obtain ⟨T6, h6, h76⟩ := infra_79s_mixed_76 W hpack T5 hT5
  have hS : EligibleSubclass T5 (testingClosed C Order.succ) := by
    refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed C hT5.2.2 _⟩
    obtain ⟨μ, hκ, hcl, h0, hgμ⟩ := general_closedTail_under C.P T5 hT5.2.1 hT5.2.2 Order.succ κ
    exact ⟨μ, hκ, hcl, h0, hgμ⟩
  refine ⟨_, hS.inter h6, ?_⟩
  intro ν l hν hl hνT hlT hνl A U A' Y' toA htoA incl hincl incl' hincl' ι r hr hι halm uIdx cIdx
    d' dU hd himg hExt hIso
  have hν0 : ℵ₀ ≤ ν := W.eligible_infinite ν hν
  -- (7): Lemma 6.17 for the tested tuple only (aec.tex 3383)
  have hT0 := general_tied_from_retractions_tuple83 hpack C hνT.1 A U A' toA incl hνl htoA hincl
    r hι hr halm dU hd himg
  -- transport the lower type along tp(u/X_H) = tp(u_*/X) ↾ toA
  have hT := infra_79s_tiedFreeMixed_left_congr toA (q := (asTuple incl hincl dU).restrict toA htoA)
    (q' := asTuple incl' hincl' d') (Equiv.refl _) (Equiv.refl _) hT0 (fun {β} Z hβ => by
      have hsz : #((uIdx ⊕ cIdx) ⊕ β) < ν := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt hν0 hd hβ
      have D := infra_79s_diagramEq_of_sameGalois hExt Z hsz (hsz.trans_le hνl)
      exact infra_613s_diagramEq_of_eq D (by rintro (k | x) <;> rfl) (by rintro (k | x) <;> rfl))
  -- Lemma 7.6, mixed levels (aec.tex 3385)
  exact h76 ν l hνT.2 hlT.2 hν hl hνl toA htoA (asTuple incl' hincl' d')
    (asTuple incl hincl dU) (Equiv.refl _) (Equiv.refl _) rfl rfl hd hExt hT hIso

end
end AEC
end

/-! ### From infra_83_order_arrows -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Order embeddings give the componentwise arrows of Definition 8.1, also between such levels.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Lemma 8.3, second sentence (aec.tex 3339): "Order embeddings give the componentwise arrows of
Definition 8.1, also between such levels." Transport `F^b(f)` along the presentations: componentwise
strong embeddings preserving the specified maps (`Section8Arrows`, 3301), commuting with the
inclusions and carrying the mark (`Lemma83Values`).
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): new stub, clause (2) of
`Lemma83Conclusion` from the values bundle. -/
theorem infra_83_order_arrows {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (F : TermTemplate K S.doubled) (T : Set Cardinal.{u})
    (val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        #I ∈ T → MarkedPair K S W P)
    (eX : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem (val I hI).hμ (val I hI).X).obj v).carrier)
    (eY : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem (val I hI).hμ (val I hI).Y).obj v).carrier)
    (hV : Lemma83Values W P F T val eX eY) :
    ∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
        [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J)
        (hI : #I ∈ T) (hJ : #J ∈ T),
      ∃ arr : MarkedArrow K S W P (val I hI) (val J hJ),
        (∀ v x, arr.onX.onVertex v (eX I hI v x) =
          eX J hJ v ((F.onOrder f).onVertex (Sum.inl v) x)) ∧
        (∀ v x, arr.onY.onVertex v (eY I hI v x) =
          eY J hJ v ((F.onOrder f).onVertex (Sum.inr v) x)) := by
  classical
  intro I J _ _ _ _ _ _ f hI hJ
  obtain ⟨σ, hσ⟩ := hV.2.1 I J f hI hJ
  obtain ⟨⟨gX, hgX, hX⟩, ⟨gY, hgY, hY⟩⟩ := hV.2.2 I J f hI hJ
  refine ⟨⟨gX, gY, hgX, hgY, ?_, σ, ?_⟩, hX, hY⟩
  · -- the pair commutes: `F^b(f)` is a system arrow of the doubled shape, so it commutes
    -- with the inclusion edge `inl v → inr v`, which the presentations carry to `incl`
    refine SystemArrow.ext fun v => ?_
    ext y
    obtain ⟨x, rfl⟩ := (eX I hI v).surjective y
    have hc := DFunLike.congr_fun ((F.onOrder f).comm
      (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl)) x
    simp only [Language.Embedding.comp_apply] at hc
    show gY.onVertex v ((val I hI).incl.onVertex v (eX I hI v x)) =
      (val J hJ).incl.onVertex v (gX.onVertex v (eX I hI v x))
    rw [(hV.1 I hI).2.1, hY, hX, (hV.1 J hJ).2.1, hc]
  · -- the mark goes to the mark (`Lemma83Values`, mark clause)
    intro k
    rw [hσ k]
    refine Sigma.ext rfl (heq_of_eq ?_)
    conv_lhs => rw [← (eY I hI _).apply_symm_apply ((val I hI).b k).2]
    exact hY _ _

end
end AEC
end

/-! ### From infra_83_ra_pullback_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Removing the arity restriction: isolation pulls back.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Isolation pulls back along the union map** (proof of Lemma 8.3, aec.tex 3392-3393): "Every
bounded tuple of its image in V has isolated joint type with the mark. Consequently every bounded
tuple of Y_H, with no arity restriction, has this property. Thus Y_H is all-dominated." An arrow
`h : Y → V` over `X` sending `b` to `b'` carries `tp(b, c/X)` to `tp(b', h c/X)`; isolation
relative to the mark is a property of the type (transitivity at the level, `GaloisTransAt83`),
and the arrow preserves the diagram of the joint with the fragment (Definition 5.2(3)).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the mark is bounded (`hb`), as the mark of
`Y_H` is (finite, `hmarkC`); diagram preservation is stated for bounded lists.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): fifth piece of
`infra_83_remove_arity_general`. -/
theorem infra_83_ra_pullback_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (htr : GaloisTransAt83 W μ hμ) (X Y V : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)) (hf : W.permitted (X := X) (Y := Y) f)
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V)) (hg : W.permitted (X := X) (Y := V) g)
    {bIdx : Type u} (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b' : bIdx → Occurrence K S (W.asSystem hμ V))
    (h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ V)) (hh : W.permitted (X := Y) (Y := V) h)
    (hcomp : SystemArrow.comp f h = g) (hbm : ∀ i, h.mapOcc (b i) = b' i)
    (hb : #bIdx < μ) (hAll : AllDominated g hg bIdx b') : AllDominated f hf bIdx b := by
  classical
  intro cIdx c hc
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hbc : #(bIdx ⊕ cIdx) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hb hc
  let c' : cIdx → Occurrence K S (W.asSystem hμ V) := fun k => h.mapOcc (c k)
  obtain ⟨ι, Z, hι, hiso⟩ := hAll cIdx c' hc
  have hrefl : W.permitted (X := V) (Y := V) (SystemArrow.refl _) :=
    W.structural_iso V V _ (W.isStructIso_refl V)
  have hcommv : ∀ v, (h.onVertex v).comp (f.onVertex v) =
      ((SystemArrow.refl (W.asSystem hμ V)).onVertex v).comp (g.onVertex v) := by
    intro v; rw [← hcomp]; rfl
  -- "Every bounded tuple of its image in V": `tp(b, c/X) = tp(b', h c/X)` through `h`
  have hq2 : SameGaloisType (asTuple f hf (seqJoint b c)) (asTuple g hg (seqJoint b' c'))
      (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨μ, hμ, V, h, SystemArrow.refl _, hh, hrefl, hcommv, ?_⟩
    rintro (i | k)
    · exact hbm i
    · rfl
  have hm2 : SameGaloisType ((asTuple f hf (seqJoint b c)).marginal (Equiv.refl (bIdx ⊕ cIdx)))
      ((asTuple g hg (seqJoint b' c')).marginal (Equiv.refl (bIdx ⊕ cIdx))) (Equiv.refl bIdx)
      (Equiv.refl bIdx) :=
    ⟨μ, hμ, V, h, SystemArrow.refl _, hh, hrefl, hcommv, fun i => hbm i⟩
  refine ⟨ι, Z, hι, fun q' e' hν hmarg hdiag => ?_⟩
  have hαμ : #((bIdx ⊕ cIdx) ⊕ ι) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hbc hι
  have hpres := W.diagram_preserved Y V h hh
    (alignJoint (Equiv.refl _) (typeJoint (p := asTuple f hf (seqJoint b c)) Z)) hαμ hαμ
  have himg : (fun t => (⟨(alignJoint (Equiv.refl _)
        (typeJoint (p := asTuple f hf (seqJoint b c)) Z) t).1,
        h.onVertex _ (alignJoint (Equiv.refl _)
          (typeJoint (p := asTuple f hf (seqJoint b c)) Z) t).2⟩ :
        Occurrence K S (W.asSystem hμ V))) =
      alignJoint (Equiv.refl _) (typeJoint (p := asTuple g hg (seqJoint b' c')) Z) := by
    funext t
    rcases t with ((i | k) | j)
    · exact hbm i
    · rfl
    · show (⟨(Z j).1, h.onVertex _ (f.onVertex _ (Z j).2)⟩ : Occurrence K S (W.asSystem hμ V)) =
        ⟨(Z j).1, g.onVertex _ (Z j).2⟩
      have := DFunLike.congr_fun (hcommv (Z j).1) (Z j).2
      simp only [Language.Embedding.comp_apply] at this
      rw [this]; rfl
  have hpres2 : W.DiagramEq (X := Y) (Y := V)
      (alignJoint (Equiv.refl _) (typeJoint (p := asTuple f hf (seqJoint b c)) Z))
      (alignJoint (Equiv.refl _) (typeJoint (p := asTuple g hg (seqJoint b' c')) Z)) := by
    exact himg ▸ hpres
  have hdiag2 := W.diagram_trans V Y q'.host _ _ _ (W.diagram_symm Y V _ _ hpres2) hdiag
  have hmarg2 := htr X ((asTuple g hg (seqJoint b' c')).marginal (Equiv.refl (bIdx ⊕ cIdx)))
    ((asTuple f hf (seqJoint b c)).marginal (Equiv.refl (bIdx ⊕ cIdx))) (q'.marginal e') (Equiv.refl bIdx) (Equiv.refl bIdx) (Equiv.refl bIdx)
    rfl le_rfl (show (q'.marginal e').ν ≤ μ from hν.le) hb hm2.symm hmarg
  -- isolation of `tp(b', h c/X)` relative to `b'`, then back through `h`
  have hS := hiso q' e' hν hmarg2 hdiag2
  exact htr X (asTuple f hf (seqJoint b c)) (asTuple g hg (seqJoint b' c')) q'
    (Equiv.refl (bIdx ⊕ cIdx)) (Equiv.refl (bIdx ⊕ cIdx)) e' rfl le_rfl hν.le hbc hq2 hS

end
end AEC
end

/-! ### From infra_83_ra_step_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Removing the arity restriction: the recursion along the lists.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The step** (proof of Lemma 8.3, aec.tex 3391): "At each step the whole new list, the
preceding list, and b satisfy the isolation conclusion already proved. The constructive primeness
argument of Proposition 7.5 realizes the new list over the previous assignment and X_H. Its
isolating fragment together with the preceding list is bounded; underlying saturation supplies the
realization. Isolation gives equality of the full types over X_H." Along nested bounded lists `c n`
each isolated relative to `b`, a realization `b'` of `tp(b/X)` in `N` extends to nested
matches `d n` with `tp(b, c n/X) = tp(b', d n/X)` (the recursion of `infra_75s_embed_same`; its
step `infra_75s_es_step` uses all-domination only for the new list).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): third piece of
`infra_83_remove_arity_general`. -/
theorem infra_83_ra_step_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X Y N : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)) (hf : W.permitted (X := X) (Y := Y) f)
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N)) (hg : W.permitted (X := X) (Y := N) g)
    {bIdx : Type u} (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b' : bIdx → Occurrence K S (W.asSystem hμ N)) (hb : #bIdx < μ)
    {α : ℕ → Type u} (c : ∀ n, α n → Occurrence K S (W.asSystem hμ Y)) (e : ∀ n, α n → α (n + 1))
    (hcard : ∀ n, #(α n) < μ) (hce : ∀ n i, c (n + 1) (e n i) = c n i)
    (hisoN : ∀ n, IsRelativelyIsolated (uIdx := bIdx) (cIdx := α n)
      (asTuple f hf (seqJoint b (c n))) (Equiv.refl _))
    (hGal : SameGaloisType (asTuple f hf b)
      (⟨μ, hμ, N, g, hg, bIdx, b'⟩ : GaloisTypeRep K S W hμ X) (Equiv.refl bIdx) (Equiv.refl bIdx)) :
    ∃ d : ∀ n, α n → Occurrence K S (W.asSystem hμ N), (∀ n i, d (n + 1) (e n i) = d n i) ∧
      ∀ n, SameGaloisType (asTuple f hf (seqJoint b (c n)))
        (⟨μ, hμ, N, g, hg, bIdx ⊕ α n, seqJoint b' (d n)⟩ : GaloisTypeRep K S W hμ X)
        (Equiv.refl _) (Equiv.refl _) :=
  infra_75s_es_recursion W hW hμ X Y N f hf g hg b b' hb c e hcard hce hisoN hGal

end
end AEC
end

/-! ### From infra_83_ra_target_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Removing the arity restriction: the target V.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The target** (proof of Lemma 8.3, aec.tex 3387): "Let V be all-dominated over X_H + b', with
b' of the prescribed type." The type of the finite mark `b` over `X_H` has an all-dominated
realization `b'` in some `V` over `X_H` (the finite clause of Theorem 7.9,
`infra_82_finite_realization`, through the second clause of `RemoveArityLevels83`).
interpretation: "b' of the prescribed type" is read as `tp(b'/X_H) = tp(b/X_H)`; by the mark
clause of `hBA` (3372 "the mark in Y_H realizes p_{X_H}") this is the prescribed type `p_{X_H}`,
and only the equality with `tp(b/X_H)` is used afterwards (3391 the recursion starts from it).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): first piece of
`infra_83_remove_arity_general`. -/
theorem infra_83_ra_target_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc)
    (hLS : D.VertexLS)
    (hBA : D.BoundedArity hLS) (hRA : RemoveArityLevels83 W P R)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T) :
    ∃ (V : W.Object #I (D.hT.1 hI))
      (g : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI)) (W.asSystem (D.hT.1 hI) V))
      (hg : W.permitted (X := D.X I hI) (Y := V) g)
      (b' : D.bIdx I hI → Occurrence K S (W.asSystem (D.hT.1 hI) V)),
      AllDominated g hg (D.bIdx I hI) b' ∧
      SameGaloisType (asTuple (D.incl I hI) (hLS.1 I hI).1 (D.b I hI))
        (⟨#I, D.hT.1 hI, V, g, hg, D.bIdx I hI, b'⟩ : GaloisTypeRep K S W (D.hT.1 hI) (D.X I hI))
        (Equiv.refl _) (Equiv.refl _) := by
  have hfin : Finite (D.bIdx I hI) := by
    obtain ⟨em, -⟩ := D.hmarkC I hI
    exact Finite.of_equiv _ em.symm
  obtain ⟨V, g, hg, b', hAll, hGal⟩ := hRA.2.1 #I (D.hT.1 hI) (D.hTR hI) (D.X I hI)
    (asTuple (D.incl I hI) (hLS.1 I hI).1 (D.b I hI)) rfl hfin
  exact ⟨V, g, hg, b', hAll, hGal⟩

end
end AEC
end

/-! ### From infra_83_ra_union_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Removing the arity restriction: the union map.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The union map** (proof of Lemma 8.3, aec.tex 3387, 3392): "We construct an arrow Y_H → V over
X_H, taking b to b'. ... The included vertex witness models give strongness of the union map."
Nested matches `d n` of an exhausting list `c n` with the correct full types over `X` glue to a
permitted arrow `Y → N` over `X` sending `b` to `b'`: strong at each vertex by the witness
cover (`StageCover83`, `LS83.strong_of_directed_cover`), permitted by the exhaustion criterion of
the working package (Definition 5.2(4)); the any-list form of the union step of
`infra_75s_es_lists`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): fourth piece of
`infra_83_remove_arity_general`. -/
theorem infra_83_ra_union_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X Y N : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)) (hf : W.permitted (X := X) (Y := Y) f)
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N)) (hg : W.permitted (X := X) (Y := N) g)
    {bIdx : Type u} (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b' : bIdx → Occurrence K S (W.asSystem hμ N))
    {α : ℕ → Type u} (c : ∀ n, α n → Occurrence K S (W.asSystem hμ Y)) (e : ∀ n, α n → α (n + 1))
    (hcard : ∀ n, #(α n) < μ) (hce : ∀ n i, c (n + 1) (e n i) = c n i)
    (hcov : ∀ o, ∃ n i, c n i = o) (hSC : StageCover83 c)
    (d : ∀ n, α n → Occurrence K S (W.asSystem hμ N)) (hd : ∀ n i, d (n + 1) (e n i) = d n i)
    (hGal : ∀ n, SameGaloisType (asTuple f hf (seqJoint b (c n)))
      (⟨μ, hμ, N, g, hg, bIdx ⊕ α n, seqJoint b' (d n)⟩ : GaloisTypeRep K S W hμ X)
      (Equiv.refl _) (Equiv.refl _)) :
    ∃ h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N),
      W.permitted (X := Y) (Y := N) h ∧ SystemArrow.comp f h = g ∧
      ∀ i, h.mapOcc (b i) = b' i := by
  classical
  -- each stage is matched by a structural isomorphism `Y ≃ N` (one-level diagram criterion),
  -- as in `infra_75s_es_lists`
  have hGalc : ∀ n, SameGaloisType (asTuple f hf (c n))
      (⟨μ, hμ, N, g, hg, α n, d n⟩ : GaloisTypeRep K S W hμ X) (Equiv.refl _) (Equiv.refl _) := by
    intro n
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hGal n
    exact ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, fun k => hval (Sum.inr k)⟩
  have hDn : ∀ n, W.DiagramEq (X := Y) (Y := N) (c n) (d n) := by
    intro n
    have h0 : #(α n ⊕ PEmpty.{u+1}) < μ := by
      simpa using hcard n
    have h := infra_79s_diagramEq_of_sameGalois (hGalc n)
      (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem hμ X)) h0 h0
    exact infra_75s_dEq_sub h Sum.inl Sum.inl_injective (fun k => rfl) (fun k => rfl)
  have hφex : ∀ n, ∃ φ : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N),
      W.IsStructIso (X := Y) (Y := N) φ ∧
        ∀ i, d n i = ⟨(c n i).1, φ.onVertex (c n i).1 (c n i).2⟩ := fun n =>
    (W.diagram_iso Y N (c n) (d n) (hcard n)).1 (hDn n)
  choose φ hφiso hφ using hφex
  -- the stage maps agree on common entries
  let Φ : ℕ → Occurrence K S (W.asSystem hμ Y) → Occurrence K S (W.asSystem hμ N) :=
    fun n o => ⟨o.1, (φ n).onVertex o.1 o.2⟩
  let InSt : ℕ → Occurrence K S (W.asSystem hμ Y) → Prop := fun n o => ∃ i, c n i = o
  have hst1 : ∀ n o, InSt n o → InSt (n + 1) o ∧ Φ (n + 1) o = Φ n o := by
    rintro n o ⟨i, rfl⟩
    refine ⟨⟨e n i, hce n i⟩, ?_⟩
    have h1 : d (n + 1) (e n i) = Φ (n + 1) (c (n + 1) (e n i)) := hφ (n + 1) (e n i)
    rw [hce n i] at h1
    exact h1.symm.trans ((hd n i).trans (hφ n i))
  have hup : ∀ n k, n ≤ k → ∀ o, InSt n o → InSt k o ∧ Φ k o = Φ n o := by
    intro n k hnk
    induction k, hnk using Nat.le_induction with
    | base => exact fun o h => ⟨h, rfl⟩
    | succ k _ ih =>
      intro o h
      obtain ⟨h1, h2⟩ := ih o h
      obtain ⟨h3, h4⟩ := hst1 k o h1
      exact ⟨h3, h4.trans h2⟩
  have hagree : ∀ n m o, InSt n o → InSt m o → Φ n o = Φ m o := by
    intro n m o hn hm
    rw [← (hup n (max n m) (le_max_left _ _) o hn).2, ← (hup m (max n m) (le_max_right _ _) o hm).2]
  let n0 : Occurrence K S (W.asSystem hμ Y) → ℕ := fun o => Classical.choose (hcov o)
  have hn0 : ∀ o, InSt (n0 o) o := fun o => Classical.choose_spec (hcov o)
  have hcommon : ∀ {m : ℕ} (os : Fin m → Occurrence K S (W.asSystem hμ Y)),
      ∃ k, ∀ t, InSt k (os t) := fun os =>
    ⟨Finset.univ.sup (fun t => n0 (os t)),
      fun t => (hup _ _ (Finset.le_sup (Finset.mem_univ t)) _ (hn0 _)).1⟩
  -- the union map at each vertex
  let F : ∀ v, ((W.asSystem hμ Y).obj v).carrier → ((W.asSystem hμ N).obj v).carrier :=
    fun v y => (φ (n0 ⟨v, y⟩)).onVertex v y
  have hF : ∀ k v y, InSt k ⟨v, y⟩ → F v y = (φ k).onVertex v y := fun k v y hk =>
    infra_75s_occ_snd (hagree _ _ _ (hn0 ⟨v, y⟩) hk)
  have hFxs : ∀ k v {m : ℕ} (xs : Fin m → ((W.asSystem hμ Y).obj v).carrier),
      (∀ t, InSt k ⟨v, xs t⟩) → (fun t => F v (xs t)) = fun t => (φ k).onVertex v (xs t) :=
    fun k v m xs hk => funext fun t => hF k v (xs t) (hk t)
  have hemb : ∀ v, ∃ Fe : Language.Embedding K.τ ((W.asSystem hμ Y).obj v).carrier
      ((W.asSystem hμ N).obj v).carrier, ∀ y, Fe y = F v y := by
    intro v
    refine ⟨{ toFun := F v, inj' := ?_, map_fun' := ?_, map_rel' := ?_ }, fun y => rfl⟩
    · intro y y' hyy'
      obtain ⟨k, hk⟩ := hcommon ![(⟨v, y⟩ : Occurrence K S (W.asSystem hμ Y)), ⟨v, y'⟩]
      have h0 := hF k v y (by simpa using hk 0)
      have h1 := hF k v y' (by simpa using hk 1)
      exact ((φ k).onVertex v).injective (h0.symm.trans (hyy'.trans h1))
    · intro m fn xs
      obtain ⟨k, hk⟩ := hcommon (Fin.cons (⟨v, Language.Structure.funMap fn xs⟩ :
        Occurrence K S (W.asSystem hμ Y)) (fun t => ⟨v, xs t⟩))
      have h0 := hF k v _ (by simpa using hk 0)
      have hxs := hFxs k v xs (fun t => by simpa using hk t.succ)
      show F v _ = Language.Structure.funMap fn (fun t => F v (xs t))
      rw [h0, hxs, Language.Embedding.map_fun]
      rfl
    · intro m r xs
      obtain ⟨k, hk⟩ := hcommon (fun t => (⟨v, xs t⟩ : Occurrence K S (W.asSystem hμ Y)))
      show Language.Structure.RelMap r (fun t => F v (xs t)) ↔ _
      rw [hFxs k v xs hk]
      exact ((φ k).onVertex v).map_rel r xs
  choose Fe hFe using hemb
  -- "The included vertex witness models give strongness of the union map"
  have hstrong : ∀ v, K.Strong (Fe v) := by
    intro v
    obtain ⟨Sys, gj, hmem, hsys, hgs, hcompat, hcovj, hin⟩ := hSC v
    refine LS83.strong_of_directed_cover Sys hmem hsys ((W.asSystem hμ N).inK v) (Fe v) gj
      (fun j => ?_) hcompat hcovj
    obtain ⟨n, hn⟩ := hin j
    have hcj : (Fe v).comp (gj j) = ((φ n).onVertex v).comp (gj j) := by
      ext y
      simp only [Language.Embedding.comp_apply]
      rw [hFe]
      obtain ⟨i, hi⟩ := hn y
      exact hF n v _ ⟨i, hi⟩
    rw [hcj]
    exact K.strong_trans _ _ (hgs j) ((φ n).onVertex_strong v)
  let h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N) :=
    { onVertex := Fe
      onVertex_strong := hstrong
      comm := by
        intro v w hvw
        ext y
        obtain ⟨k, hk⟩ := hcommon ![(⟨v, y⟩ : Occurrence K S (W.asSystem hμ Y)),
          ⟨w, (W.asSystem hμ Y).edge hvw y⟩]
        have e1 := hF k w _ (by simpa using hk 1)
        have e2 := hF k v y (by simpa using hk 0)
        have e3 := DFunLike.congr_fun ((φ k).comm hvw) y
        simp only [Language.Embedding.comp_apply] at e3 ⊢
        rw [hFe, hFe, e1, e2, e3] }
  have hhc : ∀ n i, h.mapOcc (c n i) = d n i := by
    intro n i
    rw [hφ n i]
    show (⟨(c n i).1, Fe _ (c n i).2⟩ : Occurrence K S (W.asSystem hμ N)) =
      ⟨(c n i).1, (φ n).onVertex (c n i).1 (c n i).2⟩
    rw [hFe, hF n _ _ ⟨i, rfl⟩]
  refine ⟨h, ?_, ?_, ?_⟩
  · -- the map criterion of the working package (Definition 5.2(4))
    refine hW.2.2.2.1.exhaustion Y N h c hcard (fun n => ⟨e n, hce n⟩) hcov (fun n => ?_)
    have hfun : (fun i => (⟨(c n i).1, h.onVertex (c n i).1 (c n i).2⟩ :
        Occurrence K S (W.asSystem hμ N))) = d n := funext fun i => hhc n i
    rw [hfun]
    exact hDn n
  · -- the union fixes `X`: equality with a parameter is part of the full type
    apply SystemArrow.ext
    intro v
    ext x
    show Fe v (f.onVertex v x) = g.onVertex v x
    obtain ⟨n, x0, hx0⟩ := hcov ⟨v, f.onVertex v x⟩
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hGal n
    have hv : (⟨(c n x0).1, f1.onVertex (c n x0).1 (c n x0).2⟩ :
        Occurrence K S (W.asSystem hρ top)) =
        ⟨(d n x0).1, f2.onVertex (d n x0).1 (d n x0).2⟩ := hval (Sum.inr x0)
    rw [hφ n x0] at hv
    have hv2 : (⟨(c n x0).1, f1.onVertex (c n x0).1 (c n x0).2⟩ :
        Occurrence K S (W.asSystem hρ top)) =
        ⟨(c n x0).1, f2.onVertex (c n x0).1 ((φ n).onVertex (c n x0).1 (c n x0).2)⟩ := hv
    rw [hx0] at hv2
    have hv' := infra_75s_occ_snd hv2
    have hc := DFunLike.congr_fun (hcomm v) x
    simp only [Language.Embedding.comp_apply] at hc
    change f1.onVertex v (f.onVertex v x) = f2.onVertex v (g.onVertex v x) at hc
    rw [hFe, hF n v _ ⟨x0, hx0⟩]
    apply (f2.onVertex v).injective
    exact hv'.symm.trans hc
  · -- `b ↦ b'`
    intro i
    obtain ⟨n, k, hk⟩ := hcov (b i)
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hGal n
    have h1 : (⟨(b i).1, f1.onVertex (b i).1 (b i).2⟩ : Occurrence K S (W.asSystem hρ top)) =
        ⟨(b' i).1, f2.onVertex (b' i).1 (b' i).2⟩ := hval (Sum.inl i)
    have h2 : (⟨(c n k).1, f1.onVertex (c n k).1 (c n k).2⟩ : Occurrence K S (W.asSystem hρ top)) =
        ⟨(d n k).1, f2.onVertex (d n k).1 (d n k).2⟩ := hval (Sum.inr k)
    rw [hk] at h2
    rw [← hk, hhc]
    exact infra_75s_occ_inj f2 (h2.symm.trans h1)

end
end AEC
end

/-! ### From infra_83_sample_dd_host_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the constructed samples carry the fixed distinguished data.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3341): "choose a pair X = F(J) ≤ Y, Y ≃ F(Z)". English (aec.tex 3343):
"L = F(J + W)". English (Definition 5.2(2), aec.tex 2103): "Fixed distinguished data are included
in this request." The samples that witness an admissible structure are those values, so `X` and
`L` carry the fixed terms of `N` through `eJ` and `eL`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the field `SampleLang83G.expandsDD` for
the language built in `infra_83_sample_expansion_general`. Not a fact about an arbitrary
`Sample83G`. -/
theorem infra_83_sample_dd_host_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (D : SampleLangData83G W P R)
    (N : General.NaturalPresentation W D.fs (fun J _ => IsPadded J))
    {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hSL : DDFixedAt DD N D.ft)
    {M : Type u} [D.L.Structure M]
    (h : ∃ μ ∈ R, ∃ Sm : Sample83G W P μ, D.ExpandsBy M μ Sm ∧ Sm.PresBy N) :
    ∃ μ ∈ R, ∃ Sm : Sample83G W P μ, D.ExpandsBy M μ Sm ∧
      DDHostClause DD D.ft hSL.choose Sm.M.X Sm.eJ ∧
      DDHostClause DD D.ft hSL.choose Sm.L Sm.eL := by
  obtain ⟨μ, hμR, Sm, hBy, hPres⟩ := h
  obtain ⟨⟨hpadJ, hJ, e, he, heJ⟩, ⟨hpadL, hLW, g, hg, heL⟩⟩ := hPres
  refine ⟨μ, hμR, Sm, hBy, ?_, ?_⟩
  · have : Fact (IsPadded Sm.J.α) := hpadJ
    obtain ⟨-, hall⟩ := hSL.choose_spec
    obtain ⟨σ0, hσ0⟩ := hall Sm.M.hμ Sm.J.α hJ
    obtain ⟨σ1, hσ1⟩ := ((harr (N.pres Sm.M.hμ Sm.J.α hJ) Sm.M.X e).1 he).2
    refine ⟨σ1.symm.trans σ0, fun i => ⟨?_, ?_⟩⟩
    · rw [Equiv.trans_apply σ1.symm σ0 i]
      have h1 := (hσ1 (σ1.symm i)).1
      rw [Equiv.apply_symm_apply] at h1
      exact h1.trans (hσ0 (σ1.symm i)).1
    · rw [← σ1.apply_symm_apply i]
      have hd := (hσ1 (σ1.symm i)).2
      have hdat := (hσ0 (σ1.symm i)).2
      rw [← hd, hdat, SystemArrow.mapOcc_mk]
      have hidx : (σ1.symm.trans σ0) (σ1 (σ1.symm i)) = σ0 (σ1.symm i) := by
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      rw [hidx, heJ]
  · have : Fact (IsPadded (Sm.J.α ⊕ₗ Sm.Wo.α)) := hpadL
    obtain ⟨-, hall⟩ := hSL.choose_spec
    obtain ⟨σ0, hσ0⟩ := hall Sm.M.hμ (Sm.J.α ⊕ₗ Sm.Wo.α) hLW
    obtain ⟨σ1, hσ1⟩ := ((harr (N.pres Sm.M.hμ (Sm.J.α ⊕ₗ Sm.Wo.α) hLW) Sm.L g).1 hg).2
    refine ⟨σ1.symm.trans σ0, fun i => ⟨?_, ?_⟩⟩
    · rw [Equiv.trans_apply σ1.symm σ0 i]
      have h1 := (hσ1 (σ1.symm i)).1
      rw [Equiv.apply_symm_apply] at h1
      exact h1.trans (hσ0 (σ1.symm i)).1
    · rw [← σ1.apply_symm_apply i]
      have hd := (hσ1 (σ1.symm i)).2
      have hdat := (hσ0 (σ1.symm i)).2
      rw [← hd, hdat, SystemArrow.mapOcc_mk]
      have hidx : (σ1.symm.trans σ0) (σ1 (σ1.symm i)) = σ0 (σ1.symm i) := by
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      rw [hidx, heL]

end
end AEC
end

/-! ### From infra_83_samples_high_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: The samples and their language (the samples).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The strip order `W` of Lemma 8.3** (aec.tex 3345): "We may take J, Z, and a further order
W, to be padded dense orders. Padding means that the order has a well-ordered subset of its own
cardinality. In addition, W has many disjoint convex substrips, each of the level size." At a strong
limit `μ > κ`: `W = (H + 1) ×ₗ J₀` with `H = μ ×ₗ μ` and `J₀` small and `κ`-order-saturated; the
fibre over `a < μ` (all points whose first coordinate lies in the block `{a} × μ` of `H`) is convex,
padded, of size `μ`, and distinct fibres are disjoint.
interpretation (Dec 8 night): "many" is read as `μ` many (one per point of `lvlOrder μ`); each
substrip is padded so that Proposition 6.15's substrips are orders used (aec.tex 2761). -/
theorem infra_83_strip_family_order {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hμ : μ.IsStrongLimit)
    (hκμ : κ < μ) :
    ∃ (Wo : Type u) (_ : LinearOrder Wo) (_ : Nonempty Wo), OrderSat83.OrderSaturated κ Wo ∧
      DenselyOrdered Wo ∧ #Wo = μ ∧ IsPadded Wo ∧
      ∃ fib : lvlOrder μ → Set Wo,
        (∀ a, IsConvexRegion (fib a) ∧ #(fib a) = μ ∧ IsPadded ↥(fib a)) ∧
        Pairwise (Function.onFun Disjoint fib) := by
  classical
  obtain ⟨J₀, _, hJ₀, hcard₀⟩ := OrderSat83.exists_orderSaturated hκ
  have hμ0 : ℵ₀ ≤ μ := hμ.aleph0_le
  have hsucc : Order.succ κ < μ := hμ.isSuccLimit.succ_lt hκμ
  have hsmall : #J₀ < μ := hcard₀ ▸ hμ.2 hsucc
  have hne₀ : Nonempty J₀ := by
    rw [← Cardinal.mk_ne_zero_iff, hcard₀]
    exact (power_ne_zero _ two_ne_zero)
  let H := lvlOrder μ ×ₗ lvlOrder μ
  let I := WithTop H
  let Wo := Lex (I × J₀)
  have hH : #H = μ := by
    show #(lvlOrder μ × lvlOrder μ) = μ
    rw [mk_prod, lift_id, mk_lvlOrder hμ0, mul_eq_self hμ0]
  have hI : #I = μ := by
    show #(Option H) = μ
    rw [mk_option, hH]
    exact add_one_eq hμ0
  have hW : #Wo = μ := by
    show #(I × J₀) = μ
    rw [mk_prod, lift_id, lift_id, hI]
    exact mul_eq_left hμ0 hsmall.le (Cardinal.mk_ne_zero _)
  have hsat : OrderSat83.OrderSaturated κ Wo := OrderSat83.orderSaturated_lex hJ₀
  have hκ1 : (1 : Cardinal) < κ := one_lt_aleph0.trans_le hκ
  let j₀ := Classical.arbitrary J₀
  let ι : lvlOrder μ → lvlOrder μ → Wo := fun a b => toLex (((toLex (a, b) : H) : I), j₀)
  have hι : ∀ a, StrictMono (ι a) := fun a b b' h =>
    Prod.Lex.toLex_lt_toLex.2 (Or.inl (WithTop.coe_lt_coe.2
      (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, h⟩))))
  let fib : lvlOrder μ → Set Wo := fun a => {w | ∃ b : lvlOrder μ, (ofLex w).1 = ((toLex (a, b) : H) : I)}
  have hfibι : ∀ a b, ι a b ∈ fib a := fun a b => ⟨b, rfl⟩
  have hfibc : ∀ a, #(fib a) = μ := fun a => by
    apply le_antisymm
    · exact hW ▸ Cardinal.mk_set_le _
    · rw [← mk_lvlOrder hμ0]
      exact Cardinal.mk_le_of_injective (f := fun b => (⟨ι a b, hfibι a b⟩ : fib a))
        (fun b b' h => (hι a).injective (congrArg Subtype.val h))
  have hfibp : ∀ a, IsPadded ↥(fib a) := fun a =>
    General.isPadded_of_embedding (ret_padded (lvlOrder μ))
      (OrderEmbedding.ofStrictMono (fun b => (⟨ι a b, hfibι a b⟩ : fib a))
        (fun b b' h => (hι a) h)) (by rw [hfibc, mk_lvlOrder hμ0])
  have hconv : ∀ a, IsConvexRegion (fib a) := by
    intro a x hx y hy z hxz hzy
    obtain ⟨b₁, hb₁⟩ := hx
    obtain ⟨b₂, hb₂⟩ := hy
    have h1 := Prod.Lex.monotone_fst _ _ hxz
    have h2 := Prod.Lex.monotone_fst _ _ hzy
    rw [hb₁] at h1
    rw [hb₂] at h2
    cases hz : (ofLex z).1 with
    | none => rw [hz] at h2; exact absurd h2 (not_le_of_gt (WithTop.coe_lt_top _))
    | some h =>
      rw [hz] at h1 h2
      have h1' : (toLex (a, b₁) : H) ≤ h := WithTop.coe_le_coe.1 h1
      have h2' : h ≤ (toLex (a, b₂) : H) := WithTop.coe_le_coe.1 h2
      have hn : (ofLex h).1 = a :=
        le_antisymm (Prod.Lex.monotone_fst _ _ h2') (Prod.Lex.monotone_fst _ _ h1')
      refine ⟨(ofLex h).2, ?_⟩
      have : h = toLex (a, (ofLex h).2) := by rw [← hn]; rfl
      rw [hz]; exact congrArg (fun t : H => ((t : H) : I)) this
  have hdisj : Pairwise (Function.onFun Disjoint fib) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    rintro w ⟨a, ha⟩ ⟨b, hb⟩
    rw [ha] at hb
    exact hmn (Prod.mk.inj (toLex.injective (WithTop.coe_injective hb))).1
  let a₀ := Classical.arbitrary (lvlOrder μ)
  refine ⟨Wo, inferInstance, ⟨ι a₀ a₀⟩, hsat, ⟨fun x y hxy => ?_⟩, hW, ?_, fib,
    fun a => ⟨hconv a, hfibc a, hfibp a⟩, hdisj⟩
  · obtain ⟨z, hz1, hz2⟩ := hsat {x} {y} (by simpa using hκ1) (by simpa using hκ1)
      (by simp [hxy])
    exact ⟨z, hz1 x rfl, hz2 y rfl⟩
  · exact General.isPadded_of_embedding (ret_padded (lvlOrder μ))
      (OrderEmbedding.ofStrictMono (ι a₀) (hι a₀)) (by rw [hW, mk_lvlOrder hμ0])

/-- **High samples, any scheme** (proof of Lemma 8.3, aec.tex 3341-3344): "At arbitrarily high
closed input levels choose a pair X = F(J) ≤ Y, Y ≃ F(Z), with Y all-dominated over X + b. Choose
the presentations sufficiently rich for any prescribed set-sized order-saturation bound. We may take
J, Z, and a further order W, to be padded dense orders. ... In addition, W has many disjoint convex
substrips, each of the level size. Proposition 6.15, in its presentation-invariant form, puts Y
over X into L = F(J + W). All these choices concern the already working scheme C." Together with
the Corollary 6.16 family `r_i : Y → X` of 3348 at the sample level.
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): the sample half of
`infra_83_samples_language_general`; the expansion half is `infra_83_sample_expansion_general`. -/
theorem infra_83_samples_high_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) (hfix : DDFixedPres W DD) :
    ∃ (fs : W.template.FiniteSupport) (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))
      (ft : FixedTerms fs), DDFixedAt DD N ft ∧
    ∀ κ θ : Cardinal.{u}, ℵ₀ ≤ κ → ∃ μ ∈ R, θ ≤ μ ∧ κ < μ ∧ ∃ Sm : Sample83G W P μ,
      OrderSat83.OrderSaturated κ Sm.J.α ∧ OrderSat83.OrderSaturated κ Sm.Z.α ∧
      OrderSat83.OrderSaturated κ Sm.Wo.α ∧
      Nonempty (ApproximateRetraction K S W Sm.M.hμ Sm.M.X Sm.M.Y Sm.M.incl) ∧
      (∀ j : ft.ι, Sm.M.incl.onVertex (ft.vtx j) (Sm.eJ (ft.vtx j) (fs.realize _ (ft.term j))) =
        Sm.eZ (ft.vtx j) (fs.realize _ (ft.term j))) ∧
      Sm.PresBy N := by
  classical
  -- REPAIR OF STUB DECOMPOSITION (Dec 9): the samples are presented by a presentation with fixed
  -- distinguished data (Definition 5.2(2), aec.tex 2103; aec.tex 4072; `DDFixedPres`)
  obtain ⟨fs0, N0, ft0, h0⟩ := hfix
  obtain ⟨TT, ft, hft⟩ := infra_72_testing_tail_of W hpack.core R hR fs0 N0
    (fun _ N' => ∃ ft', DDFixedAt DD N' ft') ⟨ft0, h0⟩
  refine ⟨TT.fs, TT.N, ft, hft, fun κ θ hκ => ?_⟩
  have hTT : EligibleSubclass W.eligible TT.T := EligibleSubclass.trans TT.subclass hR
  obtain ⟨T', hE, hex⟩ := infra_82_exists_eligible W P hpack harr hiso TT.T hTT
  obtain ⟨μ, hθμ, hμT'⟩ := hE.2.1 (max θ (Order.succ κ))
  have hμT : μ ∈ TT.T := hE.1 hμT'
  have hel : μ ∈ W.eligible := hTT.1 hμT
  have hSL : μ.IsStrongLimit :=
    (testingClosed_mem_eligible TT.C TT.g (TT.mem hμT)).1.working.strongLimit
  have hκμ : κ < μ := (Order.lt_succ κ).trans_le ((le_max_right _ _).trans hθμ)
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hel
  -- "We may take J, Z, and a further order W, to be padded dense orders"
  obtain ⟨J, _, hJs, hJd, hJc, SJ, hSJ, hSJw⟩ := OrderSat83.exists_saturated_padded hκ hSL hκμ
  obtain ⟨Z, _, hZs, hZd, hZc, SZ, hSZ, hSZw⟩ := OrderSat83.exists_saturated_padded hκ hSL hκμ
  obtain ⟨Wo, _, _, hWs, hWd, hWc, hWp, fib, hfib, hfibd⟩ :=
    infra_83_strip_family_order hκ hSL hκμ
  have hJp : IsPadded J := ⟨⟨SJ, hSJ.trans hJc.symm, hSJw⟩⟩
  have hZp : IsPadded Z := ⟨⟨SZ, hSZ.trans hZc.symm, hSZw⟩⟩
  have hne : ∀ (A : Type u), #A = μ → Nonempty A := fun A hA =>
    mk_ne_zero_iff.mp (hA ▸ (aleph0_pos.trans_le hμ0).ne')
  have : Nonempty J := hne J hJc
  have : Nonempty Z := hne Z hZc
  have : Fact (IsPadded J) := ⟨hJp⟩
  have : Fact (IsPadded Z) := ⟨hZp⟩
  have hJWc : #(stripAppend J Wo) = μ := by
    change #(J ⊕ Wo) = μ
    rw [mk_sum, lift_id, lift_id, hJc, hWc, add_eq_self hμ0]
  have : Fact (IsPadded (stripAppend J Wo)) :=
    ⟨TT.N.adm_mono J _ hJp (stripInl J Wo) (hJWc.trans hJc.symm)⟩
  -- "choose a pair X = F(J) ≤ Y ... with Y all-dominated over X + b" (Theorem 7.9 / Lemma 8.2)
  obtain ⟨M, hMμ, e, he, hebij⟩ := hex μ hμT' (TT.N.pres hel J hJc)
  subst hMμ
  -- "Y ≃ F(Z)": all objects at a level are isomorphic (shared `infra_615s_level_iso`)
  obtain ⟨φZ, hφZ, eZ, heZ⟩ := infra_615s_level_iso TT.N M.hμ Z hZc M.Y
  -- "Proposition 6.15, in its presentation-invariant form, puts Y over X into L = F(J + W)"
  have hinf : Infinite (lvlOrder M.μ) := Cardinal.infinite_iff.mpr (by rw [mk_lvlOrder hμ0]; exact hμ0)
  let ψ := Infinite.natEmbedding (lvlOrder M.μ)
  obtain ⟨g, hg, hgc⟩ := infra_67s_strip_embed_padded hpack TT hμT M.hμ J Wo hJc hWc hJWc
    (fun n => fib (ψ n)) (fun n => ⟨(hfib _).1, (hfib _).2.1⟩)
    (fun m n hmn => hfibd (ψ.injective.ne hmn)) (fun n => (hfib _).2.2) M.Y
    (e.comp M.incl) (W.comp e M.incl he M.incl_arrow)
  -- the Corollary 6.16 family (3348)
  obtain ⟨AR⟩ := TT.retract hμT M.X M.Y M.incl M.incl_arrow
  obtain ⟨χ⟩ := Cardinal.eq.1 (hWc.trans (mk_lvlOrder hμ0).symm)
  let Sm : Sample83G W P M.μ :=
    { M := M, level := rfl, J := ⟨J⟩, Z := ⟨Z⟩, Wo := ⟨Wo⟩, padJ := hJp, padZ := hZp,
      padW := hWp, denseJ := hJd, denseZ := hZd, denseW := hWd, cardJ := hJc, cardZ := hZc,
      cardW := hWc, strip := fun w => fib (χ w),
      strip_convex := fun w => ⟨fun x hx y hy z hz => (hfib _).1 x hx y hy z hz.1 hz.2⟩,
      strip_card := fun w => (hfib _).2.1,
      strip_disj := fun w w' hne => hfibd (χ.injective.ne hne),
      eJ := fun v => (MarkedPairScheme.equivOfBijective (e.onVertex v) (hebij v)).comp
        (TT.N.e M.hμ J hJc v),
      eZ := eZ,
      L := TT.N.pres M.hμ (stripAppend J Wo) hJWc, toL := g, toL_arrow := hg,
      eL := fun v => TT.N.e M.hμ (stripAppend J Wo) hJWc v,
      overX := fun v x => hgc v x
      eJ_edge := fun {i j} h x => by
        show (W.asSystem _ M.X).edge h (e.onVertex i (TT.N.e M.hμ J hJc i x)) =
          e.onVertex j (TT.N.e M.hμ J hJc j ((W.template.present J).edge h x))
        rw [← TT.N.e_edge]
        exact (congrFun (congrArg DFunLike.coe (e.comm h)) _).symm
      eZ_edge := fun {i j} h x => by
        rw [heZ, heZ, ← TT.N.e_edge]
        exact (congrFun (congrArg DFunLike.coe (φZ.comm h)) _).symm
      eL_edge := fun {i j} h x => TT.N.e_edge M.hμ (stripAppend J Wo) hJWc h x }
  have hPres : Sm.PresBy TT.N := by
    refine ⟨⟨⟨hJp⟩, Sm.cardJ, ⟨e, he, fun v x => rfl⟩⟩,
      ⟨inferInstance, hJWc,
        ⟨SystemArrow.refl (W.asSystem M.hμ Sm.L),
          W.structural_iso _ _ _ (W.isStructIso_refl _), fun v x => rfl⟩⟩⟩
  refine ⟨M.μ, TT.subclass.1 hμT, (le_max_left _ _).trans hθμ, hκμ, Sm, hJs, hZs, hWs, ⟨AR⟩,
    fun j => ?_, hPres⟩
  -- the fixed data of `X = F(J)` and `Y ≃ F(Z)` agree (`Section8Arrows`: `incl ∘ e` and `φZ` are
  -- arrows of `C`)
  show M.incl.onVertex _ (e.onVertex _ (TT.N.e M.hμ J hJc _ _)) = _
  rw [heZ]
  exact ddfix_agree harr hft hJc hZc (e.comp M.incl) (W.comp e M.incl he M.incl_arrow) φZ
    (W.structural_iso _ _ φZ hφZ) j

end
end AEC
end

/-! ### From infra_83_value_iso -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Every marked pair at a level is isomorphic to a value of this template of that size.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Lemma 8.3, third sentence (aec.tex 3339): "Every marked pair at a level is isomorphic to a value
of this template of that size." Two marked pairs at one level are isomorphic: the bases are
isomorphic (Definition 5.2, "Consequently all objects at any one eligible level are isomorphic") and
Lemma 8.2 extends the isomorphism (3317 "An isomorphism e: X ≃ X' extends to an isomorphism
(X, Y, b) ≃ (X', Y', b')"). REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): new stub;
the class is Lemma 8.2's (`infra_82_iso_extend_eligible`), with its hypotheses. -/
theorem infra_83_value_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
    ∀ M N : MarkedPair K S W P, M.μ ∈ T → M.μ = N.μ →
      ∃ arr : MarkedArrow K S W P M N,
        (∀ v, Function.Bijective (arr.onX.onVertex v)) ∧
        ∀ v, Function.Bijective (arr.onY.onVertex v) := by
  classical
  obtain ⟨T, hT, hext⟩ := infra_82_iso_extend_eligible W P hpack harr hiso hcompIso hElig R hR
  obtain ⟨θ, hθ⟩ := infra_82_mixed_reflect_homo W P hpack harr hiso R hR
  refine ⟨eligibleTail T θ, hT.tail θ, fun M N hM hMN => ?_⟩
  have hMT : M.μ ∈ T := hM.1
  have hNT : N.μ ∈ T := hMN ▸ hMT
  have h0 : #PEmpty.{u + 1} < M.μ := by
    rw [Cardinal.mk_eq_zero]
    exact Cardinal.aleph0_pos.trans_le (W.eligible_infinite M.μ M.hμ)
  -- "Consequently all objects at any one eligible level are isomorphic" (Definition 5.2): the
  -- empty lists realize the same diagram, so the bases are isomorphic by a permitted arrow.
  obtain ⟨e, hperm, hbij, -⟩ := hθ M N (hT.1 hMT) hM.2 hMN
    (fun i : PEmpty.{u + 1} => i.elim) (fun i => i.elim) h0 (W.diagram_empty _ _)
  -- Lemma 8.2 (3317): "An isomorphism e: X ≃ X' extends to an isomorphism (X, Y, b) ≃ (X', Y', b')".
  obtain ⟨arr, harr', hY⟩ := hext M N e hMT hNT hbij hperm
  exact ⟨arr, fun v => harr' ▸ hbij v, hY⟩

end
end AEC
end

/-! ### From infra_83_vertex_ls_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: The vertex LS witnesses prove X_H → Y_H → L_H componentwise strong.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A `τ`-isomorphism is a strong embedding (reflexivity transported along it). -/
theorem strong_equiv83 {K : AbstractElementaryClass.{u}} {A B : Model K.τ} (hA : K.Mem A)
    (e : A.carrier ≃[K.τ] B.carrier) : K.Strong e.toEmbedding := by
  have h := K.transport_strong (Language.Embedding.refl K.τ A.carrier) e (K.strong_refl A hA)
  have he : e.toEmbedding.comp (Language.Embedding.refl K.τ A.carrier) = e.toEmbedding := by
    ext x; rfl
  rwa [he] at h

/-- One side of a doubled system, with the specified maps of that side. -/
def restrictSide83 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (side : S.Vertex → S.doubled.Vertex)
    (hs : ∀ {i j}, S.specified i j → S.doubled.specified (side i) (side j))
    (A : SystemObject K S.doubled) : SystemObject K S where
  obj v := A.obj (side v)
  inK v := A.inK (side v)
  edge h := A.edge (hs h)
  edge_strong h := A.edge_strong (hs h)

/-- A doubled-shape arrow, read on one side. -/
def restrictSideArrow83 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (side : S.Vertex → S.doubled.Vertex)
    (hs : ∀ {i j}, S.specified i j → S.doubled.specified (side i) (side j))
    {A B : SystemObject K S.doubled} (g : SystemArrow K S.doubled A B) :
    SystemArrow K S (restrictSide83 side hs A) (restrictSide83 side hs B) where
  onVertex v := g.onVertex (side v)
  onVertex_strong v := g.onVertex_strong (side v)
  comm h := g.comm (hs h)

/-- Read a system arrow through vertexwise `τ`-isomorphisms that carry the specified maps. -/
def conjugate83 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y A B : SystemObject K S} (g : SystemArrow K S A B)
    (eA : ∀ v, (A.obj v).carrier ≃[K.τ] (X.obj v).carrier)
    (eB : ∀ v, (B.obj v).carrier ≃[K.τ] (Y.obj v).carrier)
    (hA : ∀ i j (h : S.specified i j) x, X.edge h (eA i x) = eA j (A.edge h x))
    (hB : ∀ i j (h : S.specified i j) x, Y.edge h (eB i x) = eB j (B.edge h x)) :
    SystemArrow K S X Y where
  onVertex v := ((eB v).toEmbedding.comp (g.onVertex v)).comp (eA v).symm.toEmbedding
  onVertex_strong v :=
    K.strong_trans _ _ (strong_equiv83 (X.inK v) (eA v).symm)
      (K.transport_strong _ (eB v) (g.onVertex_strong v))
  comm {i j} h := by
    ext y
    obtain ⟨x, rfl⟩ := (eA i).surjective y
    have hg := DFunLike.congr_fun (g.comm h) x
    simp only [Language.Embedding.comp_apply] at hg ⊢
    rw [hA i j h x]
    simp only [Language.Equiv.coe_toEmbedding, Language.Equiv.symm_apply_apply]
    rw [hg, hB i j h]

theorem conjugate83_apply {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y A B : SystemObject K S} (g : SystemArrow K S A B)
    (eA : ∀ v, (A.obj v).carrier ≃[K.τ] (X.obj v).carrier)
    (eB : ∀ v, (B.obj v).carrier ≃[K.τ] (Y.obj v).carrier) hA hB v x :
    (conjugate83 g eA eB hA hB).onVertex v (eA v x) = eB v (g.onVertex v x) := by
  unfold conjugate83
  rw [Language.Embedding.comp_apply, Language.Embedding.comp_apply]
  rw [Language.Equiv.coe_toEmbedding (eA v).symm]
  rw [Language.Equiv.symm_apply_apply (eA v)]
  rw [Language.Equiv.coe_toEmbedding (eB v)]

/-- **Transport of a doubled-shape arrow along vertexwise presentations** (shared by both
components of the transported `F^b(f)`): read one side `side` of `g : A → B` through the
isomorphisms `eA`, `eB` that carry the specified maps. -/
def transport83 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} {A B : SystemObject K S.doubled}
    (side : S.Vertex → S.doubled.Vertex)
    (hs : ∀ {i j}, S.specified i j → S.doubled.specified (side i) (side j))
    (g : SystemArrow K S.doubled A B)
    (eA : ∀ v, (A.obj (side v)).carrier ≃[K.τ] (X.obj v).carrier)
    (eB : ∀ v, (B.obj (side v)).carrier ≃[K.τ] (Y.obj v).carrier)
    (hA : ∀ i j (h : S.specified i j) x, X.edge h (eA i x) = eA j (A.edge (hs h) x))
    (hB : ∀ i j (h : S.specified i j) x, Y.edge h (eB i x) = eB j (B.edge (hs h) x)) :
    SystemArrow K S X Y :=
  conjugate83 (restrictSideArrow83 side hs g) eA eB hA hB

theorem transport83_apply {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} {A B : SystemObject K S.doubled}
    (side : S.Vertex → S.doubled.Vertex)
    (hs : ∀ {i j}, S.specified i j → S.doubled.specified (side i) (side j))
    (g : SystemArrow K S.doubled A B)
    (eA : ∀ v, (A.obj (side v)).carrier ≃[K.τ] (X.obj v).carrier)
    (eB : ∀ v, (B.obj (side v)).carrier ≃[K.τ] (Y.obj v).carrier) hA hB v x :
    (transport83 side hs g eA eB hA hB).onVertex v (eA v x) = eB v (g.onVertex (side v) x) :=
  conjugate83_apply (restrictSideArrow83 side hs g) eA eB hA hB v x

/-- English (Lemma 8.3 proof, 3368-3370): "The vertex LS witnesses prove X_H → Y_H → L_H
componentwise strong over X_H → L_H. They also prove this for maps induced by order embeddings of H,
including mixed sizes." REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): new stage stub
of the general `Template83G`. Proof: the inclusions and the transported `F^b(f)` (`transport83`)
are componentwise strong system arrows carrying the distinguished data (`ddIncl`, `ddL`, `ddOrdX`,
`ddOrdY`), hence arrows of `C` (`Section8Arrows`). -/
theorem infra_83_vertex_ls_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc) :
    D.VertexLS := by
  classical
  -- arrows of C: componentwise strong (system arrows) and carrying the distinguished data
  refine ⟨fun I _ _ _ hI => ⟨(harr _ _ _).2 ⟨(D.incl I hI).onVertex_strong, D.ddIncl I hI⟩,
    (harr _ _ _).2 ⟨(D.toLH I hI).onVertex_strong, D.ddL I hI⟩⟩, ?_⟩
  intro I J _ _ _ _ _ _ f hI hJ
  constructor
  · -- the `X` component of `F^b(f)` through the presentations
    let gX := transport83 Sum.inl (fun h => h) (D.F.onOrder f) (D.eX I hI) (D.eX J hJ)
      (fun i j h x => (D.hpres I hI).2.1 i j h x) (fun i j h x => (D.hpres J hJ).2.1 i j h x)
    obtain ⟨σ, hσ⟩ := D.ddOrdX I J f hI hJ
    refine ⟨gX, (harr _ _ _).2 ⟨gX.onVertex_strong, σ, fun i => ⟨(hσ i).1, ?_⟩⟩,
      fun v x => transport83_apply _ _ _ _ _ _ _ v x⟩
    exact (hσ i).2
  · let gY := transport83 Sum.inr (fun h => h) (D.F.onOrder f) (D.eY I hI) (D.eY J hJ)
      (fun i j h x => (D.hpres I hI).2.2 i j h x) (fun i j h x => (D.hpres J hJ).2.2 i j h x)
    obtain ⟨σ, hσ⟩ := D.ddOrdY I J f hI hJ
    refine ⟨gY, (harr _ _ _).2 ⟨gY.onVertex_strong, σ, fun i => ⟨(hσ i).1, ?_⟩⟩,
      fun v x => transport83_apply _ _ _ _ _ _ _ v x⟩
    exact (hσ i).2

end
end AEC
end

/-! ### From infra_83_sample_expansion_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: The samples and their language (the expansion).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-! ### The fixed language and the expanded samples (aec.tex 3346-3358)

interpretation (Dec 8 night): the language is built concretely as sums of the symbol families the
proof names; an expanded sample is a sample at a level of `R` with the carrier
"occurrences of `Y`, the charts `Z` and `J + W` (with `J` inside it), the retraction indices and a
sort of order-saturation points". -/

namespace SampleExp83

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}

/-- Function symbols (3346-3352): the vertex `K`-symbols, the retraction evaluation, the chart
evaluation maps, the coordinate functions and the vertex LS witness functions. -/
inductive Fn (fs : W.template.FiniteSupport) : ℕ → Type u
  | tau (v : S.Vertex) {n : ℕ} (f : K.τ.Functions n) : Fn fs n
  | ret (v : S.Vertex) : Fn fs 2
  | eval (s : Fin 2) (v : S.Vertex) (l : fs.Lab v) : Fn fs (fs.arity v l)
  | coord (s : Fin 3) (k : ℕ) : Fn fs 1
  | wit (v : S.Vertex) {n : ℕ} (f : (LS83.lsW K).Functions n) : Fn fs n
  | markC (j : ℕ) : Fn fs 0

/-- Relation symbols (3346-3347): the vertex `K`-relations, the mark, the chart sorts,
representation tags, the inclusion, the saturation sort and the chart orders. -/
inductive Rel (fs : W.template.FiniteSupport) : ℕ → Type u
  | tau (v : S.Vertex) {n : ℕ} (r : K.τ.Relations n) : Rel fs n
  | mark : Rel fs 1
  | isChart (s : Fin 3) : Rel fs 1
  | repTag (s : Fin 3) (v : S.Vertex) (l : fs.Lab v) : Rel fs 1
  | isX : Rel fs 1
  | sat : Rel fs 1
  | chartLt (s : Fin 3) : Rel fs 2
  | vtx (v : S.Vertex) : Rel fs 1
  | isRet : Rel fs 1

/-- The fixed language (3358 "This is one fixed set-sized finitary expansion"). -/
def lang (fs : W.template.FiniteSupport) : FirstOrder.Language.{u, u} := ⟨Fn fs, Rel fs⟩

variable (P : StationaryPrescription K S W) (R : Set Cardinal.{u})

/-- The fixed language data. -/
abbrev data (fs : W.template.FiniteSupport) (ft : FixedTerms fs) : SampleLangData83G W P R where
  L := lang fs
  r := 4
  sat := fun M _ => #{x : M // Language.Structure.RelMap (L := lang fs) (Rel.sat : Rel fs 1) ![x]}
  red v := { onFunction := fun _ f => Fn.tau v f, onRelation := fun _ r => Rel.tau v r }
  retFn v := Fn.ret v
  retSlot := 1
  jSlot := 2
  zSlot := 0
  wSlot := 3
  markRel := Rel.mark
  fs := fs
  ft := ft
  isChart s := Rel.isChart s
  chartLt s := Rel.chartLt s
  evalFn s v l := Fn.eval s v l
  repTag s v l := Rel.repTag s v l
  coord s k := Fn.coord s k
  isX := Rel.isX
  witW v := { onFunction := fun _ f => Fn.wit v f, onRelation := fun _ r => PEmpty.elim r }
  satSort := Rel.sat
  sat_def := fun _ _ => rfl
  markC j := Fn.markC j.1
  vtx v := Rel.vtx v
  isRet := Rel.isRet

variable {P}

/-- A sample with its Corollary 6.16 family and the saturation bound. -/
structure Ctx (W : WorkingScheme K S) (P : StationaryPrescription K S W) where
  μ : Cardinal.{u}
  Sm : Sample83G W P μ
  AR : ApproximateRetraction K S W Sm.M.hμ Sm.M.X Sm.M.Y Sm.M.incl
  κ : Cardinal.{u}

/-- A padded order of size `μ` contains an increasing copy of the initial ordinal of `μ`
(Definition: "Padding means that the order has a well-ordered subset of its own cardinality",
aec.tex 3343). -/
theorem padEmb {X : Type u} [LinearOrder X] (hX : IsPadded X) {μ : Cardinal.{u}} (hμ : #X = μ) :
    Nonempty (μ.ord.ToType ↪o X) := by
  subst hμ
  obtain ⟨s, hs, hwf⟩ := hX.padded
  have : WellFoundedLT s := ⟨hwf.apply⟩
  have h1 : Cardinal.ord #X ≤ Ordinal.type (α := s) (· < ·) := by
    rw [← hs]; exact Cardinal.ord_le_type _
  rw [← Ordinal.type_toType (Cardinal.ord #X)] at h1
  obtain ⟨f⟩ := Ordinal.type_le_iff'.1 h1
  exact ⟨(OrderEmbedding.ofStrictMono (fun a => (f a : X)) fun a b h => f.map_rel_iff.2 h)⟩

namespace Ctx

open scoped Classical

variable (C : Ctx W P)

abbrev Occ := Occurrence K S (W.asSystem C.Sm.M.hμ C.Sm.M.Y)
abbrev V (v : S.Vertex) := ((W.asSystem C.Sm.M.hμ C.Sm.M.Y).obj v).carrier
abbrev Car := C.Occ ⊕ (C.Sm.Z.α ⊕ ((C.Sm.J.α ⊕ₗ C.Sm.Wo.α) ⊕ (C.AR.index ⊕ C.κ.out)))

def occ (o : C.Occ) : C.Car := Sum.inl o
def cZ (z : C.Sm.Z.α) : C.Car := Sum.inr (Sum.inl z)
def cL (x : C.Sm.J.α ⊕ₗ C.Sm.Wo.α) : C.Car := Sum.inr (Sum.inr (Sum.inl x))
def cJ (j : C.Sm.J.α) : C.Car := C.cL (toLex (Sum.inl j))
def ix (i : C.AR.index) : C.Car := Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
def se (a : C.κ.out) : C.Car := Sum.inr (Sum.inr (Sum.inr (Sum.inr a)))
noncomputable def dflt : C.Car := C.cZ (Classical.arbitrary _)

theorem occ_inj : Function.Injective C.occ := Sum.inl_injective
theorem cZ_inj : Function.Injective C.cZ := Sum.inr_injective.comp Sum.inl_injective
theorem cL_inj : Function.Injective C.cL :=
  Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inl_injective)
theorem cJ_inj : Function.Injective C.cJ :=
  C.cL_inj.comp (toLex.injective.comp Sum.inl_injective)
theorem ix_inj : Function.Injective C.ix :=
  Sum.inr_injective.comp (Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inl_injective))
theorem se_inj : Function.Injective C.se :=
  Sum.inr_injective.comp (Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inr_injective))

theorem occ_v_inj {v : S.Vertex} {n : ℕ} {ys zs : Fin n → C.V v}
    (h : (fun i => C.occ ⟨v, ys i⟩) = fun i => C.occ ⟨v, zs i⟩) : ys = zs := by
  funext i
  have := C.occ_inj (congrFun h i)
  simpa using this

/-- The tuple consists of occurrences at vertex `v`. -/
def AtV (v : S.Vertex) {n : ℕ} (xs : Fin n → C.Car) : Prop :=
  ∃ ys : Fin n → C.V v, xs = fun i => C.occ ⟨v, ys i⟩

variable (fs : W.template.FiniteSupport) {ft : FixedTerms fs}

/-- The vertex LS witness structures (3352). -/
@[instance_reducible]
noncomputable def ws (v : S.Vertex) : (LS83.lsW K).Structure (C.V v) :=
  LS83.witStr (fun A => chosenHull ((W.asSystem C.Sm.M.hμ C.Sm.M.Y).inK v) A)

/-- Chosen representing labels (3347 "For each element of a chart choose a representing label
and its finite list of positions"). -/
noncomputable def repJ (v : S.Vertex) (x : ((W.asSystem C.Sm.M.hμ C.Sm.M.X).obj v).carrier) :
    EMTerm (fs.Lab v) (fs.arity v) C.Sm.J.α :=
  (fs.realize_surjective v ((C.Sm.eJ v).symm x)).choose
noncomputable def repZ (v : S.Vertex) (y : C.V v) : EMTerm (fs.Lab v) (fs.arity v) C.Sm.Z.α :=
  (fs.realize_surjective v ((C.Sm.eZ v).symm y)).choose
noncomputable def repL (v : S.Vertex) (y : C.V v) :
    EMTerm (fs.Lab v) (fs.arity v) (C.Sm.J.α ⊕ₗ C.Sm.Wo.α) :=
  (fs.realize_surjective v ((C.Sm.eL v).symm (C.Sm.toL.onVertex v y))).choose

/-- The representation of an occurrence in chart `s`, as a label and positions in the carrier. -/
noncomputable def repData (s : Fin 3) (o : C.Occ) :
    Option (Σ l : fs.Lab o.1, Fin (fs.arity o.1 l) → C.Car) :=
  if s = 0 then
    (if h : ∃ x, o.2 = C.Sm.M.incl.onVertex o.1 x then
      some ⟨(C.repJ fs o.1 h.choose).label, C.cJ ∘ (C.repJ fs o.1 h.choose).pos⟩ else none)
  else if s = 1 then some ⟨(C.repZ fs o.1 o.2).label, C.cZ ∘ (C.repZ fs o.1 o.2).pos⟩
  else some ⟨(C.repL fs o.1 o.2).label, C.cL ∘ (C.repL fs o.1 o.2).pos⟩

theorem repData_zero (v : S.Vertex) (x : ((W.asSystem C.Sm.M.hμ C.Sm.M.X).obj v).carrier) :
    C.repData fs 0 ⟨v, C.Sm.M.incl.onVertex v x⟩ =
      some ⟨(C.repJ fs v x).label, C.cJ ∘ (C.repJ fs v x).pos⟩ := by
  have h : ∃ x', C.Sm.M.incl.onVertex v x = C.Sm.M.incl.onVertex v x' := ⟨x, rfl⟩
  rw [repData, ite_eq_left rfl, dite_eq_left h]
  rw [show h.choose = x from ((C.Sm.M.incl.onVertex v).injective h.choose_spec).symm]

/-- Coordinate functions (3347 "coordinate functions have default values outside their arity"). -/
noncomputable def coordO (s : Fin 3) (k : ℕ) (o : C.Occ) : C.Car :=
  match C.repData fs s o with
  | some ⟨l, c⟩ => if hk : k < fs.arity o.1 l then c ⟨k, hk⟩ else C.occ o
  | none => C.occ o

noncomputable def coordF (s : Fin 3) (k : ℕ) (m : C.Car) : C.Car :=
  if h : ∃ o, m = C.occ o then C.coordO fs s k h.choose else m

theorem coordF_occ (s : Fin 3) (k : ℕ) (o : C.Occ) :
    C.coordF fs s k (C.occ o) = C.coordO fs s k o := by
  have h : ∃ o', C.occ o = C.occ o' := ⟨o, rfl⟩
  rw [coordF, dite_eq_left h]
  rw [show h.choose = o from (C.occ_inj h.choose_spec).symm]

/-- The chart evaluation maps (3346). -/
noncomputable def evJ (v : S.Vertex) (l : fs.Lab v)
    (p : {pos : Fin (fs.arity v l) → C.Sm.J.α // StrictMono pos}) : C.Car :=
  C.occ ⟨v, C.Sm.M.incl.onVertex v (C.Sm.eJ v (fs.realize v ⟨l, p.1, p.2⟩))⟩
noncomputable def evZ (v : S.Vertex) (l : fs.Lab v)
    (p : {pos : Fin (fs.arity v l) → C.Sm.Z.α // StrictMono pos}) : C.Car :=
  C.occ ⟨v, C.Sm.eZ v (fs.realize v ⟨l, p.1, p.2⟩)⟩
noncomputable def evalF (s : Fin 2) (v : S.Vertex) (l : fs.Lab v)
    (xs : Fin (fs.arity v l) → C.Car) : C.Car :=
  if s = 0 then
    (if h : ∃ p : {pos : Fin (fs.arity v l) → C.Sm.J.α // StrictMono pos}, xs = C.cJ ∘ p.1 then
      C.evJ fs v l h.choose else C.dflt)
  else
    (if h : ∃ p : {pos : Fin (fs.arity v l) → C.Sm.Z.α // StrictMono pos}, xs = C.cZ ∘ p.1 then
      C.evZ fs v l h.choose else C.dflt)

/-- The retraction evaluation (3348). -/
noncomputable def retF (v : S.Vertex) (xs : Fin 2 → C.Car) : C.Car :=
  if h : ∃ p : C.AR.index × C.V v, xs = ![C.ix p.1, C.occ ⟨v, p.2⟩] then
    C.occ ⟨v, C.Sm.M.incl.onVertex v ((C.AR.retr h.choose.1).onVertex v h.choose.2)⟩
  else C.dflt

/-- Interpretation of the function symbols. -/
noncomputable def funMapF : ∀ {n : ℕ}, Fn (W := W) fs n → (Fin n → C.Car) → C.Car
  | _, .tau v f, xs => if h : C.AtV v xs then
      C.occ ⟨v, Language.Structure.funMap f h.choose⟩ else C.dflt
  | _, .ret v, xs => C.retF v xs
  | _, .eval s v l, xs => C.evalF fs s v l xs
  | _, .coord s k, xs => C.coordF fs s k (xs 0)
  | _, .wit v f, xs => if h : C.AtV v xs then
      C.occ ⟨v, @Language.Structure.funMap _ _ (C.ws v) _ f h.choose⟩ else C.dflt
  | _, .markC j, _ => if hj : j < P.n then
      C.occ (C.Sm.M.b ((C.Sm.M.realEq.trans (P.arity C.Sm.M.hμ C.Sm.M.X)).symm ⟨j, hj⟩)) else C.dflt

/-- The chart sorts. -/
def inChart (s : Fin 3) (m : C.Car) : Prop :=
  if s = 0 then m ∈ Set.range C.cJ else if s = 1 then m ∈ Set.range C.cZ else m ∈ Set.range C.cL

/-- The chart orders. -/
def ltC (s : Fin 3) (a b : C.Car) : Prop :=
  if s = 0 then ∃ a' b', a = C.cJ a' ∧ b = C.cJ b' ∧ a' < b'
  else if s = 1 then ∃ a' b', a = C.cZ a' ∧ b = C.cZ b' ∧ a' < b'
  else ∃ a' b', a = C.cL a' ∧ b = C.cL b' ∧ a' < b'

/-- Interpretation of the relation symbols. -/
def relMapF : ∀ {n : ℕ}, Rel (W := W) fs n → (Fin n → C.Car) → Prop
  | _, .tau v r, xs => ∃ ys : _ → C.V v, xs = (fun i => C.occ ⟨v, ys i⟩) ∧
      Language.Structure.RelMap r ys
  | _, .mark, xs => ∃ k, xs 0 = C.occ (C.Sm.M.b k)
  | _, .isChart s, xs => C.inChart s (xs 0)
  | _, .repTag s v l, xs => ∃ y : C.V v, xs 0 = C.occ ⟨v, y⟩ ∧
      ∃ c, C.repData fs s ⟨v, y⟩ = some ⟨l, c⟩
  | _, .isX, xs => ∃ v x, xs 0 = C.occ ⟨v, C.Sm.M.incl.onVertex v x⟩
  | _, .sat, xs => xs 0 ∈ Set.range C.se
  | _, .chartLt s, xs => C.ltC s (xs 0) (xs 1)
  | _, .vtx v, xs => ∃ y : C.V v, xs 0 = C.occ ⟨v, y⟩
  | _, .isRet, xs => xs 0 ∈ Set.range C.ix

/-- The expanded sample. -/
@[instance_reducible]
noncomputable def str : (lang (W := W) fs).Structure C.Car where
  funMap f xs := C.funMapF fs f xs
  RelMap r xs := C.relMapF fs r xs

theorem repData_one (o : C.Occ) :
    C.repData fs 1 o = some ⟨(C.repZ fs o.1 o.2).label, C.cZ ∘ (C.repZ fs o.1 o.2).pos⟩ := by
  rw [repData, ite_eq_right (by decide), ite_eq_left rfl]

theorem repData_two (o : C.Occ) :
    C.repData fs 2 o = some ⟨(C.repL fs o.1 o.2).label, C.cL ∘ (C.repL fs o.1 o.2).pos⟩ := by
  rw [repData, ite_eq_right (by decide), ite_eq_right (by decide)]

theorem coordO_some {s : Fin 3} {o : C.Occ} {l : fs.Lab o.1} {c : Fin (fs.arity o.1 l) → C.Car}
    (h : C.repData fs s o = some ⟨l, c⟩) (k : ℕ) :
    C.coordO fs s k o = if hk : k < fs.arity o.1 l then c ⟨k, hk⟩ else C.occ o := by
  rw [coordO, h]

theorem sat_eq : @SampleLangData83G.sat _ _ W P R (data P R fs ft) C.Car (C.str fs) = C.κ := by
  change #{x : C.Car // C.relMapF fs Rel.sat ![x]} = C.κ
  simp only [relMapF, Matrix.cons_val_zero]
  exact (Cardinal.mk_range_eq C.se C.se_inj).trans (Cardinal.mk_out C.κ)

/-- **The expanded sample satisfies the clauses of `Expands`** (3346-3358). -/
theorem expands_str (sJ : OrderSat83.OrderSaturated C.κ C.Sm.J.α)
    (sZ : OrderSat83.OrderSaturated C.κ C.Sm.Z.α) (sW : OrderSat83.OrderSaturated C.κ C.Sm.Wo.α) :
    @SampleLangData83G.ExpandsBy _ _ W P R (data P R fs ft) C.Car (C.str fs) C.μ C.Sm := by
  let _ := C.str fs
  have hsat := C.sat_eq (R := R) (ft := ft) fs
  refine ⟨C.occ, C.occ_inj, ?_, ?_, by rw [hsat]; exact sJ, by rw [hsat]; exact sZ,
    by rw [hsat]; exact sW, ?_, ⟨C.cJ, C.cZ, C.cL, C.cJ_inj, C.cZ_inj, C.cL_inj, fun j => rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨C.ws, ?_, ?_⟩, ⟨C.AR, C.ix, C.ix_inj, ?_, fun x => ?_⟩,
    fun j => ?_, fun v x => ?_⟩
  · intro v n fn xs
    show C.occ _ = C.funMapF fs (Fn.tau v fn) (fun i => C.occ ⟨v, xs i⟩)
    have h : C.AtV v (fun i => C.occ ⟨v, xs i⟩) := ⟨xs, rfl⟩
    rw [funMapF, dite_eq_left h, ← C.occ_v_inj h.choose_spec]
  · intro v n rl xs
    show _ ↔ C.relMapF fs (Rel.tau v rl) (fun i => C.occ ⟨v, xs i⟩)
    rw [relMapF]
    exact ⟨fun h => ⟨xs, rfl, h⟩, fun ⟨ys, hys, h⟩ => by rwa [C.occ_v_inj hys]⟩
  · intro y
    show C.relMapF fs Rel.mark ![y] ↔ _
    simp only [relMapF, Matrix.cons_val_zero]
  · intro x
    show C.inChart 0 (![x] 0) ↔ _
    simp [inChart]
  · intro x
    show C.inChart 1 (![x] 0) ↔ _
    simp [inChart]
  · intro x
    show C.inChart 2 (![x] 0) ↔ _
    simp [inChart]
  · intro a b
    show C.ltC 0 (![C.cJ a, C.cJ b] 0) (![C.cJ a, C.cJ b] 1) ↔ _
    simp [ltC, C.cJ_inj.eq_iff]
  · intro a b
    show C.ltC 1 (![C.cZ a, C.cZ b] 0) (![C.cZ a, C.cZ b] 1) ↔ _
    simp [ltC, C.cZ_inj.eq_iff]
  · intro a b
    show C.ltC 2 (![C.cL a, C.cL b] 0) (![C.cL a, C.cL b] 1) ↔ _
    simp [ltC, C.cL_inj.eq_iff]
  · intro v l pos h
    show C.evalF fs 0 v l (C.cJ ∘ pos) = _
    have hh : ∃ p : {pos : Fin (fs.arity v l) → C.Sm.J.α // StrictMono pos},
        C.cJ ∘ pos = C.cJ ∘ p.1 := ⟨⟨pos, h⟩, rfl⟩
    unfold evalF
    rw [ite_eq_left rfl, dite_eq_left hh]
    rw [show hh.choose = ⟨pos, h⟩ from
      Subtype.ext (funext fun i => C.cJ_inj (congrFun hh.choose_spec i)).symm]
    rfl
  · intro v l pos h
    show C.evalF fs 1 v l (C.cZ ∘ pos) = _
    have hh : ∃ p : {pos : Fin (fs.arity v l) → C.Sm.Z.α // StrictMono pos},
        C.cZ ∘ pos = C.cZ ∘ p.1 := ⟨⟨pos, h⟩, rfl⟩
    unfold evalF
    rw [ite_eq_right (by decide), dite_eq_left hh]
    rw [show hh.choose = ⟨pos, h⟩ from
      Subtype.ext (funext fun i => C.cZ_inj (congrFun hh.choose_spec i)).symm]
    rfl
  · intro y
    show C.relMapF fs Rel.isX ![y] ↔ _
    simp only [relMapF, Matrix.cons_val_zero]
  · intro v x
    have hd := C.repData_zero fs v x
    refine ⟨C.repJ fs v x, ⟨_, by simp, _, hd⟩, fun k => ?_, fun k hk => ?_,
      (fs.realize_surjective v _).choose_spec⟩
    · change C.coordF fs 0 k (C.occ _) = _
      rw [C.coordF_occ, C.coordO_some fs hd]; exact dite_eq_left k.isLt
    · change C.coordF fs 0 k (C.occ _) = _
      rw [C.coordF_occ, C.coordO_some fs hd]; exact dite_eq_right (not_lt.2 hk)
  · intro v y
    have hd := C.repData_one fs ⟨v, y⟩
    refine ⟨C.repZ fs v y, ⟨_, by simp, _, hd⟩, fun k => ?_, fun k hk => ?_,
      (fs.realize_surjective v _).choose_spec⟩
    · change C.coordF fs 1 k (C.occ _) = _
      rw [C.coordF_occ, C.coordO_some fs hd]; exact dite_eq_left k.isLt
    · change C.coordF fs 1 k (C.occ _) = _
      rw [C.coordF_occ, C.coordO_some fs hd]; exact dite_eq_right (not_lt.2 hk)
  · intro v y
    have hd := C.repData_two fs ⟨v, y⟩
    refine ⟨C.repL fs v y, ⟨_, by simp, _, hd⟩, fun l hl => ?_, fun k => ?_, fun k hk => ?_,
      (fs.realize_surjective v _).choose_spec⟩
    · -- REPAIR OF STUB DECOMPOSITION (Dec 9): the tag is the chosen label (3347)
      obtain ⟨y', hy', c, hc⟩ := hl
      have e := C.occ_inj (show C.occ ⟨v, y⟩ = C.occ ⟨v, y'⟩ by simpa using hy')
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      subst e
      rw [hd] at hc
      exact (congrArg Sigma.fst (Option.some.inj hc)).symm
    · change C.coordF fs 2 k (C.occ _) = _
      rw [C.coordF_occ, C.coordO_some fs hd]; exact dite_eq_left k.isLt
    · change C.coordF fs 2 k (C.occ _) = _
      rw [C.coordF_occ, C.coordO_some fs hd]; exact dite_eq_right (not_lt.2 hk)
  · intro v
    exact LS83.lsClosed_lsStrCh _
  · intro v n fn xs
    show C.occ _ = C.funMapF fs (Fn.wit v fn) (fun i => C.occ ⟨v, xs i⟩)
    have h : C.AtV v (fun i => C.occ ⟨v, xs i⟩) := ⟨xs, rfl⟩
    rw [funMapF, dite_eq_left h, ← C.occ_v_inj h.choose_spec]
  · intro i v y
    show C.retF v ![C.ix i, C.occ ⟨v, y⟩] = _
    have hh : ∃ p : C.AR.index × C.V v, ![C.ix i, C.occ ⟨v, y⟩] = ![C.ix p.1, C.occ ⟨v, p.2⟩] :=
      ⟨(i, y), rfl⟩
    rw [retF, dite_eq_left hh]
    have e1 : hh.choose.1 = i := (C.ix_inj (by simpa using congrFun hh.choose_spec 0)).symm
    have e2 : hh.choose.2 = y := by
      have := C.occ_inj (show C.occ ⟨v, y⟩ = C.occ ⟨v, hh.choose.2⟩ by
        simpa using congrFun hh.choose_spec 1)
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
      exact this.symm
    rw [e1, e2]
  · show C.relMapF fs Rel.isRet ![x] ↔ _
    simp only [relMapF, Matrix.cons_val_zero]
  · show C.funMapF fs (Fn.markC j.1) _ = _
    rw [funMapF, dite_eq_left j.2]
  · show C.relMapF fs (Rel.vtx v) ![x] ↔ _
    simp only [relMapF, Matrix.cons_val_zero]

/-- REPAIR OF STUB DECOMPOSITION (Dec 9): the fixed data of `X` and `Y` agree in the expanded sample
(`DDEval`; Definition 5.2(2), aec.tex 2103; aec.tex 4072), from the agreement in the sample. -/
theorem ddEval_str (hdd : ∀ j : ft.ι, C.Sm.M.incl.onVertex (ft.vtx j)
      (C.Sm.eJ (ft.vtx j) (fs.realize _ (ft.term j))) = C.Sm.eZ (ft.vtx j) (fs.realize _ (ft.term j))) :
    @SampleLangData83G.DDEval _ _ W P R (data P R fs ft) C.Car (C.str fs) := by
  intro j
  show C.evalF fs 0 _ _ _ = C.evalF fs 1 _ _ _
  have h0 : ∃ p : {pos : Fin (fs.arity (ft.vtx j) (ft.lab0 j)) → C.Sm.J.α // StrictMono pos},
      (fun a => (Fin.cast (ft.arity0 j) a).elim0 : _ → C.Car) = C.cJ ∘ p.1 :=
    ⟨⟨fun a => (Fin.cast (ft.arity0 j) a).elim0, fun a => (Fin.cast (ft.arity0 j) a).elim0⟩,
      funext fun a => (Fin.cast (ft.arity0 j) a).elim0⟩
  have h1 : ∃ p : {pos : Fin (fs.arity (ft.vtx j) (ft.lab0 j)) → C.Sm.Z.α // StrictMono pos},
      (fun a => (Fin.cast (ft.arity0 j) a).elim0 : _ → C.Car) = C.cZ ∘ p.1 :=
    ⟨⟨fun a => (Fin.cast (ft.arity0 j) a).elim0, fun a => (Fin.cast (ft.arity0 j) a).elim0⟩,
      funext fun a => (Fin.cast (ft.arity0 j) a).elim0⟩
  unfold evalF
  rw [ite_eq_left rfl, dite_eq_left h0, ite_eq_right (by decide), dite_eq_left h1]
  show C.occ ⟨_, C.Sm.M.incl.onVertex _ (C.Sm.eJ _ (fs.realize _ ⟨_, h0.choose.1, h0.choose.2⟩))⟩ =
    C.occ ⟨_, C.Sm.eZ _ (fs.realize _ ⟨_, h1.choose.1, h1.choose.2⟩)⟩
  rw [ft.eq_term j ⟨_, h0.choose.1, h0.choose.2⟩ rfl, ft.eq_term j ⟨_, h1.choose.1, h1.choose.2⟩ rfl,
    hdd j]

end Ctx
end SampleExp83

/-- **The fixed expansion of the samples, any scheme** (proof of Lemma 8.3, aec.tex 3346-3358):
"Expand a sample by sorts for the orders and charts, chart evaluation maps, the inclusions, and the
mark. ... Include a sort of retraction indices and an evaluation function for a family r_i: Y → X
from Corollary 6.16. ... Finally include finitary LS witness functions for the underlying
K-vertices. ... This is one fixed set-sized finitary expansion." From high samples (the output of
`infra_83_samples_high_general`) to the language bundle `SampleLang83G`.
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): the expansion half of
`infra_83_samples_language_general`.
interpretation (proof): the admissible structures are exactly the expanded samples
(`SampleLangData83G.Expands`); at a demand κ the sample is taken at saturation κ' = max κ ℵ₀ and
expanded on "occurrences of Y + Z + (J + W) + retraction indices + κ' saturation points"; the
distinguished sequence is indexed by `Z` with slot 0 the chart `Z` and slot 1 (`retSlot`) distinct
retraction indices through `#Z = μ = #index` (3361 "a long ordinal-indexed sequence bundling an
increasing sequence in each order sort and a sequence of distinct retraction indices"). -/
theorem infra_83_sample_expansion_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (fs : W.template.FiniteSupport) (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))
    (ft : FixedTerms fs) (hN : DDFixedAt DD N ft)
    (hS : ∀ κ θ : Cardinal.{u}, ℵ₀ ≤ κ → ∃ μ ∈ R, θ ≤ μ ∧ κ < μ ∧ ∃ Sm : Sample83G W P μ,
      OrderSat83.OrderSaturated κ Sm.J.α ∧ OrderSat83.OrderSaturated κ Sm.Z.α ∧
      OrderSat83.OrderSaturated κ Sm.Wo.α ∧
      Nonempty (ApproximateRetraction K S W Sm.M.hμ Sm.M.X Sm.M.Y Sm.M.incl) ∧
      (∀ j : ft.ι, Sm.M.incl.onVertex (ft.vtx j) (Sm.eJ (ft.vtx j) (fs.realize _ (ft.term j))) =
        Sm.eZ (ft.vtx j) (fs.realize _ (ft.term j))) ∧
      Sm.PresBy N) :
    ∃ SL : SampleLang83G W P R, DDFixedAt DD SL.pres SL.ft := by
  classical
  refine ⟨SampleLang83G.mk (SampleExp83.data P R fs ft)
    (fun M _ =>
      (∃ μ ∈ R, ∃ Sm : Sample83G W P μ,
        (SampleExp83.data P R fs ft).ExpandsBy M μ Sm ∧ Sm.PresBy N) ∧
      (SampleExp83.data P R fs ft).DDEval M)
    (fun κ => ?_)
    (fun _ _ h => by
      obtain ⟨μ, hμ, Sm, hBy, -⟩ := h.1
      exact ⟨μ, hμ, Sm, hBy⟩)
    N (fun _ _ h => h.2)
    (fun DD' hSL harr' M _ hAdm =>
      infra_83_sample_dd_host_general (SampleExp83.data P R fs ft) N harr' hSL (M := M) hAdm.1), hN⟩
  obtain ⟨μ, hμR, -, hκμ, Sm, sJ, sZ, sW, ⟨AR⟩, hdd, hPres⟩ :=
    hS (max κ ℵ₀) 0 (le_max_right _ _)
  let C : SampleExp83.Ctx W P := ⟨μ, Sm, AR, max κ ℵ₀⟩
  -- REPAIR OF STUB DECOMPOSITION (Dec 9): the distinguished sequence is indexed by the initial
  -- ordinal of `μ`, increasing in each chart (slots `zSlot = 0`, `jSlot = 2`, `wSlot = 3`) through
  -- the padding of `Z`, `J`, `W` (3343 "Padding means that the order has a well-ordered subset of its
  -- own cardinality"), with distinct retraction indices in slot `retSlot = 1` (3361)
  obtain ⟨fz⟩ := SampleExp83.padEmb Sm.padZ Sm.cardZ
  obtain ⟨fj⟩ := SampleExp83.padEmb Sm.padJ Sm.cardJ
  obtain ⟨fw⟩ := SampleExp83.padEmb Sm.padW Sm.cardW
  have hα : #(μ.ord.ToType) = μ := by rw [Cardinal.mk_toType, Cardinal.card_ord]
  obtain ⟨e⟩ := Cardinal.eq.1 (hα.trans (Sm.level.symm.trans AR.index_card.symm))
  let _ := C.str fs
  refine ⟨μ.ord.ToType, inferInstance, inferInstance, C.Car, C.str fs,
    ⟨⟨μ, hμR, Sm, C.expands_str R fs sJ sZ sW, hPres⟩, C.ddEval_str R fs hdd⟩, ?_, ?_,
    fun a => ![C.cZ (fz a), C.ix (e a), C.cJ (fj a), C.cL (toLex (Sum.inr (fw a)))],
    fun i => ?_, fun a i => ?_, fun a b hab i => ?_⟩
  · rw [hα]; exact (le_max_left _ _).trans hκμ.le
  · rw [C.sat_eq (ft := ft) R fs]; exact le_max_left _ _
  · fin_cases i
    · exact C.cZ_inj.comp fz.injective
    · exact C.ix_inj.comp e.injective
    · exact C.cJ_inj.comp fj.injective
    · exact (C.cL_inj.comp (toLex.injective.comp Sum.inr_injective)).comp fw.injective
  · have hJW : ∀ w j, C.cL (toLex (Sum.inr w)) ≠ C.cJ j := fun w j h =>
      Sum.inr_ne_inl (toLex.injective (C.cL_inj h))
    refine ((SampleExp83.data P R fs ft).realize_slotθ (M := C.Car) i _).2 ?_
    fin_cases i
    · exact ⟨by simp, fun _ => show C.inChart 1 _ from by simp [SampleExp83.Ctx.inChart], by simp,
        by simp⟩
    · exact ⟨by simp, by simp, by simp, fun _ => show _ ∈ Set.range C.ix from ⟨_, rfl⟩⟩
    · exact ⟨fun _ => show C.inChart 0 _ from by simp [SampleExp83.Ctx.inChart], by simp, by simp,
        by simp⟩
    · refine ⟨by simp, by simp, fun _ => ⟨show C.inChart 2 _ from by simp [SampleExp83.Ctx.inChart],
        show ¬ C.inChart 0 _ from by
          simp only [SampleExp83.Ctx.inChart, ite_true]; exact fun ⟨j, hj⟩ => hJW _ j hj.symm⟩,
        by simp⟩
  · refine ((SampleExp83.data P R fs ft).realize_slotρ (M := C.Car) i _ _).2 ?_
    fin_cases i
    · exact ⟨by simp, fun _ => show C.ltC 1 _ _ from by
        simp only [SampleExp83.Ctx.ltC]; exact ⟨_, _, rfl, rfl, fz.strictMono hab⟩, by simp⟩
    · exact ⟨by simp, by simp, by simp⟩
    · exact ⟨fun _ => show C.ltC 0 _ _ from by
        simp only [SampleExp83.Ctx.ltC]; exact ⟨_, _, rfl, rfl, fj.strictMono hab⟩, by simp, by simp⟩
    · exact ⟨by simp, by simp, fun _ => show C.ltC 2 _ _ from by
        simp only [SampleExp83.Ctx.ltC]
        exact ⟨_, _, rfl, rfl, Sum.Lex.inr_lt_inr_iff.2 (fw.strictMono hab)⟩⟩

end
end AEC
end

/-! ### From infra_83_ra_exhaust_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Removing the arity restriction: exhausting lists of uniformly bounded horizontal arity.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The inclusion of finite suborders `s ⊆ t` of `I`. -/
def finsetIncl83 {I : Type u} [LinearOrder I] {s t : Finset I} (h : s ⊆ t) :
    {x // x ∈ s} ↪o {x // x ∈ t} :=
  OrderEmbedding.ofStrictMono (fun x => ⟨x.1, h x.2⟩) (fun _ _ hab => hab)

instance instNonemptyIdx83 {I : Type u} [LinearOrder I] (s : OCol83.Idx I) :
    Nonempty {x // x ∈ s.1} :=
  s.2.to_subtype

/-- **Exhausting lists** (proof of Lemma 8.3, aec.tex 3388-3390): "Choose nested bounded lists
exhausting Y_H in countably many steps. They may be chosen so that at each step every entry uses at
most a fixed finite number of horizontal indices: increase a cardinal bound cofinally to λ and the
finite index-arity bound at the same time. Every term has finite arity. Include also full
enumerations of small vertex witness models for finite index sets in the corresponding bounded part
of H. Their enumerated entries still have uniformly finite horizontal arity per entry, independently
of term depth." Stage `n` has size below `#I`, its entries have horizontal support at most `q n`
(`Template83G.HorizSupport`), and the vertex witness models (values of `F^b` on finite suborders)
are each enumerated inside one stage (`StageCover83`).
Bounded stages use `Template83G.smallF` (values of `F^b` on finite suborders are bounded) and
`EvalCol83G.hTL` (`ℵ₀ < #I`); countable cofinality is `hcof`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): second piece of
`infra_83_remove_arity_general`. -/
theorem infra_83_ra_exhaust_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc)
    (hLS : D.VertexLS)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    (hcof : Ordinal.cof (#I).ord = ℵ₀) :
    ∃ (α : ℕ → Type u) (c : ∀ n, α n → Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI)))
      (e : ∀ n, α n → α (n + 1)) (q : ℕ → ℕ),
      (∀ n, #(α n) < #I) ∧ (∀ n i, c (n + 1) (e n i) = c n i) ∧ (∀ o, ∃ n i, c n i = o) ∧
      (∀ n i, D.HorizSupport I hI (q n) (c n i)) ∧ StageCover83 c := by
  classical
  have : Finite S.Vertex := S.vertexFinite
  have hω : ℵ₀ < #I := (D.hTL _ hI).1
  obtain ⟨κ, hκ, hsmall⟩ := D.smallF I hI
  -- the pieces: the elements supported in a finite suborder `J` (the image of `F^b(J)`)
  let Piece : Finset I → Set (Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) := fun J =>
    {o | ∃ (_ : Nonempty {x // x ∈ J}), ∃ x, D.eY I hI o.1
      ((D.F.onOrder (OrderEmbedding.subtype (· ∈ J))).onVertex (Sum.inr o.1) x) = o.2}
  have hPcard : ∀ J, #(Piece J) ≤ max ℵ₀ κ := by
    intro J
    by_cases hJ : J.Nonempty
    · have : Nonempty {x // x ∈ J} := hJ.to_subtype
      have hsub : Piece J ⊆ Set.range (fun p : Σ v, ((D.F.present {x // x ∈ J}).obj (Sum.inr v)).carrier =>
          (⟨p.1, D.eY I hI p.1 ((D.F.onOrder (OrderEmbedding.subtype (· ∈ J))).onVertex
            (Sum.inr p.1) p.2)⟩ : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI)))) := by
        rintro ⟨v, y⟩ ⟨_, x, hx⟩
        exact ⟨⟨v, x⟩, by simp only at hx ⊢; rw [hx]⟩
      refine (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_range_le.trans ?_)
      rw [Cardinal.mk_sigma]
      refine (Cardinal.sum_le_sum _ (fun _ => κ) (fun v => hsmall J v)).trans ?_
      rw [Cardinal.sum_const']
      exact (mul_le_mul' ((Cardinal.lt_aleph0_of_finite _).le.trans (le_max_left _ _))
        (le_max_right _ _)).trans (Cardinal.mul_eq_self (le_max_left _ _)).le
    · have h0 : #(Piece J) = 0 :=
        Cardinal.mk_eq_zero_iff.2 ⟨fun ⟨o, ⟨⟨x⟩, _⟩⟩ => hJ ⟨x.1, x.2⟩⟩
      rw [h0]
      exact zero_le
  -- 3388: an exhaustion of `I` by countably many sets of size below `#I` (countable cofinality)
  obtain ⟨A, hAk, hAs, hAc⟩ := exists_countable_set_exhaustion (X := I) rfl hω.le hcof
  obtain ⟨hNk, hNs, hNJ⟩ := infra_83_nested_lists hω (max_lt hω hκ) A
    (monotone_nat_of_le_succ hAs) hAc hAk Piece hPcard
  refine ⟨fun n => ↥(nestedList83 A Piece n), fun n i => i.1, fun n i => ⟨i.1, hNs n i.2⟩,
    fun n => n, hNk, fun n i => rfl, fun o => ?_, fun n i => ?_, ?_⟩
  · -- exhaustion: every element has finite support (3387 "Every term has finite arity")
    obtain ⟨s, hne, y, hy⟩ := D.finitary I hI o
    have ho : o ∈ Piece s := ⟨hne, y, by rw [hy]; exact Language.Equiv.apply_symm_apply _ _⟩
    obtain ⟨n, hn⟩ := hNJ s
    exact ⟨n, ⟨o, hn ho⟩, rfl⟩
  · -- entries of stage `n` use at most `n` horizontal indices (3389)
    obtain ⟨⟨J, hJA, hJc⟩, hne, x, hx⟩ := Set.mem_iUnion.1 i.2
    unfold Template83G.HorizSupport
    exact ⟨J, hne, hJc, x, hx⟩
  · -- 3390: the vertex witness models `F^b(s)` over finite `s`, each inside one stage
    intro v
    let Sys : DirectedSystem K.τ :=
      { ι := OCol83.Idx I
        nonempty := ⟨⟨{Classical.arbitrary I}, Finset.singleton_nonempty _⟩⟩
        rel := fun s t => s.1 ⊆ t.1
        refl := fun s => Finset.Subset.refl _
        trans := fun h1 h2 => h1.trans h2
        directed := fun s t => ⟨OCol83.up s t, Finset.subset_union_left, Finset.subset_union_right⟩
        obj := fun s => (D.F.present {x // x ∈ s.1}).obj (Sum.inr v)
        map := fun {s t} hst => (D.F.onOrder (finsetIncl83 hst)).onVertex (Sum.inr v)
        map_refl := fun s => by
          ext x
          have e : finsetIncl83 (Finset.Subset.refl s.1) = (OrderIso.refl _).toOrderEmbedding :=
            RelEmbedding.ext fun _ => rfl
          show (D.F.onOrder (finsetIncl83 (Finset.Subset.refl s.1))).onVertex (Sum.inr v) x = x
          rw [e]
          exact D.F.onOrder_id _ x
        map_trans := fun {s t w} h1 h2 => by
          ext x
          have e : finsetIncl83 (h1.trans h2) = (finsetIncl83 h1).trans (finsetIncl83 h2) :=
            RelEmbedding.ext fun _ => rfl
          show (D.F.onOrder (finsetIncl83 (h1.trans h2))).onVertex (Sum.inr v) x = _
          rw [e]
          exact D.F.onOrder_comp _ _ _ x }
    let g : ∀ j : OCol83.Idx I, (Sys.obj j).carrier ↪[K.τ]
        ((W.asSystem (D.hT.1 hI) (D.Y I hI)).obj v).carrier := fun j =>
      (D.eY I hI v).toEmbedding.comp
        ((D.F.onOrder (OrderEmbedding.subtype (· ∈ j.1))).onVertex (Sum.inr v))
    refine ⟨Sys, g, fun j => (D.F.present _).inK _, fun hjk => (D.F.onOrder _).onVertex_strong _,
      fun j => K.strong_trans _ _ ((D.F.onOrder _).onVertex_strong _)
        (strong_equiv83 ((D.F.present I).inK _) _), fun {j k} hjk => ?_, fun a => ?_, fun j => ?_⟩
    · ext y
      have e : OrderEmbedding.subtype (· ∈ j.1) =
          (finsetIncl83 hjk).trans (OrderEmbedding.subtype (· ∈ k.1)) :=
        RelEmbedding.ext fun _ => rfl
      show D.eY I hI v ((D.F.onOrder (OrderEmbedding.subtype (· ∈ k.1))).onVertex (Sum.inr v)
        ((D.F.onOrder (finsetIncl83 hjk)).onVertex (Sum.inr v) y)) =
        D.eY I hI v ((D.F.onOrder (OrderEmbedding.subtype (· ∈ j.1))).onVertex (Sum.inr v) y)
      rw [e]
      exact (congrArg (D.eY I hI v) (D.F.onOrder_comp _ _ _ y)).symm
    · obtain ⟨s, ⟨x0⟩, y, hy⟩ := D.finitary I hI ⟨v, a⟩
      refine ⟨⟨s, ⟨x0.1, x0.2⟩⟩, y, ?_⟩
      show D.eY I hI v _ = a
      exact (congrArg (D.eY I hI v) hy).trans (Language.Equiv.apply_symm_apply _ _)
    · obtain ⟨n, hn⟩ := hNJ j.1
      exact ⟨n, fun y => ⟨⟨_, hn ⟨inferInstance, y, rfl⟩⟩, rfl⟩⟩

end
end AEC
end

/-! ### From infra_83_samples_language_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: The samples and their language.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, "The samples and their language", 3341-3358): "Let F be the template
of C. At arbitrarily high closed input levels choose a pair X = F(J) ≤ Y, Y ≃ F(Z), with Y
all-dominated over X + b. ... Expand a sample by sorts for the orders and charts, chart evaluation
maps, the inclusions, and the mark. ... This is one fixed set-sized finitary expansion."
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): restated from a trivially true support stub to a stage of the general `Template83G` (`Lemma83GeneralStages`). -/
theorem infra_83_samples_language_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) (hfix : DDFixedPres W DD) :
    ∃ SL : SampleLang83G W P R, DDFixedAt DD SL.pres SL.ft := by
  -- REPAIR OF STUB DECOMPOSITION (Dec 8 night): split into the samples and the expansion
  -- REPAIR OF STUB DECOMPOSITION (Dec 9): with fixed distinguished data (Definition 5.2(2), aec.tex
  -- 2103; aec.tex 4072; `DDFixedPres`)
  obtain ⟨fs, N, ft, hN, hS⟩ := infra_83_samples_high_general W P hpack harr hiso hTA hcompIso hElig R hR hfix
  exact infra_83_sample_expansion_general W P hpack harr hiso hTA hcompIso hElig R hR fs N ft hN hS

end
end AEC
end

/-! ### From infra_83_remove_arity_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Removing the arity restriction.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, "Removing the arity restriction", 3387-3393): "Consequently every
bounded tuple of Y_H, with no arity restriction, has this property. Thus Y_H is all-dominated."
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): restated from a trivially true support stub to a stage of the general `Template83G` (`Lemma83GeneralStages`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): proved from five pieces following
3387-3393: the target `V` (`infra_83_ra_target_general`), exhausting lists of uniformly bounded
horizontal arity with the vertex witness models (`_ra_exhaust_`), the recursion of Proposition 7.5
(`_ra_step_`), the union arrow (`_ra_union_`) and the pull-back of isolation (`_ra_pullback_`). The
levels carry `hRA : RemoveArityLevels83 W P R` (3363 "a sufficiently closed input size λ"),
supplied in `infra_83_values_general`. -/
theorem infra_83_remove_arity_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc)
    (hLS : D.VertexLS) (hBA : D.BoundedArity hLS) (hRA : RemoveArityLevels83 W P R) :
    D.AllDom hLS := by
  intro I _ _ _ hI
  have hμR := D.hTR hI
  obtain ⟨V, g, hg, b', hAllV, hGal⟩ :=
    infra_83_ra_target_general W P hpack harr hiso hTA hcompIso hElig R hR D hLS hBA hRA I hI
  obtain ⟨α, c, e, q, hcard, hce, hcov, hq, hSC⟩ :=
    infra_83_ra_exhaust_general W P hpack harr hiso hTA hcompIso hElig R hR D hLS I hI (hRA.1 _ hμR)
  -- the mark is finite (`hmarkC`), hence bounded
  have hb : #(D.bIdx I hI) < #I := by
    obtain ⟨em, -⟩ := D.hmarkC I hI
    have : Finite (D.bIdx I hI) := Finite.of_equiv _ em.symm
    exact lt_of_lt_of_le (Cardinal.lt_aleph0_of_finite _) (D.hTL _ hI).1.le
  -- "At each step the whole new list, the preceding list, and b satisfy the isolation
  -- conclusion already proved"
  have hisoN := fun n => (hBA I hI).2 (q n) (α n) (c n) (hcard n) (hq n)
  obtain ⟨d, hd, hGd⟩ := infra_83_ra_step_general W hpack (D.hT.1 hI) (D.X I hI) (D.Y I hI) V
    (D.incl I hI) (hLS.1 I hI).1 g hg (D.b I hI) b' hb c e hcard hce hisoN hGal
  obtain ⟨h, hh, hcomp, hbm⟩ := infra_83_ra_union_general W hpack (D.hT.1 hI) (D.X I hI)
    (D.Y I hI) V (D.incl I hI) (hLS.1 I hI).1 g hg (D.b I hI) b' c e hcard hce hcov hSC d hd hGd
  exact infra_83_ra_pullback_general W hpack (D.hT.1 hI) (hRA.2.2 _ (D.hT.1 hI) hμR) (D.X I hI)
    (D.Y I hI) V (D.incl I hI) (hLS.1 I hI).1 g hg (D.b I hI) b' h hh hcomp hbm hb hAllV

end
end AEC
end
