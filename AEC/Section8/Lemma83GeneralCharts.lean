module

public import AEC.Section8.infra_83_chart_order_general
public import AEC.Section8.OrderColimit83
public import AEC.Section8.HullColorsFormula83

/-!
# Lemma 8.3, any scheme: the chart orders of the evaluation (definitions)

aec.tex 3362-3366: "Let H be a well-order of a sufficiently closed input size λ, and evaluate the
extracted term data on H. Write the resulting chart orders as J_H, W_H, Z_H ... The increasing
distinguished sequences pad the chart orders." The extracted colours `Hc.c` are realized by the
witness bundles `Hull83.witB Hc.hJ k`; `G t k` is the chart sort of kind `t` in the term hull of
the witness bundle of size `k + 1`, with transitions the shared hull maps (`Hull83.hullMap`, by
coherence `Hc.hcoh`); the chart order on an order `I` is the shared colimit `OCol83.Col` over the
nonempty finite subsets of `I`, with order maps `OCol83.colMap`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the definitional part of
`infra_83_eval_template_general`, reusing `Hull83` and `OCol83` unchanged.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL)

theorem emb_rel1 {L : FirstOrder.Language.{u, u}} {M N : Type u} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) (r : L.Relations 1) (x : M) :
    Language.Structure.RelMap r ![f x] ↔ Language.Structure.RelMap r ![x] := by
  have h := f.map_rel r ![x]
  rwa [show f ∘ ![x] = ![f x] from by ext i; fin_cases i; rfl] at h

theorem emb_rel2 {L : FirstOrder.Language.{u, u}} {M N : Type u} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) (r : L.Relations 2) (x y : M) :
    Language.Structure.RelMap r ![f x, f y] ↔ Language.Structure.RelMap r ![x, y] := by
  have h := f.map_rel r ![x, y]
  rwa [show f ∘ ![x, y] = ![f x, f y] from by ext i; fin_cases i <;> rfl] at h

/-- The witness bundle realizing the colour at arity `k + 1`. -/
noncomputable abbrev wit (k : ℕ) := Hull83.witB Hc.hJ k

/-- The term hull of the witness bundle of size `k + 1`. -/
abbrev HullK (k : ℕ) : Type u := Hull83.Hull (L := SL.L) (wit Hc k).v

/-- The chart sort of kind `t` in the hull of size `k + 1`. -/
abbrev G (t : Fin 3) (k : ℕ) : Type u :=
  {x : HullK Hc k // SL.InK t (Hull83.hullVal (wit Hc k).v x)}

open scoped Classical in
/-- The chart order, pulled back from the admissible witness structure
(`infra_83_chart_order_general`). -/
noncomputable instance instLinearOrderG (t : Fin 3) (k : ℕ) : LinearOrder (G Hc t k) :=
  have := infra_83_chart_order_general SL (wit Hc k).M (wit Hc k).mem t
  @LinearOrder.lift' _ _ (linearOrderOfSTO (fun a b : {x : (wit Hc k).M // SL.InK t x} =>
      SL.LtK t a.1 b.1))
    (fun x : G Hc t k => (⟨Hull83.hullVal (wit Hc k).v x.1, x.2⟩ : {x : (wit Hc k).M // SL.InK t x}))
    (fun x y h => Subtype.ext (Hull83.hullVal_injective _ (congrArg Subtype.val h)))

theorem lt_iff (t : Fin 3) (k : ℕ) (x y : G Hc t k) :
    x < y ↔ SL.LtK t (Hull83.hullVal (wit Hc k).v x.1) (Hull83.hullVal (wit Hc k).v y.1) :=
  Iff.rfl

theorem tp (k l : ℕ) (e : Fin (k + 1) ↪o Fin (l + 1)) :
    Hull83.tpCode (L := SL.L) (wit Hc k).v = Hull83.tpCode ((wit Hc l).v ∘ Prod.map e id) :=
  Hull83.tpPieceB_tp Hc.hJ Hc.hcoh e

/-- The hull map along `e` as an `L`-embedding into the bigger witness structure. -/
noncomputable def hm {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) :
    HullK Hc k ↪[SL.L] (wit Hc l).M :=
  (Hull83.hullEmb (wit Hc l).v).comp (Hull83.hullMapEmb (Prod.map e id) (tp Hc k l e))

theorem inK_hullMap {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (t : Fin 3) (x : HullK Hc k) :
    SL.InK t (Hull83.hullVal (wit Hc l).v (Hull83.hullMap (Prod.map e id) (tp Hc k l e) x)) ↔
      SL.InK t (Hull83.hullVal (wit Hc k).v x) := by
  have h1 : ∀ r, Language.Structure.RelMap r
      ![Hull83.hullVal (wit Hc l).v (Hull83.hullMap (Prod.map e id) (tp Hc k l e) x)] ↔
      Language.Structure.RelMap r ![Hull83.hullVal (wit Hc k).v x] := fun r =>
    (emb_rel1 (hm Hc e) r x).trans (emb_rel1 (Hull83.hullEmb (wit Hc k).v) r x).symm
  unfold SampleLangData83G.InK
  rw [h1, h1]

/-- The transition maps of the chart sorts (shared hull maps). -/
noncomputable def hG (t : Fin 3) {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) : G Hc t k ↪o G Hc t l :=
  OrderEmbedding.ofStrictMono
    (fun x => ⟨Hull83.hullMap (Prod.map e id) (tp Hc k l e) x.1, (inK_hullMap Hc e t x.1).2 x.2⟩)
    (fun x y hxy => by
      rw [lt_iff] at hxy ⊢
      exact (emb_rel2 (hm Hc e) _ x.1 y.1).trans
        (emb_rel2 (Hull83.hullEmb (wit Hc k).v) _ x.1 y.1).symm |>.2 hxy)

theorem hG_id (t : Fin 3) (k : ℕ) (p : G Hc t k) : hG Hc t (idEmb (α := Fin (k + 1))) p = p :=
  Subtype.ext (Hull83.hullMap_id _ (tp Hc k k idEmb) p.1)

theorem hG_comp (t : Fin 3) {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1))
    (f : Fin (l + 1) ↪o Fin (m + 1)) (p : G Hc t k) :
    hG Hc t (e.trans f) p = hG Hc t f (hG Hc t e p) :=
  Subtype.ext (Hull83.hullMap_comp (Prod.map e id) (Prod.map f id) (tp Hc k l e) (tp Hc l m f)
    (tp Hc k m (e.trans f)) p.1).symm

/-- The slot of kind `t` of the distinguished sequence. -/
def slot (t : Fin 3) : Fin SL.r := ![SL.jSlot, SL.zSlot, SL.wSlot] t

/-- The slot entries are chart positions (3366 "The increasing distinguished sequences pad the
chart orders"; the colours record `slotθ`, `Hc.hθ`). -/
theorem inK_slot (t : Fin 3) (k : ℕ) (a : Fin (k + 1)) :
    SL.InK t ((wit Hc k).v (a, slot t)) := by
  have h := (SL.realize_slotθ (slot t) ((wit Hc k).v (a, slot t))).1
    (Hull83.witB_realize Hc.hJ Hc.hθ k a (slot t))
  fin_cases t
  · exact ⟨h.1 rfl, fun h' => by simp at h'⟩
  · exact ⟨h.2.1 rfl, fun h' => by simp at h'⟩
  · exact ⟨(h.2.2.1 rfl).1, fun _ => (h.2.2.1 rfl).2⟩

/-- The slot entry at position `a` as an element of the chart sort. -/
noncomputable def slotEl (t : Fin 3) (k : ℕ) (a : Fin (k + 1)) : G Hc t k :=
  ⟨Quotient.mk _ (Language.Term.var (a, slot t)), inK_slot Hc t k a⟩

instance (t : Fin 3) (k : ℕ) : Nonempty (G Hc t k) := ⟨slotEl Hc t k 0⟩

/-- **The chart orders of the evaluation**: `Ch 0 I = J_I`, `Ch 1 I = Z_I`, `Ch 2 I = W_I`. -/
abbrev Ch (t : Fin 3) (I : Type u) [LinearOrder I] : Type u :=
  OCol83.Col (OCol83.phiH (H := G Hc t) (hG Hc t) I) (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I)

noncomputable instance instLOCh (t : Fin 3) (I : Type u) [LinearOrder I] : LinearOrder (Ch Hc t I) :=
  OCol83.instLinearOrderCol (OCol83.phiH (hG Hc t) I) (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I)

instance instNeCh (t : Fin 3) (I : Type u) [LinearOrder I] [Nonempty I] : Nonempty (Ch Hc t I) :=
  OCol83.instNonemptyCol (OCol83.phiH (hG Hc t) I) (OCol83.phiH_comp (hG Hc t) (hG_comp Hc t) I)

/-- The order maps of the chart orders. -/
noncomputable def chMap (t : Fin 3) {I I' : Type u} [LinearOrder I] [LinearOrder I'] (f : I ↪o I') :
    Ch Hc t I ↪o Ch Hc t I' :=
  OCol83.colMap (hG Hc t) (hG_id Hc t) (hG_comp Hc t) f


/-- The inclusions of the evaluation on the values of the old template `F` (3364
"X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)"; 3368 "X_H → Y_H → L_H componentwise strong over
X_H → L_H"): `ι : F(J_I) → F(Z_I)` and `λ : F(Z_I) → F(J_I + W_I)` with `λ ∘ ι = F(inl)`. -/
structure XYTrans83G (Hc : Hulls83G SL) : Type (u + 1) where
  ι : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex),
    ((W.template.present (Ch Hc 0 I)).obj v).carrier ↪[K.τ]
      ((W.template.present (Ch Hc 1 I)).obj v).carrier
  lam : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex),
    ((W.template.present (Ch Hc 1 I)).obj v).carrier ↪[K.τ]
      ((W.template.present (Ch Hc 0 I ⊕ₗ Ch Hc 2 I)).obj v).carrier
  ι_strong : ∀ (I : Type u) [LinearOrder I] [Nonempty I] v, K.Strong (ι I v)
  lam_strong : ∀ (I : Type u) [LinearOrder I] [Nonempty I] v, K.Strong (lam I v)
  ι_edge : ∀ (I : Type u) [LinearOrder I] [Nonempty I] {i j : S.Vertex} (h : S.specified i j),
    (ι I j).comp ((W.template.present (Ch Hc 0 I)).edge h) =
      ((W.template.present (Ch Hc 1 I)).edge h).comp (ι I i)
  lam_edge : ∀ (I : Type u) [LinearOrder I] [Nonempty I] {i j : S.Vertex} (h : S.specified i j),
    (lam I j).comp ((W.template.present (Ch Hc 1 I)).edge h) =
      ((W.template.present (Ch Hc 0 I ⊕ₗ Ch Hc 2 I)).edge h).comp (lam I i)
  ι_nat : ∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J]
    (f : I ↪o J) v x,
    ι J v ((W.template.onOrder (chMap Hc 0 f)).onVertex v x) =
      (W.template.onOrder (chMap Hc 1 f)).onVertex v (ι I v x)
  lam_ι : ∀ (I : Type u) [LinearOrder I] [Nonempty I] v x,
    lam I v (ι I v x) =
      (W.template.onOrder (sumLexEmbedLeftIncl (Ch Hc 0 I) (Ch Hc 2 I))).onVertex v x

/-- The doubled-shape system of the pair template at `I`: base copy `F(J_I)`, extension copy
`F(Z_I)`, edge the inclusion `ι_I` (any-scheme form of `pairPresent83`). -/
noncomputable def FbPresent (Hc : Hulls83G SL) (XY : XYTrans83G Hc)
    (I : Type u) [LinearOrder I] [Nonempty I] : SystemObject K S.doubled where
  obj
    | Sum.inl v => (W.template.present (Ch Hc 0 I)).obj v
    | Sum.inr v => (W.template.present (Ch Hc 1 I)).obj v
  inK
    | Sum.inl v => (W.template.present (Ch Hc 0 I)).inK v
    | Sum.inr v => (W.template.present (Ch Hc 1 I)).inK v
  edge {i j} h :=
    match i, j, h with
    | Sum.inl i, Sum.inr j, h => by
        have : i = j := h
        subst this
        exact XY.ι I i
    | Sum.inl i, Sum.inl j, h => (W.template.present (Ch Hc 0 I)).edge h
    | Sum.inr i, Sum.inr j, h => (W.template.present (Ch Hc 1 I)).edge h
    | Sum.inr _, Sum.inl _, h => False.elim h
  edge_strong {i j} h :=
    match i, j, h with
    | Sum.inl i, Sum.inr j, h => by
        have : i = j := h
        subst this
        exact XY.ι_strong I i
    | Sum.inl i, Sum.inl j, h => (W.template.present (Ch Hc 0 I)).edge_strong h
    | Sum.inr i, Sum.inr j, h => (W.template.present (Ch Hc 1 I)).edge_strong h
    | Sum.inr _, Sum.inl _, h => False.elim h

/-- The order maps of the pair template (any-scheme form of `pairOnOrder83`). -/
noncomputable def FbOnOrder (Hc : Hulls83G SL) (XY : XYTrans83G Hc)
    {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J] (f : I ↪o J) :
    SystemArrow K S.doubled (FbPresent Hc XY I) (FbPresent Hc XY J) where
  onVertex
    | Sum.inl v => (W.template.onOrder (chMap Hc 0 f)).onVertex v
    | Sum.inr v => (W.template.onOrder (chMap Hc 1 f)).onVertex v
  onVertex_strong
    | Sum.inl v => (W.template.onOrder (chMap Hc 0 f)).onVertex_strong v
    | Sum.inr v => (W.template.onOrder (chMap Hc 1 f)).onVertex_strong v
  comm {i j} h :=
    match i, j, h with
    | Sum.inl i, Sum.inr j, h => by
        have : i = j := h
        subst this
        ext x
        exact (XY.ι_nat I J f i x).symm
    | Sum.inl i, Sum.inl j, h => (W.template.onOrder (chMap Hc 0 f)).comm h
    | Sum.inr i, Sum.inr j, h => (W.template.onOrder (chMap Hc 1 f)).comm h
    | Sum.inr _, Sum.inl _, h => False.elim h

/-- **The pair template `F^b`** (any-scheme form of `pairTemplate83`): values `F(J_I) → F(Z_I)`,
order maps `F(J_f)`, `F(Z_f)`. Functoriality from `infra_83_colMap_functor` and the template
laws of `W.template`. -/
noncomputable def Fb (Hc : Hulls83G SL) (XY : XYTrans83G Hc)
    (hfun : (∀ (I : Type u) [LinearOrder I],
        chMap Hc 0 (OrderIso.refl I).toOrderEmbedding = (OrderIso.refl _).toOrderEmbedding ∧
        chMap Hc 1 (OrderIso.refl I).toOrderEmbedding = (OrderIso.refl _).toOrderEmbedding) ∧
      (∀ (I I' I'' : Type u) [LinearOrder I] [LinearOrder I'] [LinearOrder I'']
        (f : I ↪o I') (g : I' ↪o I''),
        chMap Hc 0 (f.trans g) = (chMap Hc 0 f).trans (chMap Hc 0 g) ∧
        chMap Hc 1 (f.trans g) = (chMap Hc 1 f).trans (chMap Hc 1 g))) :
    TermTemplate K S.doubled where
  present I _ _ := FbPresent Hc XY I
  onOrder f := FbOnOrder Hc XY f
  onOrder_id
    | Sum.inl v, x => by
        have := congrArg (fun e => (W.template.onOrder e).onVertex v x) (hfun.1 _).1
        exact (show _ = _ from this).trans (W.template.onOrder_id v x)
    | Sum.inr v, x => by
        have := congrArg (fun e => (W.template.onOrder e).onVertex v x) (hfun.1 _).2
        exact (show _ = _ from this).trans (W.template.onOrder_id v x)
  onOrder_comp f g
    | Sum.inl v, x => by
        have := congrArg (fun e => (W.template.onOrder e).onVertex v x) (hfun.2 _ _ _ f g).1
        exact this.trans (W.template.onOrder_comp _ _ v x)
    | Sum.inr v, x => by
        have := congrArg (fun e => (W.template.onOrder e).onVertex v x) (hfun.2 _ _ _ f g).2
        exact this.trans (W.template.onOrder_comp _ _ v x)

/-- The edge of the pair template is the inclusion. -/
theorem Fb_edge (Hc : Hulls83G SL) (XY : XYTrans83G Hc) hfun
    (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex) x :
    ((Fb Hc XY hfun).present I).edge
      (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x = XY.ι I v x := rfl

end Charts83G
end AEC
