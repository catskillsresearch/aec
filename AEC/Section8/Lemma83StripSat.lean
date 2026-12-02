module

public import AEC.Section6.FreshStripGeneral
public import AEC.Section8.OrderSat83
public import AEC.Section5.SingleModelScheme
public import AEC.Section8.Lemma83Samples

@[expose] public section

/-!
# Lemma 8.3: order saturation of the enlargement `J + W`

The sample of Lemma 8.3 lives on `L = F(J + W)`: the strip `W` is inserted into `J` at a genuine gap
`(A, Aᶜ)` (paper: "Insert into `J` a fresh convex strip"; a gap exists in a `κ`-order-saturated `J`,
`ℵ₀ < κ`, by `OrderSat83.infra_83_exists_gap`).  The sample orders must be `κ`-order-saturated.  Here the
enlargement `A + W + Aᶜ` is shown `κ`-saturated whenever `J` and `W` are.
-/

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}

section

variable {X W Y : Type u} [LinearOrder X] [LinearOrder W] [LinearOrder Y]

theorem stripSum_cases (a : X ⊕ₗ (W ⊕ₗ Y)) :
    (∃ x, a = Sum.inlₗ x) ∨ (∃ w, a = Sum.inrₗ (Sum.inlₗ w)) ∨ (∃ y, a = Sum.inrₗ (Sum.inrₗ y)) := by
  cases h : ofLex a with
  | inl x => exact Or.inl ⟨x, eq_inlₗ h⟩
  | inr z =>
    have hz := eq_inrₗ h
    cases h' : ofLex z with
    | inl w => exact Or.inr (Or.inl ⟨w, by rw [hz, eq_inlₗ h']⟩)
    | inr y => exact Or.inr (Or.inr ⟨y, by rw [hz, eq_inrₗ h']⟩)

/-- **Saturation of a three-piece sum.**  The left piece realizes the cuts with a nonempty upper
side, the right piece those with a nonempty lower side, and the strip every cut. -/
theorem infra_83_stripSum_saturated {κ : Cardinal.{u}}
    (hX : ∀ A B : Set X, #A < κ → #B < κ → B.Nonempty → (∀ a ∈ A, ∀ b ∈ B, a < b) →
      ∃ x, (∀ a ∈ A, a < x) ∧ ∀ b ∈ B, x < b)
    (hY : ∀ A B : Set Y, #A < κ → #B < κ → A.Nonempty → (∀ a ∈ A, ∀ b ∈ B, a < b) →
      ∃ y, (∀ a ∈ A, a < y) ∧ ∀ b ∈ B, y < b)
    (hW : OrderSat83.OrderSaturated κ W) :
    OrderSat83.OrderSaturated κ (X ⊕ₗ (W ⊕ₗ Y)) := by
  intro A B hA hB hAB
  have hinl : Function.Injective (Sum.inlₗ : X → X ⊕ₗ (W ⊕ₗ Y)) := fun a b h => by
    simpa using h
  have hinW : Function.Injective
      (fun w : W => (Sum.inrₗ (Sum.inlₗ w) : X ⊕ₗ (W ⊕ₗ Y))) := fun a b h => by
    simpa using h
  have hinY : Function.Injective
      (fun y : Y => (Sum.inrₗ (Sum.inrₗ y) : X ⊕ₗ (W ⊕ₗ Y))) := fun a b h => by
    simpa using h
  by_cases hBL : ∃ l, (Sum.inlₗ l : X ⊕ₗ (W ⊕ₗ Y)) ∈ B
  · obtain ⟨l0, hl0⟩ := hBL
    -- everything below `inl l0` is on the left
    have hAl : ∀ a ∈ A, ∃ l, a = Sum.inlₗ l := by
      intro a ha
      rcases stripSum_cases a with ⟨x, hx⟩ | ⟨w, hw⟩ | ⟨y, hy⟩
      · exact ⟨x, hx⟩
      · have := hAB a ha _ hl0
        rw [hw] at this
        exact absurd this (not_lt_of_ge (Sum.Lex.inl_le_inr _ _))
      · have := hAB a ha _ hl0
        rw [hy] at this
        exact absurd this (not_lt_of_ge (Sum.Lex.inl_le_inr _ _))
    set A' : Set X := (Sum.inlₗ : X → X ⊕ₗ (W ⊕ₗ Y)) ⁻¹' A with hA'
    set B' : Set X := (Sum.inlₗ : X → X ⊕ₗ (W ⊕ₗ Y)) ⁻¹' B with hB'
    obtain ⟨x, hxA, hxB⟩ := hX A' B' ((Cardinal.mk_preimage_of_injective _ _ hinl).trans_lt hA)
      ((Cardinal.mk_preimage_of_injective _ _ hinl).trans_lt hB) ⟨l0, hl0⟩
      (fun a ha b hb => (Sum.Lex.inl_lt_inl_iff).mp (hAB _ ha _ hb))
    refine ⟨Sum.inlₗ x, fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨l, rfl⟩ := hAl a ha
      exact (Sum.Lex.inl_lt_inl_iff).mpr (hxA l ha)
    · rcases stripSum_cases b with ⟨l, rfl⟩ | ⟨w, rfl⟩ | ⟨y, rfl⟩
      · exact (Sum.Lex.inl_lt_inl_iff).mpr (hxB l hb)
      · exact Sum.Lex.inl_lt_inr _ _
      · exact Sum.Lex.inl_lt_inr _ _
  · push Not at hBL
    by_cases hAR : ∃ r, (Sum.inrₗ (Sum.inrₗ r) : X ⊕ₗ (W ⊕ₗ Y)) ∈ A
    · obtain ⟨r0, hr0⟩ := hAR
      have hBr : ∀ b ∈ B, ∃ r, b = Sum.inrₗ (Sum.inrₗ r) := by
        intro b hb
        rcases stripSum_cases b with ⟨x, hx⟩ | ⟨w, hw⟩ | ⟨y, hy⟩
        · exact absurd (hx ▸ hb) (hBL x)
        · have := hAB _ hr0 b hb
          rw [hw] at this
          exact absurd ((Sum.Lex.inr_lt_inr_iff).mp this) Sum.Lex.not_inr_lt_inl
        · exact ⟨y, hy⟩
      set A' : Set Y := (fun y : Y => (Sum.inrₗ (Sum.inrₗ y) : X ⊕ₗ (W ⊕ₗ Y))) ⁻¹' A with hA'
      set B' : Set Y := (fun y : Y => (Sum.inrₗ (Sum.inrₗ y) : X ⊕ₗ (W ⊕ₗ Y))) ⁻¹' B with hB'
      obtain ⟨y, hyA, hyB⟩ := hY A' B' ((Cardinal.mk_preimage_of_injective _ _ hinY).trans_lt hA)
        ((Cardinal.mk_preimage_of_injective _ _ hinY).trans_lt hB) ⟨r0, hr0⟩
        (fun a ha b hb => (Sum.Lex.inr_lt_inr_iff).mp ((Sum.Lex.inr_lt_inr_iff).mp
          (hAB _ ha _ hb)))
      refine ⟨Sum.inrₗ (Sum.inrₗ y), fun a ha => ?_, fun b hb => ?_⟩
      · rcases stripSum_cases a with ⟨l, rfl⟩ | ⟨w, rfl⟩ | ⟨r, rfl⟩
        · exact Sum.Lex.inl_lt_inr _ _
        · exact (Sum.Lex.inr_lt_inr_iff).mpr (Sum.Lex.inl_lt_inr _ _)
        · exact (Sum.Lex.inr_lt_inr_iff).mpr ((Sum.Lex.inr_lt_inr_iff).mpr (hyA r ha))
      · obtain ⟨r, rfl⟩ := hBr b hb
        exact (Sum.Lex.inr_lt_inr_iff).mpr ((Sum.Lex.inr_lt_inr_iff).mpr (hyB r hb))
    · push Not at hAR
      set A' : Set W := (fun w : W => (Sum.inrₗ (Sum.inlₗ w) : X ⊕ₗ (W ⊕ₗ Y))) ⁻¹' A with hA'
      set B' : Set W := (fun w : W => (Sum.inrₗ (Sum.inlₗ w) : X ⊕ₗ (W ⊕ₗ Y))) ⁻¹' B with hB'
      obtain ⟨w, hwA, hwB⟩ := hW A' B' ((Cardinal.mk_preimage_of_injective _ _ hinW).trans_lt hA)
        ((Cardinal.mk_preimage_of_injective _ _ hinW).trans_lt hB)
        (fun a ha b hb => (Sum.Lex.inl_lt_inl_iff).mp ((Sum.Lex.inr_lt_inr_iff).mp
          (hAB _ ha _ hb)))
      refine ⟨Sum.inrₗ (Sum.inlₗ w), fun a ha => ?_, fun b hb => ?_⟩
      · rcases stripSum_cases a with ⟨l, rfl⟩ | ⟨v, rfl⟩ | ⟨r, rfl⟩
        · exact Sum.Lex.inl_lt_inr _ _
        · exact (Sum.Lex.inr_lt_inr_iff).mpr ((Sum.Lex.inl_lt_inl_iff).mpr (hwA v ha))
        · exact absurd ha (hAR r)
      · rcases stripSum_cases b with ⟨l, rfl⟩ | ⟨v, rfl⟩ | ⟨r, rfl⟩
        · exact absurd hb (hBL l)
        · exact (Sum.Lex.inr_lt_inr_iff).mpr ((Sum.Lex.inl_lt_inl_iff).mpr (hwB v hb))
        · exact (Sum.Lex.inr_lt_inr_iff).mpr (Sum.Lex.inl_lt_inr _ _)

end

/-- **Saturation of the enlargement `J + W`** (Lemma 8.3, the sample order `J + W`): if `J` and the
strip `W` are `κ`-order-saturated, so is `A + W + Aᶜ` for every cut `(A, Aᶜ)` (lower set `A`). -/
theorem infra_83_stripSum_of_saturated {κ : Cardinal.{u}} {J W : Type u} [LinearOrder J]
    [LinearOrder W] (hJ : OrderSat83.OrderSaturated κ J) (hW : OrderSat83.OrderSaturated κ W)
    {A : Set J} (hA : IsLowerSet A) : OrderSat83.OrderSaturated κ (GapSum J A W) := by
  refine infra_83_stripSum_saturated ?_ ?_ hW
  · intro S B hS hB hBne hSB
    obtain ⟨b0, hb0⟩ := hBne
    obtain ⟨x, hxA, hxB⟩ := hJ (Subtype.val '' S) (Subtype.val '' B)
      ((Cardinal.mk_image_le).trans_lt hS) ((Cardinal.mk_image_le).trans_lt hB)
      (by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact hSB a ha b hb)
    have hxc : x ∈ A := hA (hxB _ ⟨b0, hb0, rfl⟩).le b0.2
    exact ⟨⟨x, hxc⟩, fun a ha => hxA _ ⟨a, ha, rfl⟩, fun b hb => hxB _ ⟨b, hb, rfl⟩⟩
  · intro S B hS hB hSne hSB
    obtain ⟨a0, ha0⟩ := hSne
    obtain ⟨x, hxA, hxB⟩ := hJ (Subtype.val '' S) (Subtype.val '' B)
      ((Cardinal.mk_image_le).trans_lt hS) ((Cardinal.mk_image_le).trans_lt hB)
      (by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact hSB a ha b hb)
    have hxc : x ∉ A := fun hx => a0.2 (hA (hxA _ ⟨a0, ha0, rfl⟩).le hx)
    exact ⟨⟨x, hxc⟩, fun a ha => hxA _ ⟨a, ha, rfl⟩, fun b hb => hxB _ ⟨b, hb, rfl⟩⟩

/-- Order saturation transfers along an order isomorphism. -/
theorem OrderSat83_of_orderIso {κ : Cardinal.{u}} {α β : Type u} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (h : OrderSat83.OrderSaturated κ α) : OrderSat83.OrderSaturated κ β := by
  intro A B hA hB hAB
  obtain ⟨x, hx1, hx2⟩ := h (e.symm '' A) (e.symm '' B)
    ((Cardinal.mk_image_le).trans_lt hA) ((Cardinal.mk_image_le).trans_lt hB)
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact e.symm.lt_iff_lt.2 (hAB a ha b hb))
  refine ⟨e x, fun a ha => ?_, fun b hb => ?_⟩
  · have := hx1 (e.symm a) ⟨a, ha, rfl⟩
    simpa using e.lt_iff_lt.2 this
  · have := hx2 (e.symm b) ⟨b, hb, rfl⟩
    simpa using e.lt_iff_lt.2 this

/-- **The saturation demand of a sample** (Lemma 8.3: "Choose the sample with order saturation
above `λ`. Extend the partial matches to embeddings of the entire orders `J_H`, `W_H` into the
respective sample orders"): the base order `J` and the strip `W = J⁺ ∖ J` of the sample order
`J⁺ = J + W` are `κ`-order-saturated, where `W` is the convex complement of `emb[J]`, and the strip
carries an increasing copy `w : J ↪o J⁺` of `J` (Lemma 8.3: "take a long ordinal-indexed sequence
bundling an increasing sequence in each order sort"; the sorts are `J`, `Z` and `W`, so `W` must
contain increasing sequences indexed like those of `J`). The strip sits in a genuine gap of `J`
(paper: "Insert into `J` a fresh convex strip"): there is a `κ`-gap `(A, Aᶜ)` of `J` (`IsGap κ A`:
every set of fewer than `κ` points of `A` is bounded in `A`, every such set of `Aᶜ` bounded below in
`Aᶜ`; in particular `A` has no maximum and `Aᶜ` no minimum), with `emb[A] < W < emb[Aᶜ]`. -/
def StripSat83 (κ : Cardinal.{u}) {J Jp : Type u} [LinearOrder J] [LinearOrder Jp]
    (emb : J ↪o Jp) : Prop :=
  OrderSat83.OrderSaturated κ J ∧ ∃ W : Set Jp, IsConvexRegion W ∧
    (∀ y, y ∈ Set.range emb ∨ y ∈ W) ∧ Disjoint (Set.range emb) W ∧
    OrderSat83.OrderSaturated κ W ∧ (∃ w : J ↪o Jp, ∀ j, w j ∈ W) ∧
    ∃ A : Set J, OrderSat83.IsGap κ A ∧ ∀ y ∈ W, (∀ a ∈ A, emb a < y) ∧ ∀ b, b ∉ A → y < emb b


theorem StripSat83.mono {κ κ' : Cardinal.{u}} (hle : κ ≤ κ') {J Jp : Type u} [LinearOrder J]
    [LinearOrder Jp] {emb : J ↪o Jp} (h : StripSat83 κ' emb) : StripSat83 κ emb := by
  obtain ⟨hJ, W, hW, hcov, hdisj, hsat, hw⟩ := h
  obtain ⟨hw, A, hA, hAW⟩ := hw
  exact ⟨hJ.mono hle, W, hW, hcov, hdisj, hsat.mono hle, hw, A, hA.mono hle, hAW⟩

section Strip

open Cardinal

/-- **The saturated padded dense strip of Lemma 8.3.**  Above any infinite `κ`, a level `μ` (a strong
limit above `κ`) carries a dense `κ`-order-saturated padded order `W` of size `μ` with countably
many disjoint convex substrips `V n`, each of size `μ`, and a copy `ι` of the fibers
`ℕ ×ₗ lvlOrder μ` with the `n`-th block inside `V n`.  This is the "further order `W`, padded dense,
with many disjoint convex substrips of the level size" of the proof. -/
theorem infra_83_saturated_strip {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hμ : μ.IsStrongLimit)
    (hκμ : κ < μ) :
    ∃ (W : Type u) (_ : LinearOrder W) (_ : Nonempty W), OrderSat83.OrderSaturated κ W ∧
      DenselyOrdered W ∧ #W = μ ∧ (∃ S : Set W, #S = μ ∧ S.WellFoundedOn (· < ·)) ∧
      ∃ (ι : (ℕ ×ₗ lvlOrder μ) ↪o W) (V : ℕ → Set W),
        (∀ n, IsConvexRegion (V n) ∧ #(V n) = μ) ∧ Pairwise (Function.onFun Disjoint V) ∧
        ∀ n a, ι (toLex (n, a)) ∈ V n := by
  obtain ⟨J₀, _, hJ₀, hcard₀⟩ := OrderSat83.exists_orderSaturated hκ
  have hμ0 : ℵ₀ ≤ μ := hμ.aleph0_le
  have hsucc : Order.succ κ < μ := hμ.isSuccLimit.succ_lt hκμ
  have hsmall : #J₀ < μ := hcard₀ ▸ hμ.2 hsucc
  have hne₀ : Nonempty J₀ := by
    rw [← Cardinal.mk_ne_zero_iff, hcard₀]
    exact (power_ne_zero _ two_ne_zero)
  let H := ℕ ×ₗ lvlOrder μ
  let I := WithTop H
  let W := Lex (I × J₀)
  have hH : #H = μ := by
    show #(ℕ × lvlOrder μ) = μ
    rw [mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, mk_lvlOrder hμ0]
    simp [hμ0]
  have hI : #I = μ := by
    show #(Option H) = μ
    rw [mk_option, hH]
    exact add_one_eq hμ0
  have hW : #W = μ := by
    show #(I × J₀) = μ
    rw [mk_prod, lift_id, lift_id, hI]
    exact mul_eq_left hμ0 hsmall.le (Cardinal.mk_ne_zero _)
  have hsat : OrderSat83.OrderSaturated κ W := OrderSat83.orderSaturated_lex hJ₀
  have hκ1 : (1 : Cardinal) < κ := one_lt_aleph0.trans_le hκ
  let j₀ := Classical.arbitrary J₀
  let ι : H ↪o W := OrderEmbedding.ofStrictMono (fun h => toLex ((h : I), j₀)) (fun a b hab =>
    Prod.Lex.toLex_lt_toLex.2 (Or.inl (WithTop.coe_lt_coe.2 hab)))
  let V : ℕ → Set W := fun n => {w | ∃ a : lvlOrder μ, (ofLex w).1 = ((toLex (n, a) : H) : I)}
  refine ⟨W, inferInstance, ⟨ι (toLex (0, Classical.arbitrary _))⟩, hsat, ⟨fun a b hab => ?_⟩, hW,
    ⟨Set.range ι, ?_, ?_⟩, ι, V, fun n => ⟨?_, ?_⟩, ?_, fun n a => ⟨a, rfl⟩⟩
  · obtain ⟨x, hx1, hx2⟩ := hsat {a} {b} (by simpa using hκ1) (by simpa using hκ1)
      (by simp [hab])
    exact ⟨x, hx1 a rfl, hx2 b rfl⟩
  · rw [Cardinal.mk_range_eq ι ι.injective, hH]
  · rw [Set.wellFoundedOn_range]
    have : Function.onFun (· < ·) ι = (· < · : H → H → Prop) := by
      funext a b
      exact propext ι.lt_iff_lt
    rw [this]
    exact wellFounded_lt
  · intro x hx y hy z hxz hzy
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    have hfst : ∀ p q : W, p ≤ q → (ofLex p).1 ≤ (ofLex q).1 := by
      intro p q hpq
      rcases (Prod.Lex.le_iff (x := ofLex p) (y := ofLex q)).1 hpq with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    have h1 := hfst _ _ hxz
    have h2 := hfst _ _ hzy
    rw [ha] at h1
    rw [hb] at h2
    cases hz : (ofLex z).1 with
    | none => rw [hz] at h2; exact absurd h2 (not_le_of_gt (WithTop.coe_lt_top _))
    | some h =>
      rw [hz] at h1 h2
      have h1' : (toLex (n, a) : H) ≤ h := WithTop.coe_le_coe.1 h1
      have h2' : h ≤ (toLex (n, b) : H) := WithTop.coe_le_coe.1 h2
      have hn : (ofLex h).1 = n := by
        have e1 := (Prod.Lex.le_iff (x := ofLex (toLex (n, a) : H)) (y := ofLex h)).1 h1'
        have e2 := (Prod.Lex.le_iff (x := ofLex h) (y := ofLex (toLex (n, b) : H))).1 h2'
        have e1' : n ≤ (ofLex h).1 := by
          rcases e1 with e | ⟨e, _⟩
          · exact Nat.le_of_lt e
          · exact e.le
        have e2' : (ofLex h).1 ≤ n := by
          rcases e2 with e | ⟨e, _⟩
          · exact Nat.le_of_lt e
          · exact e.le
        exact le_antisymm e2' e1'
      refine ⟨(ofLex h).2, ?_⟩
      rw [hz]
      have : h = toLex (n, (ofLex h).2) := by
        rw [← hn]; rfl
      exact congrArg (fun t : H => ((t : H) : I)) this
  · apply le_antisymm
    · exact hW ▸ Cardinal.mk_set_le _
    · rw [← mk_lvlOrder hμ0]
      refine Cardinal.mk_le_of_injective (f := fun a : lvlOrder μ => (⟨ι (toLex (n, a)), a, rfl⟩ : V n))
        (fun a b hab => ?_)
      have := ι.injective (congrArg Subtype.val hab)
      simpa using this
  · intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    rintro w ⟨a, ha⟩ ⟨b, hb⟩
    rw [ha] at hb
    have h' := WithTop.coe_injective hb
    exact hmn (Prod.mk.inj (toLex.injective h')).1

end Strip

section Sample

/-- The strip inside the enlargement `A + W + Aᶜ`. -/
def stripMid (J : Type u) [LinearOrder J] (A : Set J) (W : Type u) [LinearOrder W] :
    W → GapSum J A W := fun w => Sum.inrₗ (Sum.inlₗ w)

theorem stripMid_injective (J : Type u) [LinearOrder J] (A : Set J) (W : Type u) [LinearOrder W] :
    Function.Injective (stripMid J A W) := fun a b h => by
  simpa [stripMid] using h

theorem stripMid_convex (J : Type u) [LinearOrder J] (A : Set J) (W : Type u) [LinearOrder W]
    {S : Set W} (hS : IsConvexRegion S) : IsConvexRegion (stripMid J A W '' S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z hxz hzy
  rcases stripSum_cases z with ⟨l, rfl⟩ | ⟨w, rfl⟩ | ⟨r, rfl⟩
  · exact absurd hxz Sum.Lex.not_inr_le_inl
  · refine ⟨w, hS a ha b hb w ?_ ?_, rfl⟩
    · exact (Sum.Lex.inl_le_inl_iff).mp ((Sum.Lex.inr_le_inr_iff).mp hxz)
    · exact (Sum.Lex.inl_le_inl_iff).mp ((Sum.Lex.inr_le_inr_iff).mp hzy)
  · exact absurd ((Sum.Lex.inr_le_inr_iff).mp hzy) Sum.Lex.not_inr_le_inl

theorem stripSum_card {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (J : Type u) [LinearOrder J] (A : Set J)
    (hJ : #J = μ) (W : Type u) [LinearOrder W] (hW : #W = μ) : #(GapSum J A W) = μ := by
  apply le_antisymm
  · show #(GapLeft J A ⊕ (W ⊕ GapRight J A)) ≤ μ
    rw [Cardinal.mk_sum, Cardinal.mk_sum]
    simp only [Cardinal.lift_id]
    have hL : #(GapLeft J A) ≤ μ := hJ ▸ Cardinal.mk_subtype_le _
    have hR : #(GapRight J A) ≤ μ := hJ ▸ Cardinal.mk_subtype_le _
    calc _ ≤ μ + (μ + μ) := by gcongr; exact hW.le
      _ = μ := by rw [add_eq_self hμ, add_eq_self hμ]
  · exact hW ▸ Cardinal.mk_le_of_injective (stripMid_injective J A W)

/-- **The saturated sample of Lemma 8.3** (`infra_83_samples_strip` with a prescribed saturated
strip): over a `κ`-saturated `J` of the level size, a marked pair whose extension embeds strongly,
over the base, into `P.E(A + W + Aᶜ)`, where `(A, Aᶜ)` is a genuine gap of `J` (`OrderSat83.infra_83_exists_gap`,
from the saturation of `J`; paper: "Insert into `J` a fresh convex strip") and `W` is the padded dense
saturated strip of `infra_83_saturated_strip` (Proposition 6.15 in its presentation-invariant form).
The enlarged order is `κ`-order-saturated, as is `W`. -/
theorem infra_83_samples_saturated_strip (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {κ μ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hκμ : κ < μ) (hμ : μ ∈ infra_78_closedTail P ∩ infra_615_closed P)
    (J : Type u) [LinearOrder J] [Nonempty J] (hJ : #J = μ)
    (hsat2 : OrderSat83.OrderSaturated (Order.succ (Order.succ κ)) J)
    (W : Type u) [LinearOrder W] [Nonempty W] (hWsat : OrderSat83.OrderSaturated κ W)
    (hWd : DenselyOrdered W) (hWc : #W = μ) (hWp : ∃ S : Set W, #S = μ ∧ S.WellFoundedOn (· < ·))
    (ι : (ℕ ×ₗ lvlOrder μ) ↪o W) (V : ℕ → Set W)
    (hV : ∀ n, IsConvexRegion (V n) ∧ #(V n) = μ) (hVd : Pairwise (Function.onFun Disjoint V))
    (hVι : ∀ n a, ι (toLex (n, a)) ∈ V n) (eJW : J ↪o W) :
    ∃ M : MarkedPair K oneVertexShape P.scheme Pr, M.μ = μ ∧
      ∃ eX : Language.Embedding K.τ (P.E.obj J).carrier
          ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier,
        Function.Bijective eX ∧ K.Strong eX ∧
        (∀ (Z : Type u) [LinearOrder Z] [Nonempty Z], #Z = μ →
          Nonempty ((P.E.obj Z).carrier ≃[K.τ]
            ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier)) ∧
        ∃ (A : Set J) (W : Type u) (_ : LinearOrder W) (_ : Nonempty W)
          (emb : J ↪o GapSum J A W),
          OrderSat83.IsGap κ A ∧
          OrderSat83.OrderSaturated κ W ∧ DenselyOrdered W ∧ #W = μ ∧
          (∃ S : Set W, #S = μ ∧ S.WellFoundedOn (· < ·)) ∧
          OrderSat83.OrderSaturated κ (GapSum J A W) ∧ #(GapSum J A W) = μ ∧
          (∃ (V : ℕ → Set W), (∀ n, IsConvexRegion (V n) ∧ #(V n) = μ) ∧
            Pairwise (Function.onFun Disjoint V)) ∧
          StripSat83 κ emb ∧
          ∃ F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
              (P.E.obj (GapSum J A W)).carrier,
            K.Strong F ∧ ∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x := by
  classical
  have htail := infra_79_tail P
  have hμe : μ ∈ P.eligible := hμ.1.1
  have hcJ : Model.card (P.E.obj J) = μ := SingleModelData.card_obj_eq hμe J hJ
  let X0 : SMObject K μ := SMObject.ofModel (P.E.obj J) (P.hE J) hcJ
  have hfin : Finite (Pr.assign hμe X0).idx :=
    Finite.of_equiv _ (Pr.arity hμe X0).symm
  obtain ⟨Y, f, hf, b, hAll, hS⟩ :=
    infra_79_existence_at P ⟨htail, infra_79_retraction_pair P⟩ hμ X0
      (Pr.assign hμe X0) hfin
  let M : MarkedPair K oneVertexShape P.scheme Pr :=
    ⟨μ, hμe, X0, Y, f, hf, _, b, Equiv.refl _, hS.symm, hAll⟩
  let φ := SMObject.ofModelEquiv (P.E.obj J) (P.hE J) hcJ
  have hsX : K.Strong φ.toEmbedding := strong_of_equiv K φ (P.hE J)
  have hcY : Model.card ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit) = μ := SMObject.card Y
  have hsat : OrderSat83.OrderSaturated κ J :=
    hsat2.mono ((Order.le_succ κ).trans (Order.le_succ _))
  obtain ⟨A, hAgap'⟩ := OrderSat83.infra_83_exists_gap (Cardinal.isRegular_succ hκ) hsat2
  have hAgap : OrderSat83.IsGap κ A := hAgap'.mono (Order.le_succ κ)
  have hκ0 : (0 : Cardinal) < Order.succ κ := (aleph0_pos.trans_le hκ).trans (Order.lt_succ_of_not_isMax (not_isMax κ))
  have hAl : IsLowerSet A := hAgap.1
  have hAn : A.Nonempty := hAgap'.nonempty hκ0
  have hBn : Aᶜ.Nonempty := hAgap'.compl_nonempty hκ0
  obtain ⟨emb, hembl, hembr, hemb⟩ := infra_615_gap_transfer P hμ.2 J hJ A hAl hAn hBn W ι
  obtain ⟨F, hF, hFi⟩ := hemb _ ((M.incl.onVertex PUnit.unit).comp φ.toEmbedding)
    ((P.scheme.asSystem M.hμ M.Y).inK PUnit.unit)
    (K.strong_trans _ _ hsX (M.incl.onVertex_strong PUnit.unit)) hcY
  have hSS : StripSat83 κ emb := by
    refine ⟨hsat, Set.range (stripMid J A W), ?_, fun y => ?_, ?_, ?_⟩
    · rw [← Set.image_univ]
      exact stripMid_convex J A W (fun _ _ _ _ _ _ _ => Set.mem_univ _)
    · rcases stripSum_cases y with ⟨l, rfl⟩ | ⟨w, rfl⟩ | ⟨r, rfl⟩
      · exact Or.inl ⟨l.1, hembl l.1 l.2⟩
      · exact Or.inr ⟨w, rfl⟩
      · exact Or.inl ⟨r.1, hembr r.1 r.2⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨j, rfl⟩ ⟨w, hw⟩
      by_cases hj : j ∈ A
      · rw [hembl j hj] at hw
        simp [stripMid] at hw
      · rw [hembr j hj] at hw
        simp [stripMid] at hw
    · refine ⟨OrderSat83_of_orderIso (StrictMono.orderIso (stripMid J A W)
        (fun a b h => (Sum.Lex.inr_lt_inr_iff).mpr ((Sum.Lex.inl_lt_inl_iff).mpr h))) hWsat, ?_, ?_⟩
      · refine ⟨OrderEmbedding.ofStrictMono (fun j => stripMid J A W (eJW j)) (fun a b h => ?_),
          fun j => ⟨eJW j, rfl⟩⟩
        exact (Sum.Lex.inr_lt_inr_iff).mpr ((Sum.Lex.inl_lt_inl_iff).mpr (eJW.strictMono h))
      · refine ⟨A, hAgap, ?_⟩
        rintro _ ⟨w, rfl⟩
        refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · rw [hembl a ha]
          exact Sum.Lex.inl_lt_inr _ _
        · rw [hembr b hb]
          exact (Sum.Lex.inr_lt_inr_iff).mpr (Sum.Lex.inl_lt_inr _ _)
  refine ⟨M, rfl, φ.toEmbedding, φ.bijective, hsX, fun Z _ _ hZ => ?_,
    A, W, inferInstance, inferInstance, emb, hAgap, hWsat, hWd, hWc, hWp,
    infra_83_stripSum_of_saturated hsat hWsat hAl,
    stripSum_card (hκ.trans hκμ.le) J A hJ W hWc, ⟨V, hV, hVd⟩, hSS, F, hF, hFi⟩
  have hcat' := SingleModelData.categorical (P := P) hμe
  exact hcat'.unique_model (P.E.obj Z) _ (P.hE Z) ((P.scheme.asSystem M.hμ M.Y).inK PUnit.unit)
    (SingleModelData.card_obj_eq hμe Z hZ) hcY

/-- **Order-saturated sample orders at every eligible level** (Lemma 8.3, "Choose the
presentations sufficiently rich for any prescribed set-sized order-saturation bound").  Every
eligible level is a strong limit, so above any infinite `κ` it carries a dense
`κ`-order-saturated order of the level size with a well-ordered subset of the level size
(a padded dense order).  Combined with `infra_83_samples_strip` (any `J` of the level size) and
`OrderSat83.extend_strictMono` (the use the proof makes of saturation). -/
theorem infra_83_saturated_sample_order (P : SingleModelData K) {κ μ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hμ : μ ∈ P.eligible) (hκμ : κ < μ) :
    ∃ (J : Type u) (_ : LinearOrder J), OrderSat83.OrderSaturated κ J ∧ DenselyOrdered J ∧
      #J = μ ∧ ∃ S : Set J, #S = μ ∧ S.WellFoundedOn (· < ·) :=
  OrderSat83.exists_saturated_padded hκ hμ.1.working.strongLimit hκμ


/-- **Arbitrarily large order-saturated samples** (Lemma 8.3, "The samples and their language"
with "Choose the presentations sufficiently rich for any prescribed set-sized order-saturation
bound").  For every infinite `κ` and every bound `θ` there is a level `μ ≥ θ` of the tail
`infra_78_closedTail P ∩ infra_615_closed P` and a dense `κ`-order-saturated order `J` of size
`μ` with a well-ordered subset of size `μ`, carrying the sample of `infra_83_samples_saturated_strip`:
the strip is the saturated padded `W` of `infra_83_saturated_strip` inserted into `J`
(Proposition 6.15 in its presentation-invariant form), and the enlargement `J⁺` is `κ`-order-saturated.
This is the "arbitrarily large samples" input of the color extraction (`Hull83.coherent_colors`). -/
theorem infra_83_large_saturated_samples (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (θ : Cardinal.{u}) :
    ∃ μ : Cardinal.{u}, θ ≤ μ ∧ κ < μ ∧ μ ∈ infra_78_closedTail P ∩ infra_615_closed P ∧
    ∃ (J : Type u) (_ : LinearOrder J) (_ : Nonempty J), OrderSat83.OrderSaturated κ J ∧
      DenselyOrdered J ∧ #J = μ ∧ (∃ S : Set J, #S = μ ∧ S.WellFoundedOn (· < ·)) ∧
    ∃ M : MarkedPair K oneVertexShape P.scheme Pr, M.μ = μ ∧
      ∃ eX : Language.Embedding K.τ (P.E.obj J).carrier
          ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier,
        Function.Bijective eX ∧ K.Strong eX ∧
        (∀ (Z : Type u) [LinearOrder Z] [Nonempty Z], #Z = μ →
          Nonempty ((P.E.obj Z).carrier ≃[K.τ]
            ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier)) ∧
        ∃ (Jplus : Type u) (_ : LinearOrder Jplus) (_ : Nonempty Jplus) (emb : J ↪o Jplus)
          (strip : Set Jplus) (V : ℕ → Set Jplus),
          #Jplus = μ ∧ IsConvexRegion strip ∧ #strip = μ ∧
          (∀ n, IsConvexRegion (V n) ∧ #(V n) = μ ∧ V n ⊆ strip) ∧
          Pairwise (Function.onFun Disjoint V) ∧
          ∃ F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
              (P.E.obj Jplus).carrier,
            K.Strong F ∧ (∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x) ∧
            StripSat83 κ emb := by
  -- the saturation used is `κ⁺⁺`, so that a `κ`-gap of `J` exists (`infra_83_exists_gap`)
  set κ₁ : Cardinal.{u} := Order.succ (Order.succ κ) with hκ₁
  have hκκ₁ : κ ≤ κ₁ := (Order.le_succ κ).trans (Order.le_succ _)
  have hκ₁0 : ℵ₀ ≤ κ₁ := hκ.trans hκκ₁
  obtain ⟨hle, h1, h2⟩ := infra_78_closedTower_sup_mem P (max θ (Order.succ κ))
  set μ := ⨆ n, infra_78_closedTower P (max θ (Order.succ κ)) n
  have hκμ : κ < μ :=
    (Order.lt_succ_of_not_isMax (not_isMax κ)).trans_le ((le_max_right _ _).trans hle)
  have hsl : μ.IsStrongLimit := h1.1.1.working.strongLimit
  have hκ₁μ : κ₁ < μ :=
    hsl.isSuccLimit.succ_lt (hsl.isSuccLimit.succ_lt hκμ)
  obtain ⟨J, _, hne, hsat, hdense, hJ, hS, ι, V, hV, hVd, hVι⟩ :=
    infra_83_saturated_strip hκ₁0 hsl hκ₁μ
  obtain ⟨M, hMμ, eX, hb, hs, hZ, A, W, _, _, emb, -, -, -, hWc, -, -, hJpc, ⟨V, hV, hVd⟩, hSS, F, hF,
    hFi⟩ := infra_83_samples_saturated_strip P Pr hκ hκμ ⟨h1, h2⟩ J hJ hsat J (hsat.mono hκκ₁) hdense hJ hS ι V hV hVd hVι
      (OrderIso.refl J).toOrderEmbedding
  refine ⟨μ, (le_max_left _ _).trans hle, hκμ, ⟨h1, h2⟩, J, inferInstance, hne,
    hsat.mono hκκ₁, hdense, hJ,
    hS, M, hMμ, eX, hb, hs, hZ, GapSum J A W, inferInstance, inferInstance, emb,
    stripMid J A W '' Set.univ, fun n => stripMid J A W '' V n, hJpc,
    stripMid_convex J A W (fun _ _ _ _ _ _ _ => Set.mem_univ _), ?_, fun n => ⟨?_, ?_, ?_⟩, ?_,
    F, hF, hFi, hSS⟩
  · rw [Cardinal.mk_image_eq (stripMid_injective J A W), Cardinal.mk_univ]; exact hWc
  · exact stripMid_convex J A W (hV n).1
  · rw [Cardinal.mk_image_eq (stripMid_injective J A W)]; exact (hV n).2
  · exact Set.image_mono (Set.subset_univ _)
  · intro m n hmn
    exact Set.disjoint_image_iff (stripMid_injective J A W) |>.mpr (hVd hmn)

end Sample

end AEC
