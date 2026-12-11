module

public import AEC.Section4.PlacedTesting

/-!
# Uniform testing on designated parts (Proposition 6.3 for layouts with designated term parts)

Lemma 8.4's layout (8) "has two well-ordered horizontal segments with designated term parts.
Proposition 6.3 gives a bound depending on the candidate arity and the fixed template, not on
H, H' or V", and Lemma 12.5 is the same statement for rationally tiled layouts. This file
proves the well-ordered version (Proposition 4.8 for designated parts) for an order `I` whose
positions carry a monotone colour in `Fin m`, a *part* being a set of colours.

* `Designated 𝒜 κ t`: the label of `t` and all its positions lie in one part `(Λ, A) ∈ 𝒜`: a set
  of labels and a set of colours.
* `Placement.AgreeOnTerms`: the same natural diagram with every list of terms from a set.
* `CLayout`: Proposition 4.8's layouts with a frozen colouring of the base positions of `T`; the
  components of `I \ T` are cut by colour as well, so a configuration embedding preserves colours
  and hence designated terms (`CLayout.exists_embedding`).
* `exists_designatedTester`: the testing bound `g`; two placements of a tuple of length at most
  `σ` over a coloured well-order that agree on every set of at most `g σ` designated terms agree
  on all designated terms.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-! ## Designated terms and agreement on a set of terms -/

section Designated

variable {lab : Type u} {arity : lab → ℕ} {I : Type u} [LinearOrder I] {m : ℕ}

/-- A term is *designated* when its label lies in the labels and all its positions lie in the
colours of one part `(Λ, A) ∈ 𝒜`. (The labels carry the sort of a term, so a part may also single
out a vertex of a system.) -/
def Designated (𝒜 : Set (Set lab × Set (Fin m))) (κ : I → Fin m)
    (t : SupportTerm lab arity I) : Prop :=
  ∃ P ∈ 𝒜, t.label ∈ P.1 ∧ ∀ k, κ (t.pos k) ∈ P.2

theorem Designated.along {J : Type u} [LinearOrder J] {𝒜 : Set (Set lab × Set (Fin m))}
    {κ : I → Fin m} {κ' : J → Fin m} (h : I ↪o J) (hκ : ∀ i, κ' (h i) = κ i)
    {t : SupportTerm lab arity I} (ht : Designated 𝒜 κ t) :
    Designated 𝒜 κ' (SupportTerm.along h t) := by
  obtain ⟨P, hP, hl, hk⟩ := ht
  exact ⟨P, hP, hl, fun k => by simpa [SupportTerm.along, hκ] using hk k⟩

end Designated

section Agree

variable {K : AbstractElementaryClass.{u}} (E : OrderPresentation K) (D : StableDiagram K)
variable {I I₁ I₂ : Type u} [LinearOrder I] [LinearOrder I₁] [LinearOrder I₂]
  [Nonempty I] [Nonempty I₁] [Nonempty I₂] {α : Type u}

/-- **Agreement on a set `Y` of terms.** The placements have the same natural diagram with every
list of parameters from `Y`. -/
def Placement.AgreeOnTerms (P P' : Placement E.lab E.arity I α)
    (Y : Set (SupportTerm E.lab E.arity I)) : Prop :=
  ∀ ⦃β : Type u⦄ (par : β → SupportTerm E.lab E.arity I) (τ : Cardinal.{u}) (_ : aleph0 ≤ τ)
    (hj : #(α ⊕ β) ≤ τ), (∀ b, par b ∈ Y) →
    SameNaturalDiagram K E D τ hj (P.joint par) (P'.joint par)

variable {E D}

theorem Placement.AgreeOnTerms.mono {P P' : Placement E.lab E.arity I α}
    {Y Y' : Set (SupportTerm E.lab E.arity I)} (h : P.AgreeOnTerms E D P' Y) (hYY : Y' ⊆ Y) :
    P.AgreeOnTerms E D P' Y' :=
  fun _ par τ hτ hj hpar => h par τ hτ hj fun b => hYY (hpar b)

/-- Agreement is preserved by extending the orders of the two placements. -/
theorem Placement.AgreeOnTerms.along {P₁ P₁' P₂ P₂' : Placement E.lab E.arity I α}
    {Y : Set (SupportTerm E.lab E.arity I)} (hag : P₁.AgreeOnTerms E D P₁' Y)
    (h : P₁.J ↪o P₂.J) (h' : P₁'.J ↪o P₂'.J)
    (hf : ∀ i, h (P₁.f i) = P₂.f i) (hf' : ∀ i, h' (P₁'.f i) = P₂'.f i)
    (hz : ∀ a, SupportTerm.along h (P₁.z a) = P₂.z a)
    (hz' : ∀ a, SupportTerm.along h' (P₁'.z a) = P₂'.z a) :
    P₂.AgreeOnTerms E D P₂' Y := by
  intro β par τ hτ hj hpar
  have h1 := (hag par τ hτ hj hpar).along hτ h h'
  have e1 : (fun c => SupportTerm.along h (P₁.joint par c)) = P₂.joint par := by
    funext c
    rcases c with a | b
    · exact hz a
    · exact SupportTerm.ext_of_label_eq rfl fun k => hf ((par b).pos k)
  have e2 : (fun c => SupportTerm.along h' (P₁'.joint par c)) = P₂'.joint par := by
    funext c
    rcases c with a | b
    · exact hz' a
    · exact SupportTerm.ext_of_label_eq rfl fun k => hf' ((par b).pos k)
  rw [e1, e2] at h1
  exact h1

/-- **Natural diagrams respect embeddings of configurations.** If a configuration over `I₁`
embeds into one over `I₂`, preserving the base positions and the placed tuples, then agreement
on a set of terms of `I₂` containing the images of the terms of `Y` gives agreement on `Y`. -/
theorem Placement.AgreeOnTerms.of_base_change {P₁ P₁' : Placement E.lab E.arity I₁ α}
    {P₂ P₂' : Placement E.lab E.arity I₂ α} (hI : I₁ ↪o I₂) (h : P₁.J ↪o P₂.J)
    (h' : P₁'.J ↪o P₂'.J)
    (hf : ∀ i, h (P₁.f i) = P₂.f (hI i)) (hf' : ∀ i, h' (P₁'.f i) = P₂'.f (hI i))
    (hz : ∀ a, SupportTerm.along h (P₁.z a) = P₂.z a)
    (hz' : ∀ a, SupportTerm.along h' (P₁'.z a) = P₂'.z a)
    {Y₁ : Set (SupportTerm E.lab E.arity I₁)} {Y₂ : Set (SupportTerm E.lab E.arity I₂)}
    (hY : ∀ t ∈ Y₁, SupportTerm.along hI t ∈ Y₂) (hag : P₂.AgreeOnTerms E D P₂' Y₂) :
    P₁.AgreeOnTerms E D P₁' Y₁ := by
  intro β par τ hτ hj hpar
  have h2 := hag (fun b => SupportTerm.along hI (par b)) τ hτ hj fun b => hY _ (hpar b)
  have e1 : P₂.joint (fun b => SupportTerm.along hI (par b)) =
      fun c => SupportTerm.along h (P₁.joint par c) := by
    funext c
    rcases c with a | b
    · exact (hz a).symm
    · exact SupportTerm.ext_of_label_eq rfl fun k => (hf ((par b).pos k)).symm
  have e2 : P₂'.joint (fun b => SupportTerm.along hI (par b)) =
      fun c => SupportTerm.along h' (P₁'.joint par c) := by
    funext c
    rcases c with a | b
    · exact (hz' a).symm
    · exact SupportTerm.ext_of_label_eq rfl fun k => (hf' ((par b).pos k)).symm
  rw [e1, e2] at h2
  exact sameNaturalDiagram_of_along h h' h2

end Agree

/-! ## Coloured frozen data and layouts -/

/-- **Coloured frozen data.** Frozen data of two placements together with the colour of every
base position of `T`. -/
structure CFrozen (lab : Type u) (arity : lab → ℕ) (σ : Cardinal.{u}) (m : ℕ) where
  F : FrozenData lab arity σ
  col : ↥F.base → Fin m

/-- **A coloured configuration with frozen data `F` and slot lengths `v`.** As `Layout`, but the
base order carries a monotone colouring `κ` extending the frozen colours of `T`, and the
component of `I \ T` in each strict cut `c` of `T` is cut again by colour: its part of colour
`col` is a well-order of length `v (c, col)`. -/
structure CLayout {lab : Type u} {arity : lab → ℕ} {σ : Cardinal.{u}} {m : ℕ}
    (F : CFrozen lab arity σ m) (v : LowerSet ↥F.F.T × Fin m → Ordinal.{u}) where
  I : Type u
  L : Type u
  [ordI : LinearOrder I]
  [ordL : LinearOrder L]
  [neI : Nonempty I]
  e : I ↪o L
  ιT : ↥F.F.T ↪o L
  κ : I → Fin m
  κ_mono : Monotone κ
  cover : ∀ x : L, x ∈ Set.range ιT ∨ x ∈ Set.range e
  base_iff : ∀ t, ιT t ∈ Set.range e ↔ t ∈ F.F.base
  base_col : ∀ (i : I) (t : ↥F.F.T) (ht : t ∈ F.F.base), e i = ιT t → κ i = F.col ⟨t, ht⟩
  comp : ∀ (c : LowerSet ↥F.F.T) (col : Fin m),
    Nonempty ({i : I // e i ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e i) = c ∧ κ i = col} ≃o
      (v (c, col)).ToType)

attribute [instance] CLayout.ordI CLayout.ordL CLayout.neI

namespace CLayout

variable {lab : Type u} {arity : lab → ℕ} {σ : Cardinal.{u}} {m : ℕ} {F : CFrozen lab arity σ m}

/-- The first placement of a coloured layout. -/
@[reducible] def plc {v : LowerSet ↥F.F.T × Fin m → Ordinal.{u}} (W : CLayout F v) :
    Placement lab arity W.I ↥F.F.A where
  J := W.L
  f := W.e
  z := fun a => SupportTerm.along W.ιT (F.F.z a)

/-- The second placement of a coloured layout. -/
@[reducible] def plc' {v : LowerSet ↥F.F.T × Fin m → Ordinal.{u}} (W : CLayout F v) :
    Placement lab arity W.I ↥F.F.A where
  J := W.L
  f := W.e
  z := fun a => SupportTerm.along W.ιT (F.F.z' a)

/-- **Coordinatewise domination gives a colour-preserving order embedding** of the smaller
configuration into the larger one, fixing `T` and preserving the base positions. -/
theorem exists_embedding {v w : LowerSet ↥F.F.T × Fin m → Ordinal.{u}} (W : CLayout F v)
    (W' : CLayout F w) (hvw : ∀ c, v c ≤ w c) :
    ∃ (hI : W.I ↪o W'.I) (hL : W.L ↪o W'.L),
      (∀ i, hL (W.e i) = W'.e (hI i)) ∧ (∀ t, hL (W.ιT t) = W'.ιT t) ∧
        ∀ i, W'.κ (hI i) = W.κ i := by
  classical
  -- the components embed slot by slot
  have hψ : ∀ c col, Nonempty
      ({i : W.I // W.e i ∉ Set.range W.ιT ∧ OrderAmalgam.cut W.ιT (W.e i) = c ∧ W.κ i = col} ↪o
        {i : W'.I // W'.e i ∉ Set.range W'.ιT ∧ OrderAmalgam.cut W'.ιT (W'.e i) = c ∧
          W'.κ i = col}) := by
    intro c col
    obtain ⟨a⟩ := W.comp c col
    obtain ⟨b⟩ := W'.comp c col
    have hle : Ordinal.type (α := (v (c, col)).ToType) (· < ·) ≤
        Ordinal.type (α := (w (c, col)).ToType) (· < ·) := by
      rw [Ordinal.type_toType, Ordinal.type_toType]
      exact hvw (c, col)
    obtain ⟨n⟩ := Ordinal.type_le_iff.mp hle
    exact ⟨(a.toOrderEmbedding.trans n.toOrderEmbedding).trans b.symm.toOrderEmbedding⟩
  let ψ := fun c col => Classical.choice (hψ c col)
  -- the map of the base orders
  have hIex : ∀ i : W.I, ∃ i' : W'.I,
      (∀ t, W.ιT t = W.e i → W'.e i' = W'.ιT t) ∧
      (∀ (h : W.e i ∉ Set.range W.ιT) (c : LowerSet ↥F.F.T) (col : Fin m)
        (hc : OrderAmalgam.cut W.ιT (W.e i) = c) (hcol : W.κ i = col),
        i' = (ψ c col ⟨i, h, hc, hcol⟩).1) ∧ W'.κ i' = W.κ i := by
    intro i
    by_cases h : W.e i ∈ Set.range W.ιT
    · obtain ⟨t, ht⟩ := h
      have hb : t ∈ F.F.base := (W.base_iff t).mp ⟨i, ht.symm⟩
      obtain ⟨i', hi'⟩ := (W'.base_iff t).mpr hb
      refine ⟨i', fun t' ht' => ?_, fun h' => absurd ⟨t, ht⟩ h', ?_⟩
      · rw [hi', W.ιT.injective (ht'.trans ht.symm)]
      · rw [W'.base_col i' t hb hi', W.base_col i t hb ht.symm]
    · refine ⟨(ψ _ _ ⟨i, h, rfl, rfl⟩).1, fun t ht => absurd ⟨t, ht⟩ h,
        fun h' c col hc hcol => ?_, (ψ _ _ ⟨i, h, rfl, rfl⟩).2.2.2⟩
      subst hc
      subst hcol
      rfl
  choose hI hI_T hI_N hI_κ using hIex
  have hI_N' : ∀ i, W.e i ∉ Set.range W.ιT → W'.e (hI i) ∉ Set.range W'.ιT ∧
      OrderAmalgam.cut W'.ιT (W'.e (hI i)) = OrderAmalgam.cut W.ιT (W.e i) := by
    intro i h
    rw [hI_N i h _ _ rfl rfl]
    exact ⟨(ψ _ _ ⟨i, h, rfl, rfl⟩).2.1, (ψ _ _ ⟨i, h, rfl, rfl⟩).2.2.1⟩
  -- the map of the joint orders
  have hLex : ∀ x : W.L, ∃ y : W'.L,
      (∀ t, W.ιT t = x → y = W'.ιT t) ∧ (∀ i, W.e i = x → y = W'.e (hI i)) := by
    intro x
    by_cases hx : x ∈ Set.range W.ιT
    · obtain ⟨t, rfl⟩ := hx
      refine ⟨W'.ιT t, fun t' ht' => by rw [W.ιT.injective ht'], fun i hi => ?_⟩
      exact (hI_T i t hi.symm).symm
    · obtain ⟨i, rfl⟩ := (W.cover x).resolve_left hx
      refine ⟨W'.e (hI i), fun t ht => absurd ⟨t, ht⟩ hx, fun i' hi' => ?_⟩
      rw [W.e.injective hi']
  choose hL hL_T hL_e using hLex
  have hLmono : StrictMono hL := by
    intro x y hxy
    by_cases hx : x ∈ Set.range W.ιT <;> by_cases hy : y ∈ Set.range W.ιT
    · obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      rw [hL_T _ s rfl, hL_T _ t rfl]
      exact W'.ιT.lt_iff_lt.mpr (W.ιT.lt_iff_lt.mp hxy)
    · obtain ⟨s, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := (W.cover y).resolve_left hy
      rw [hL_T _ s rfl, hL_e _ j rfl]
      have hs : s ∈ OrderAmalgam.cut W.ιT (W.e j) := OrderAmalgam.mem_cut.mpr hxy
      rw [← (hI_N' j hy).2] at hs
      exact OrderAmalgam.mem_cut.mp hs
    · obtain ⟨i, rfl⟩ := (W.cover x).resolve_left hx
      obtain ⟨t, rfl⟩ := hy
      rw [hL_e _ i rfl, hL_T _ t rfl]
      have ht : t ∉ OrderAmalgam.cut W.ιT (W.e i) :=
        fun h => lt_asymm (OrderAmalgam.mem_cut.mp h) hxy
      rw [← (hI_N' i hx).2] at ht
      have hle : W'.e (hI i) ≤ W'.ιT t :=
        not_lt.mp fun h => ht (OrderAmalgam.mem_cut.mpr h)
      exact lt_of_le_of_ne hle fun heq => (hI_N' i hx).1 ⟨t, heq.symm⟩
    · obtain ⟨i, rfl⟩ := (W.cover x).resolve_left hx
      obtain ⟨j, rfl⟩ := (W.cover y).resolve_left hy
      rw [hL_e _ i rfl, hL_e _ j rfl]
      have hij : i < j := W.e.lt_iff_lt.mp hxy
      by_cases hc : OrderAmalgam.cut W.ιT (W.e i) = OrderAmalgam.cut W.ιT (W.e j)
      · by_cases hcol : W.κ i = W.κ j
        · rw [hI_N i hx _ _ rfl rfl, hI_N j hy _ _ hc.symm hcol.symm]
          refine W'.e.lt_iff_lt.mpr ?_
          exact (ψ (OrderAmalgam.cut W.ιT (W.e i)) (W.κ i)).lt_iff_lt.mpr
            (show (⟨i, hx, rfl, rfl⟩ : {x : W.I // W.e x ∉ Set.range W.ιT ∧
              OrderAmalgam.cut W.ιT (W.e x) = OrderAmalgam.cut W.ιT (W.e i) ∧
              W.κ x = W.κ i}) < ⟨j, hy, hc.symm, hcol.symm⟩ from hij)
        · have hκlt : W.κ i < W.κ j := lt_of_le_of_ne (W.κ_mono hij.le) hcol
          refine W'.e.lt_iff_lt.mpr ?_
          by_contra hge
          have hle := W'.κ_mono (not_lt.mp hge)
          rw [hI_κ, hI_κ] at hle
          exact absurd hκlt (not_lt.mpr hle)
      · have hle : OrderAmalgam.cut W.ιT (W.e i) ≤ OrderAmalgam.cut W.ιT (W.e j) :=
          OrderAmalgam.cut_mono W.ιT hxy.le
        have hex : ∃ t, t ∈ OrderAmalgam.cut W.ιT (W.e j) ∧
            t ∉ OrderAmalgam.cut W.ιT (W.e i) := by
          by_contra hne
          push Not at hne
          exact hc (le_antisymm hle fun t ht => hne t ht)
        obtain ⟨t, htj, hti⟩ := hex
        rw [← (hI_N' i hx).2] at hti
        rw [← (hI_N' j hy).2] at htj
        exact lt_of_le_of_lt (not_lt.mp fun h => hti (OrderAmalgam.mem_cut.mpr h))
          (OrderAmalgam.mem_cut.mp htj)
  have hcomm : ∀ i, hL (W.e i) = W'.e (hI i) := fun i => hL_e _ i rfl
  have hImono : StrictMono hI := by
    intro i j hij
    refine W'.e.lt_iff_lt.mp ?_
    rw [← hcomm, ← hcomm]
    exact hLmono (W.e.lt_iff_lt.mpr hij)
  exact ⟨OrderEmbedding.ofStrictMono hI hImono, OrderEmbedding.ofStrictMono hL hLmono,
    fun i => hcomm i, fun t => hL_T _ t rfl, fun i => hI_κ i⟩

end CLayout

/-! ## The witnesses of Lemma 4.7 and the testing bound -/

section Bound

variable {K : AbstractElementaryClass.{u}} (E : OrderPresentation K) (D : StableDiagram K)
  {σ : Cardinal.{u}} {m : ℕ} (𝒜 : Set (Set E.lab × Set (Fin m)))

/-- The class of ordinal vectors of the coloured configurations with frozen data `F` in which the
two placed comparisons differ on some list of designated terms. -/
def cBadVector (F : CFrozen E.lab E.arity σ m) (v : LowerSet ↥F.F.T × Fin m → Ordinal.{u}) :
    Prop :=
  ∃ W : CLayout F v, ¬ W.plc.AgreeOnTerms E D W.plc' {t | Designated 𝒜 W.κ t}

/-- **Lemma 4.7 on the unequal coloured configurations.** -/
theorem exists_cFrozenBound (F : CFrozen E.lab E.arity σ m) :
    ∃ κ : Cardinal.{u}, ∀ w, cBadVector E D 𝒜 F w →
      ∃ v, (∀ c, v c ≤ w c) ∧
        ∃ W : CLayout F v, ¬ W.plc.AgreeOnTerms E D W.plc' {t | Designated 𝒜 W.κ t} ∧
          #W.I ≤ κ := by
  obtain ⟨ι, v, hv, hdom⟩ := type_u_witness_set (cBadVector E D 𝒜 F)
  choose W hW using hv
  refine ⟨⨆ i, #(W i).I, fun w hw => ?_⟩
  obtain ⟨i, hi⟩ := hdom w hw
  exact ⟨v i, hi, W i, hW i, le_ciSup (f := fun i => #(W i).I) Cardinal.bddAbove_of_small i⟩

/-- A bound on the base orders of the witnesses for the frozen data `F`. -/
noncomputable def cFrozenBound (F : CFrozen E.lab E.arity σ m) : Cardinal.{u} :=
  Classical.choose (exists_cFrozenBound E D 𝒜 F)

theorem cFrozenBound_spec (F : CFrozen E.lab E.arity σ m)
    (w : LowerSet ↥F.F.T × Fin m → Ordinal.{u}) (hw : cBadVector E D 𝒜 F w) :
    ∃ v, (∀ c, v c ≤ w c) ∧
      ∃ W : CLayout F v, ¬ W.plc.AgreeOnTerms E D W.plc' {t | Designated 𝒜 W.κ t} ∧
        #W.I ≤ cFrozenBound E D 𝒜 F :=
  Classical.choose_spec (exists_cFrozenBound E D 𝒜 F) w hw

/-- The bound over the set of coloured frozen data of tuples of length at most `σ`. -/
noncomputable def cFrozenBoundAt (σ : Cardinal.{u}) : Cardinal.{u} :=
  ⨆ F : CFrozen E.lab E.arity σ m, cFrozenBound E D 𝒜 F

theorem cFrozenBound_le_cFrozenBoundAt (F : CFrozen E.lab E.arity σ m) :
    cFrozenBound E D 𝒜 F ≤ cFrozenBoundAt E D 𝒜 σ :=
  le_ciSup (f := fun F : CFrozen E.lab E.arity σ m => cFrozenBound E D 𝒜 F)
    Cardinal.bddAbove_of_small F

/-- The number of terms with support in a set `X` of positions. -/
theorem mk_terms_le {lab : Type u} {arity : lab → ℕ} {I : Type u} [LinearOrder I] (X : Set I) :
    #{t : SupportTerm lab arity I // termSupport t ⊆ X} ≤ max (max #X #lab) aleph0 := by
  classical
  let f : {t : SupportTerm lab arity I // termSupport t ⊆ X} →
      Σ l : lab, (Fin (arity l) → ↥X) := fun t =>
    ⟨t.1.label, fun k => ⟨t.1.pos k, t.2 (Set.mem_range_self k)⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨l₁, p₁, m₁⟩, ht⟩ ⟨⟨l₂, p₂, m₂⟩, hs⟩ h
    have hl : l₁ = l₂ := congrArg Sigma.fst h
    subst hl
    have h3 := eq_of_heq (Sigma.mk.inj h).2
    have hp : p₁ = p₂ := funext fun k => congrArg Subtype.val (congr_fun h3 k)
    subst hp
    rfl
  have hc : ∀ l : lab, #(Fin (arity l) → ↥X) ≤ max #X aleph0 := fun l => by
    rw [Cardinal.mk_arrow]
    simp only [Cardinal.lift_id', Cardinal.mk_fin, Cardinal.lift_natCast]
    exact power_nat_le_max.trans (by simp)
  calc #{t : SupportTerm lab arity I // termSupport t ⊆ X}
      ≤ #(Σ l : lab, (Fin (arity l) → ↥X)) := Cardinal.mk_le_of_injective hf
    _ = Cardinal.sum fun l : lab => #(Fin (arity l) → ↥X) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum fun _ : lab => max #X aleph0 := Cardinal.sum_le_sum _ _ hc
    _ = #lab * max #X aleph0 := Cardinal.sum_const' _ _
    _ ≤ max (max #X #lab) aleph0 := by
        refine (mul_le_max _ _).trans ?_
        exact max_le (max_le (le_max_of_le_left (le_max_right _ _))
          (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _))) (le_max_right _ _)

end Bound

/-! ## Uniform testing on designated parts -/

section Testing

variable {K : AbstractElementaryClass.{u}} {E : OrderPresentation K} {D : StableDiagram K}
  {m : ℕ} (𝒜 : Set (Set E.lab × Set (Fin m)))
  {I : Type u} [LinearOrder I] [Nonempty I] {L : Type u} [LinearOrder L]
  {α α' : Type u} {σ : Cardinal.{u}}

/-- Agreement passes to reindexings of the placed tuples. -/
theorem Placement.AgreeOnTerms.reindex [CategoricalUnbounded K]
    {P P' : Placement E.lab E.arity I α} {Y : Set (SupportTerm E.lab E.arity I)}
    (h : P.AgreeOnTerms E D P' Y) (ε : α' → α) :
    (P.reindex ε).AgreeOnTerms E D (P'.reindex ε) Y := by
  intro β par τ hτ hj hpar
  have h1 := h par (τ ⊔ #(α ⊕ β)) (hτ.trans le_sup_left) le_sup_right hpar
  have h2 := h1.relevel (hτ.trans le_sup_left) hτ hj (Sum.map ε id)
  rw [Placement.reindex_joint, Placement.reindex_joint]
  exact h2

variable [WellFoundedLT I]

/-- **Uniform testing for fixed coloured frozen data.** If two placements with frozen data `F`
over a coloured well-order `I` disagree on some list of designated terms, they already disagree
on the designated terms supported in a set of at most `cFrozenBound E D 𝒜 F` positions. -/
theorem exists_small_disagreement_of_cfrozen (F : CFrozen E.lab E.arity σ m) (κ : I → Fin m)
    (hκ : Monotone κ) (e : I ↪o L) (ιT : ↥F.F.T ↪o L)
    (hbase : ∀ t, ιT t ∈ Set.range e ↔ t ∈ F.F.base)
    (hcol : ∀ (i : I) (t : ↥F.F.T) (ht : t ∈ F.F.base), e i = ιT t → κ i = F.col ⟨t, ht⟩)
    (hbad : ¬ ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z a) } :
        Placement E.lab E.arity I ↥F.F.A).AgreeOnTerms E D
      { J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z' a) }
      {t | Designated 𝒜 κ t}) :
    ∃ X : Set I, #X ≤ cFrozenBound E D 𝒜 F ∧
      ¬ ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z a) } :
          Placement E.lab E.arity I ↥F.F.A).AgreeOnTerms E D
        { J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z' a) }
        {t | Designated 𝒜 κ t ∧ termSupport t ⊆ X} := by
  classical
  -- restrict the joint order to the union of `T` and of the base
  let L' : Set L := Set.range ιT ∪ Set.range e
  let incl : ↥L' ↪o L := OrderEmbedding.subtype (· ∈ L')
  let e' : I ↪o ↥L' :=
    OrderEmbedding.ofMapLEIff (fun i => (⟨e i, Or.inr ⟨i, rfl⟩⟩ : ↥L')) fun a b => e.le_iff_le
  let ιT' : ↥F.F.T ↪o ↥L' :=
    OrderEmbedding.ofMapLEIff (fun t => (⟨ιT t, Or.inl ⟨t, rfl⟩⟩ : ↥L')) fun a b => ιT.le_iff_le
  let W₀ : CLayout F (fun c => Ordinal.type
      (α := {i : I // e' i ∉ Set.range ιT' ∧ OrderAmalgam.cut ιT' (e' i) = c.1 ∧ κ i = c.2})
      (· < ·)) :=
    { I := I
      L := ↥L'
      e := e'
      ιT := ιT'
      κ := κ
      κ_mono := hκ
      cover := by
        rintro ⟨x, ⟨t, rfl⟩ | ⟨i, rfl⟩⟩
        · exact Or.inl ⟨t, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
      base_iff := by
        intro t
        rw [← hbase t]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨i, congrArg Subtype.val hi⟩
        · rintro ⟨i, hi⟩
          exact ⟨i, Subtype.ext hi⟩
      base_col := fun i t ht h => hcol i t ht (congrArg Subtype.val h)
      comp := fun c col => nonempty_orderIso_toType _ }
  have hW₀ : ¬ W₀.plc.AgreeOnTerms E D W₀.plc' {t | Designated 𝒜 W₀.κ t} := by
    intro hag
    exact hbad (hag.along incl incl (fun i => rfl) (fun i => rfl) (fun a => rfl) (fun a => rfl))
  obtain ⟨v, hvw, W, hWbad, hWcard⟩ := cFrozenBound_spec E D 𝒜 F _ ⟨W₀, hW₀⟩
  obtain ⟨hI, hL, hcomm, hT, hκI⟩ := W.exists_embedding W₀ hvw
  refine ⟨Set.range hI, mk_range_le.trans hWcard, fun hag => hWbad ?_⟩
  refine Placement.AgreeOnTerms.of_base_change hI (hL.trans incl) (hL.trans incl) ?_ ?_ ?_ ?_
    (Y₂ := {t | Designated 𝒜 κ t ∧ termSupport t ⊆ Set.range hI}) ?_ hag
  · intro i
    change incl (hL (W.e i)) = e (hI i)
    rw [hcomm]
    rfl
  · intro i
    change incl (hL (W.e i)) = e (hI i)
    rw [hcomm]
    rfl
  · intro a
    refine SupportTerm.ext_of_label_eq rfl fun k => ?_
    change incl (hL (W.ιT ((F.F.z a).pos k))) = ιT ((F.F.z a).pos k)
    rw [hT]
    rfl
  · intro a
    refine SupportTerm.ext_of_label_eq rfl fun k => ?_
    change incl (hL (W.ιT ((F.F.z' a).pos k))) = ιT ((F.F.z' a).pos k)
    rw [hT]
    rfl
  · intro t ht
    refine ⟨Designated.along hI (fun i => hκI i) ht, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact ⟨t.pos k, rfl⟩

/-- **Uniform testing over a common order.** Two tuples of terms of length at most `σ` over an
extension `e : I ↪o L` of a coloured well-order that disagree on some list of designated terms
already disagree on the designated terms supported in a set of at most
`cFrozenBoundAt E D 𝒜 σ` positions of `I`. -/
theorem exists_small_cdisagreement [CategoricalUnbounded K] (hσinf : aleph0 ≤ σ) (hα : #α ≤ σ)
    (κ : I → Fin m) (hκ : Monotone κ) (e : I ↪o L) (z z' : α → SupportTerm E.lab E.arity L)
    (hbad : ¬ ({ J := L, f := e, z := z } : Placement E.lab E.arity I α).AgreeOnTerms E D
      { J := L, f := e, z := z' } {t | Designated 𝒜 κ t}) :
    ∃ X : Set I, #X ≤ cFrozenBoundAt E D 𝒜 σ ∧
      ¬ ({ J := L, f := e, z := z } : Placement E.lab E.arity I α).AgreeOnTerms E D
        { J := L, f := e, z := z' } {t | Designated 𝒜 κ t ∧ termSupport t ⊆ X} := by
  obtain ⟨F₀, ιT, ε, hbase, hzF, hzF'⟩ := exists_frozenData hσinf hα e z z'
  let col : ↥F₀.base → Fin m := fun t => κ (Classical.choose ((hbase t.1).mpr t.2))
  let F : CFrozen E.lab E.arity σ m := ⟨F₀, col⟩
  have hcol : ∀ (i : I) (t : ↥F₀.T) (ht : t ∈ F₀.base), e i = ιT t → κ i = col ⟨t, ht⟩ := by
    intro i t ht h
    have h0 := Classical.choose_spec ((hbase t).mpr ht)
    exact congrArg κ (e.injective (h.trans h0.symm))
  have hQbad : ¬ ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z a) } :
        Placement E.lab E.arity I ↥F.F.A).AgreeOnTerms E D
      { J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z' a) }
      {t | Designated 𝒜 κ t} := by
    intro hag
    have h := hag.reindex ε
    have e1 : (fun a => SupportTerm.along ιT (F.F.z (ε a))) = z := funext hzF
    have e2 : (fun a => SupportTerm.along ιT (F.F.z' (ε a))) = z' := funext hzF'
    simp only [Placement.reindex, e1, e2] at h
    exact hbad h
  obtain ⟨X, hXcard, hXbad⟩ :=
    exists_small_disagreement_of_cfrozen 𝒜 F κ hκ e ιT hbase hcol hQbad
  refine ⟨X, hXcard.trans (cFrozenBound_le_cFrozenBoundAt E D 𝒜 F), fun hag => hXbad ?_⟩
  have h := hag.reindex ε.symm
  have e1 : (fun a => z (ε.symm a)) = fun a => SupportTerm.along ιT (F.F.z a) := by
    funext a
    rw [← hzF, Equiv.apply_symm_apply]
  have e2 : (fun a => z' (ε.symm a)) = fun a => SupportTerm.along ιT (F.F.z' a) := by
    funext a
    rw [← hzF', Equiv.apply_symm_apply]
  simp only [Placement.reindex, e1, e2] at h
  exact h

/-- **The testing bound**, increased to an infinite nondecreasing function that also bounds the
number of terms on a set of positions. -/
noncomputable def cTestBound (σ : Cardinal.{u}) : Cardinal.{u} :=
  max (max (sSup (cFrozenBoundAt E D 𝒜 '' Set.Iic σ)) #E.lab) aleph0

theorem cTestBound_mono {σ τ : Cardinal.{u}} (h : σ ≤ τ) :
    cTestBound (D := D) 𝒜 σ ≤ cTestBound (D := D) 𝒜 τ :=
  max_le_max (max_le_max (csSup_le_csSup (Cardinal.bddAbove_image _ bddAbove_Iic)
    ⟨_, Set.mem_image_of_mem _ (Set.mem_Iic.mpr le_rfl)⟩
    (Set.image_mono (Set.Iic_subset_Iic.mpr h))) le_rfl) le_rfl

theorem aleph0_le_cTestBound (σ : Cardinal.{u}) : aleph0 ≤ cTestBound (D := D) 𝒜 σ :=
  le_max_right _ _

theorem cFrozenBoundAt_le_cTestBound (σ : Cardinal.{u}) :
    cFrozenBoundAt E D 𝒜 σ ≤ cTestBound (D := D) 𝒜 σ :=
  ((le_csSup (Cardinal.bddAbove_image _ bddAbove_Iic)
    (Set.mem_image_of_mem _ (Set.mem_Iic.mpr le_rfl))).trans (le_max_left _ _)).trans
    (le_max_left _ _)

/-- **Uniform testing on designated parts, as a property of `g`.** Over every coloured
well-order, two placements of a tuple of length at most an infinite `σ` that agree on every set of
at most `g σ` designated terms agree on all designated terms. -/
def DesignatedTester (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) {m : ℕ} (𝒜 : Set (Set E.lab × Set (Fin m))) (g : Cardinal.{u} → Cardinal.{u}) :
    Prop :=
  ∀ ⦃I : Type u⦄ [LinearOrder I] [Nonempty I] [WellFoundedLT I] (κ : I → Fin m),
    Monotone κ → ∀ ⦃α : Type u⦄ (σ : Cardinal.{u}), aleph0 ≤ σ → #α ≤ σ →
      ∀ P P' : Placement E.lab E.arity I α,
        (∀ Y : Set (SupportTerm E.lab E.arity I), (∀ t ∈ Y, Designated 𝒜 κ t) → #Y ≤ g σ →
          P.AgreeOnTerms E D P' Y) →
        P.AgreeOnTerms E D P' {t | Designated 𝒜 κ t}

/-- **Proposition 6.3 for designated parts (the well-ordered case of Lemma 12.5).** There is a
nondecreasing infinite cardinal function `g`, depending only on the template, the diagram and the
fixed descriptor `(m, 𝒜)`, such that over every well-order `I` with a monotone colouring `κ`, two
placements of a tuple of length at most `σ` with different comparisons over the designated terms
already differ on a set of at most `g σ` designated terms. The bound is independent of `|I|`. -/
theorem exists_designatedTester [CategoricalUnbounded K] (E : OrderPresentation K)
    (D : StableDiagram K) {m : ℕ} (𝒜 : Set (Set E.lab × Set (Fin m))) :
    ∃ g : Cardinal.{u} → Cardinal.{u},
      (∀ σ τ, σ ≤ τ → g σ ≤ g τ) ∧ (∀ σ, aleph0 ≤ g σ) ∧ DesignatedTester K E D 𝒜 g := by
  refine ⟨cTestBound (D := D) 𝒜, fun σ τ h => cTestBound_mono 𝒜 h, aleph0_le_cTestBound 𝒜, ?_⟩
  intro I _ _ _ κ hκ α σ hσinf hα P P' hsmall
  by_contra hbad
  obtain ⟨L, linL, F, H, hFH⟩ := exists_linearOrder_amalgam P.f P'.f
  have hQbad : ¬ ({ J := L, f := P.f.trans F, z := fun a => SupportTerm.along F (P.z a) } :
        Placement E.lab E.arity I α).AgreeOnTerms E D
      { J := L, f := P.f.trans F, z := fun a => SupportTerm.along H (P'.z a) }
      {t | Designated 𝒜 κ t} := by
    intro hag
    refine hbad (Placement.AgreeOnTerms.of_base_change (OrderIso.refl I).toOrderEmbedding F H
      (fun i => rfl) (fun i => (hFH i).symm) (fun a => rfl) (fun a => rfl)
      (Y₂ := {t | Designated 𝒜 κ t}) (fun t ht => ht) hag)
  obtain ⟨X, hXcard, hXbad⟩ := exists_small_cdisagreement 𝒜 hσinf hα κ hκ (P.f.trans F) _ _ hQbad
  have hY : #{t : SupportTerm E.lab E.arity I | Designated 𝒜 κ t ∧ termSupport t ⊆ X} ≤
      cTestBound (D := D) 𝒜 σ := by
    let f : ↥{t : SupportTerm E.lab E.arity I | Designated 𝒜 κ t ∧ termSupport t ⊆ X} →
        {t : SupportTerm E.lab E.arity I // termSupport t ⊆ X} := fun t => ⟨t.1, t.2.2⟩
    have hf : Function.Injective f := fun a b h => by
      have h1 : (f a).1 = (f b).1 := congrArg (fun x => x.1) h
      exact Subtype.ext h1
    refine (Cardinal.mk_le_of_injective hf).trans ?_
    refine (mk_terms_le X).trans ?_
    refine max_le (max_le ?_ ?_) (aleph0_le_cTestBound (D := D) 𝒜 σ)
    · exact hXcard.trans (cFrozenBoundAt_le_cTestBound (D := D) 𝒜 σ)
    · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_refl _))
  exact hXbad ((hsmall {t | Designated 𝒜 κ t ∧ termSupport t ⊆ X} (fun t ht => ht.1) hY).along F H
    (fun i => rfl) (fun i => (hFH i).symm) (fun a => rfl) (fun a => rfl))

end Testing

end
end AEC
