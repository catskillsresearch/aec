module

public import AEC.Section6.FreshStripAbstract

@[expose] public section

/-!
# Proposition 6.15 for a prescribed strip order

Proposition 6.15 inserts into `J` a fresh convex strip of size `µ` with countably many disjoint
convex substrips, each of size `µ`.  `infra_615_two_sided` builds one such strip
(`ℕ ×ₗ lvlOrder μ`).  Lemma 8.3 invokes the *presentation-invariant* form with a prescribed
(saturated) strip `W`; this file records that form for `G = P.E`.
-/

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- The left side `A` of a cut of `J` (a lower set), as a suborder. -/
abbrev GapLeft (J : Type u) [LinearOrder J] (A : Set J) := {j : J // j ∈ A}

/-- The right side `Aᶜ` of a cut of `J`, as a suborder. -/
abbrev GapRight (J : Type u) [LinearOrder J] (A : Set J) := {j : J // j ∉ A}

/-- The enlargement of `J` by a strip order `W` at the cut `(A, Aᶜ)`: left side, `W`, right side. For
a genuine gap (`A` without maximum, `Aᶜ` without minimum) the strip is adjacent to no element of
`J`: paper, Proposition 6.15 / Lemma 8.3, "Insert into `J` a fresh convex strip". -/
abbrev GapSum (J : Type u) [LinearOrder J] (A : Set J) (W : Type u) [LinearOrder W] :=
  GapLeft J A ⊕ₗ (W ⊕ₗ GapRight J A)

instance GapSum.instNonempty {J : Type u} [LinearOrder J] {A : Set J} {W : Type u} [LinearOrder W]
    [Nonempty W] : Nonempty (GapSum J A W) :=
  ⟨Sum.inrₗ (Sum.inlₗ (Classical.arbitrary W))⟩

open Classical in
/-- The splitting of `J` along a lower set. -/
noncomputable def gapSplit {J : Type u} [LinearOrder J] (A : Set J) (j : J) :
    GapLeft J A ⊕ₗ GapRight J A :=
  if h : j ∈ A then Sum.inlₗ ⟨j, h⟩ else Sum.inrₗ ⟨j, h⟩

theorem gapSplit_strict {J : Type u} [LinearOrder J] {A : Set J} (hA : IsLowerSet A) :
    StrictMono (gapSplit A) := by
  intro a b hab
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
  · rw [gapSplit, gapSplit, dite_eq_left ha, dite_eq_left hb]
    exact (Sum.Lex.inl_lt_inl_iff).mpr (Subtype.mk_lt_mk.mpr hab)
  · rw [gapSplit, gapSplit, dite_eq_left ha, dite_eq_right hb]
    exact Sum.Lex.inl_lt_inr _ _
  · exact (ha (hA hab.le hb)).elim
  · rw [gapSplit, gapSplit, dite_eq_right ha, dite_eq_right hb]
    exact (Sum.Lex.inr_lt_inr_iff).mpr (Subtype.mk_lt_mk.mpr hab)

theorem gapSplit_surj {J : Type u} [LinearOrder J] (A : Set J) :
    Function.Surjective (gapSplit A) := by
  intro x
  cases hx : ofLex x with
  | inl l =>
    refine ⟨l.1, ?_⟩
    rw [eq_inlₗ hx, gapSplit, dite_eq_left l.2]
  | inr r =>
    refine ⟨r.1, ?_⟩
    rw [eq_inrₗ hx, gapSplit, dite_eq_right r.2]

/-- `J` is the sum of the two sides of a cut. -/
noncomputable def gapIso {J : Type u} [LinearOrder J] {A : Set J} (hA : IsLowerSet A) :
    J ≃o (GapLeft J A ⊕ₗ GapRight J A) :=
  OrderIso.ofRelIsoLT (RelIso.ofSurjective
    (OrderEmbedding.ofStrictMono (gapSplit A) (gapSplit_strict hA)).ltEmbedding
    (gapSplit_surj A))

theorem gapIso_apply {J : Type u} [LinearOrder J] {A : Set J} (hA : IsLowerSet A) (j : J) :
    gapIso hA j = gapSplit A j := rfl

theorem gapSplit_mem {J : Type u} [LinearOrder J] (A : Set J) (j : J) (h : j ∈ A) :
    gapSplit A j = Sum.inlₗ ⟨j, h⟩ := by
  simp [gapSplit, h]

theorem gapSplit_nmem {J : Type u} [LinearOrder J] (A : Set J) (j : J) (h : j ∉ A) :
    gapSplit A j = Sum.inrₗ ⟨j, h⟩ := by
  simp [gapSplit, h]


section Transfer

variable {L R : Type u} [LinearOrder L] [Nonempty L] [LinearOrder R] [Nonempty R]

/-- Replace the standard strip `ℕ ×ₗ lvlOrder μ` of `MTop μ` by a strip order `W` containing it. -/
noncomputable def stripSwap (μ : Cardinal.{u}) {W : Type u} [LinearOrder W]
    (ι : (ℕ ×ₗ lvlOrder μ) ↪o W) :
    MTop (L := L) (R := R) μ ↪o (L ⊕ₗ (W ⊕ₗ R)) :=
  OrderEmbedding.ofStrictMono
    (fun x => match ofLex x with
      | Sum.inl l => Sum.inlₗ l
      | Sum.inr y => match ofLex y with
        | Sum.inl h => Sum.inrₗ (Sum.inlₗ (ι h))
        | Sum.inr r => Sum.inrₗ (Sum.inrₗ r)) (by
    intro x y hxy
    cases hx : ofLex x with
    | inl xl =>
      cases hy : ofLex y with
      | inl yl =>
        have hlt : xl < yl := by
          rw [eq_inlₗ hx, eq_inlₗ hy] at hxy
          exact (Sum.Lex.inl_lt_inl_iff).mp hxy
        simp only [hx, hy]
        exact (Sum.Lex.inl_lt_inl_iff).mpr hlt
      | inr yz =>
        cases hz : ofLex yz with
        | inl h =>
          simp only [hx, hy, hz]
          exact Sum.Lex.inl_lt_inr _ _
        | inr r =>
          simp only [hx, hy, hz]
          exact Sum.Lex.inl_lt_inr _ _
    | inr xz =>
      cases hy : ofLex y with
      | inl yl =>
        exfalso
        rw [eq_inrₗ hx, eq_inlₗ hy] at hxy
        exact Sum.Lex.not_inr_le_inl hxy.le
      | inr yz =>
        have hlt : xz < yz := by
          rw [eq_inrₗ hx, eq_inrₗ hy] at hxy
          exact (Sum.Lex.inr_lt_inr_iff).mp hxy
        cases hxz : ofLex xz with
        | inl hx' =>
          cases hyz : ofLex yz with
          | inl hy' =>
            have : hx' < hy' := by
              rw [eq_inlₗ hxz, eq_inlₗ hyz] at hlt
              exact (Sum.Lex.inl_lt_inl_iff).mp hlt
            simp only [hx, hy, hxz, hyz]
            exact (Sum.Lex.inr_lt_inr_iff).mpr
              ((Sum.Lex.inl_lt_inl_iff).mpr (ι.lt_iff_lt.mpr this))
          | inr hy' =>
            simp only [hx, hy, hxz, hyz]
            exact (Sum.Lex.inr_lt_inr_iff).mpr (Sum.Lex.inl_lt_inr _ _)
        | inr hx' =>
          cases hyz : ofLex yz with
          | inl hy' =>
            exfalso
            rw [eq_inrₗ hxz, eq_inlₗ hyz] at hlt
            exact Sum.Lex.not_inr_le_inl hlt.le
          | inr hy' =>
            have : hx' < hy' := by
              rw [eq_inrₗ hxz, eq_inrₗ hyz] at hlt
              exact (Sum.Lex.inr_lt_inr_iff).mp hlt
            simp only [hx, hy, hxz, hyz]
            exact (Sum.Lex.inr_lt_inr_iff).mpr ((Sum.Lex.inr_lt_inr_iff).mpr this))


theorem stripSwap_inl (μ : Cardinal.{u}) {W : Type u} [LinearOrder W]
    (ι : (ℕ ×ₗ lvlOrder μ) ↪o W) (l : L) :
    stripSwap (R := R) μ ι (Sum.inlₗ l) = Sum.inlₗ l := rfl

theorem stripSwap_inr (μ : Cardinal.{u}) {W : Type u} [LinearOrder W]
    (ι : (ℕ ×ₗ lvlOrder μ) ↪o W) (r : R) :
    stripSwap (L := L) μ ι (Sum.inrₗ (Sum.inrₗ r)) = Sum.inrₗ (Sum.inrₗ r) := rfl

theorem stripSwap_mid (μ : Cardinal.{u}) {W : Type u} [LinearOrder W]
    (ι : (ℕ ×ₗ lvlOrder μ) ↪o W) (h : ℕ ×ₗ lvlOrder μ) :
    stripSwap (L := L) (R := R) μ ι (Sum.inrₗ (Sum.inlₗ h)) = Sum.inrₗ (Sum.inlₗ (ι h)) := rfl

theorem stripSwap_base (μ : Cardinal.{u}) {W : Type u} [LinearOrder W]
    (ι : (ℕ ×ₗ lvlOrder μ) ↪o W) (x : L ⊕ₗ R) :
    stripSwap (L := L) (R := R) μ ι (baseInto (L := L) (R := R) μ x) =
      match ofLex x with
      | Sum.inl l => Sum.inlₗ l
      | Sum.inr r => Sum.inrₗ (Sum.inrₗ r) := by
  rw [baseInto_apply]
  cases hx : ofLex x with
  | inl l => simp [baseIntoFun, hx]; rfl
  | inr r => simp [baseIntoFun, hx]; rfl

/-- The exhaustion of `infra_615_two_sided` at an explicit cut `(A, Aᶜ)` of `J`, exposing the
standard enlargement.  Only the sum decomposition `J ≃o A ⊕ₗ Aᶜ` of `gapIso` is used. -/
theorem infra_615_gap_exhaust (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra_615_closed P)
    (J : Type u) [LinearOrder J] [Nonempty J] (hJ : #J = μ) (A : Set J) (hA : IsLowerSet A)
    (hAn : A.Nonempty) (hBn : Aᶜ.Nonempty)
    {B : Model K.τ} (f : Language.Embedding K.τ (P.E.obj J).carrier B.carrier)
    (hB : K.Mem B) (hf : K.Strong f) (hc : Model.card B = μ) :
    haveI : Nonempty (GapLeft J A) := ⟨⟨hAn.some, hAn.some_mem⟩⟩
    haveI : Nonempty (GapRight J A) := ⟨⟨hBn.some, hBn.some_mem⟩⟩
    ∃ g : Language.Embedding K.τ B.carrier
        (P.E.obj (MTop (L := GapLeft J A) (R := GapRight J A) μ)).carrier,
      K.Strong g ∧ ∀ a, g (f a) = P.E.map
        ((gapIso hA).toOrderEmbedding.trans (baseInto (L := GapLeft J A) (R := GapRight J A) μ)) a := by
  haveI : Nonempty (GapLeft J A) := ⟨⟨hAn.some, hAn.some_mem⟩⟩
  haveI : Nonempty (GapRight J A) := ⟨⟨hBn.some, hBn.some_mem⟩⟩
  have hμel : μ ∈ P.eligible := hμ.1
  have hμinf : ℵ₀ ≤ μ := P.aleph0_le hμel
  let L := GapLeft J A
  let R := GapRight J A
  have h0 : #(L ⊕ₗ R) = μ :=
    (Cardinal.mk_congr (gapIso hA).toEquiv).symm.trans hJ
  let iso := gapIso hA
  let fBase : Language.Embedding K.τ (P.E.obj (L ⊕ₗ R)).carrier B.carrier :=
    f.comp (P.E.map iso.symm.toOrderEmbedding)
  have hfBase : K.Strong fBase :=
    K.strong_trans _ _ (P.E.map_strong _) hf
  obtain ⟨g, hg, hfix⟩ := infra_615_middle_exhaust (L := L) (R := R) P hμ h0 fBase hB hfBase hc
  refine ⟨g, hg, fun a => ?_⟩
  have hback : fBase (P.E.map iso.toOrderEmbedding a) = f a := by
    have he : iso.toOrderEmbedding.trans iso.symm.toOrderEmbedding =
        (OrderIso.refl J).toOrderEmbedding := by
      ext x
      exact iso.symm_apply_apply x
    have happ :
        P.E.map iso.symm.toOrderEmbedding (P.E.map iso.toOrderEmbedding a) =
          P.E.map (iso.toOrderEmbedding.trans iso.symm.toOrderEmbedding) a := by
      simpa [Language.Embedding.comp_apply] using
        (congrArg (fun e => e a)
          (P.E.map_comp iso.toOrderEmbedding iso.symm.toOrderEmbedding)).symm
    rw [show fBase (P.E.map iso.toOrderEmbedding a) =
        f (P.E.map iso.symm.toOrderEmbedding (P.E.map iso.toOrderEmbedding a)) from rfl,
      happ, he, P.E.map_id, Language.Embedding.refl_apply]
  rw [← hback, hfix]
  simpa [Language.Embedding.comp_apply] using
    (congrArg (fun e => e a)
      (P.E.map_comp iso.toOrderEmbedding (baseInto (L := L) (R := R) μ))).symm

end Transfer

section Strip

/-- **Proposition 6.15 for a prescribed strip order** (`G = P.E`), at a cut of `J`.  If a level-size
order `W` with countably many disjoint convex level-size substrips `V n` carries a copy `ι` of the
fibers `ℕ ×ₗ lvlOrder μ` with the `n`-th block in `V n`, then at any cut `(A, Aᶜ)` of `J` (a nonempty
lower set with nonempty complement; in Lemma 8.3 a genuine gap) every same-level extension of
`P.E(J)` embeds strongly over `P.E(J)` into `P.E(A + W + Aᶜ)`.  The paper's strip is arbitrary; this
form covers every strip containing the standard fibers (in particular the padded saturated strips of
Lemma 8.3), and is deduced from `infra_615_middle_exhaust` by transport along `ι`. -/
theorem infra_615_gap_transfer (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra_615_closed P)
    (J : Type u) [LinearOrder J] [Nonempty J] (hJ : #J = μ)
    (A : Set J) (hA : IsLowerSet A) (hAn : A.Nonempty) (hBn : Aᶜ.Nonempty)
    (W : Type u) [LinearOrder W] [Nonempty W] (ι : (ℕ ×ₗ lvlOrder μ) ↪o W) :
    ∃ emb : J ↪o GapSum J A W,
      (∀ j (h : j ∈ A), emb j = Sum.inlₗ ⟨j, h⟩) ∧
      (∀ j (h : j ∉ A), emb j = Sum.inrₗ (Sum.inrₗ ⟨j, h⟩)) ∧
      ∀ (B : Model K.τ)
        (f : Language.Embedding K.τ (P.E.obj J).carrier B.carrier),
        K.Mem B → K.Strong f → Model.card B = μ →
        ∃ g : Language.Embedding K.τ B.carrier (P.E.obj (GapSum J A W)).carrier,
          K.Strong g ∧ ∀ a, g (f a) = P.E.map emb a := by
  haveI : Nonempty (GapLeft J A) := ⟨⟨hAn.some, hAn.some_mem⟩⟩
  haveI : Nonempty (GapRight J A) := ⟨⟨hBn.some, hBn.some_mem⟩⟩
  let L := GapLeft J A
  let R := GapRight J A
  let emb0 : J ↪o MTop (L := L) (R := R) μ :=
    (gapIso hA).toOrderEmbedding.trans (baseInto (L := L) (R := R) μ)
  let emb : J ↪o GapSum J A W := emb0.trans (stripSwap (L := L) (R := R) μ ι)
  refine ⟨emb, ?_, ?_, ?_⟩
  · intro j h
    show stripSwap (L := L) (R := R) μ ι (baseInto (L := L) (R := R) μ (gapIso hA j)) = _
    rw [gapIso_apply, gapSplit_mem _ _ h, stripSwap_base]
    rfl
  · intro j h
    show stripSwap (L := L) (R := R) μ ι (baseInto (L := L) (R := R) μ (gapIso hA j)) = _
    rw [gapIso_apply, gapSplit_nmem _ _ h, stripSwap_base]
    rfl
  · intro B f hB hf hc
    obtain ⟨g, hg, hfix⟩ := infra_615_gap_exhaust P hμ J hJ A hA hAn hBn f hB hf hc
    refine ⟨(P.E.map (stripSwap (L := L) (R := R) μ ι)).comp g,
      K.strong_trans _ _ hg (P.E.map_strong _), fun a => ?_⟩
    rw [Language.Embedding.comp_apply, hfix a]
    exact (congrArg (fun e => e a) (P.E.map_comp emb0 (stripSwap (L := L) (R := R) μ ι))).symm

end Strip

section Arbitrary

/-- **Proposition 6.15 at the paper's strength** (`G = P.E`): insert into `J` an *arbitrary* fresh
convex strip of size `µ` with countably many disjoint convex substrips, each of size `µ`, and call
the result `A⁺ = P.E(J⁺)`.  No padding of the substrips is assumed: the paper's proof only uses that
`G(S ∪ V)` is a level object "because `|V| = µ`" (p. 49).  Then every same-level extension of `A = P.E(J)`
embeds strongly into `A⁺` over `A`.  `J⁺` is `J ⊔ strip`, with `J` order-embedded by `emb` and the
strip a convex region disjoint from the image.  The proof is the `ω`-tower of `infra_615_tower_exhaust`
(`FreshStripAbstract.lean`) over `X n = range emb ∪ V 0 ∪ … ∪ V (n-1)`, each stage realized in the next
substrip by `infra_615_realize_in_substrip`: by model saturation of `G(S ∪ V)`, which is a level object
"because `|V| = µ`", no placement lemma is needed. -/
theorem fid_615_arbitrary_strip (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra_615_closed P)
    (J : Type u) [LinearOrder J] [Nonempty J] (hJ : #J = μ)
    (Jplus : Type u) [LinearOrder Jplus] [Nonempty Jplus] (emb : J ↪o Jplus)
    (strip : Set Jplus) (V : ℕ → Set Jplus)
    (hJplus : #Jplus = μ) (hstrip : IsConvexRegion strip) (hscard : #strip = μ)
    (hV : ∀ n, IsConvexRegion (V n) ∧ #(V n) = μ ∧ V n ⊆ strip)
    (hVd : Pairwise (Function.onFun Disjoint V))
    (hcover : Set.range emb ∪ strip = Set.univ) (hdisj : Disjoint (Set.range emb) strip) :
    ∀ (B : Model K.τ) (f : Language.Embedding K.τ (P.E.obj J).carrier B.carrier),
      K.Mem B → K.Strong f → Model.card B = μ →
      ∃ g : Language.Embedding K.τ B.carrier (P.E.obj Jplus).carrier,
        K.Strong g ∧ ∀ a, g (f a) = P.E.map emb a := by
  intro B f hB hf hcard
  classical
  have hVne : ∀ n, V n ∩ Set.range emb = ∅ := fun n =>
    Set.eq_empty_of_forall_notMem fun x hx =>
      Set.disjoint_left.mp hdisj hx.2 ((hV n).2.2 hx.1)
  have hside : ∀ {C : Set Jplus}, IsConvexRegion C → ∀ x, x ∉ C →
      (∀ a ∈ C, x < a) ∨ (∀ a ∈ C, a < x) := by
    intro C hC x hx
    by_contra h
    push Not at h
    obtain ⟨⟨a1, ha1, h1⟩, ⟨a2, ha2, h2⟩⟩ := h
    exact hx (hC a1 ha1 a2 ha2 x h1 h2)
  let Xs : ℕ → Set Jplus := fun n => Set.range emb ∪ ⋃ m, ⋃ (_ : m < n), V m
  have hX0 : ∀ n, Set.range emb ⊆ Xs n := fun n => Set.subset_union_left
  have hXV : ∀ n m, m < n → V m ⊆ Xs n := fun n m hm x hx =>
    Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm, hx⟩⟩)
  have hnot : ∀ n, ∀ x ∈ Xs n, x ∉ V n := by
    intro n x hx hxV
    rcases hx with hx | hx
    · exact Set.disjoint_left.mp hdisj hx ((hV n).2.2 hxV)
    · obtain ⟨m, hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hm, hx⟩ := Set.mem_iUnion.mp hx
      exact Set.disjoint_left.mp (hVd (Nat.ne_of_lt hm)) hx hxV
  have hdiff : ∀ n, Xs (n + 1) \ Xs n = V n := by
    intro n
    ext x
    constructor
    · rintro ⟨hx, hxn⟩
      rcases hx with hx | hx
      · exact (hxn (hX0 n hx)).elim
      · obtain ⟨m, hx⟩ := Set.mem_iUnion.mp hx
        obtain ⟨hm, hx⟩ := Set.mem_iUnion.mp hx
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
        · exact (hxn (hXV n m hm hx)).elim
        · exact hm ▸ hx
    · intro hx
      exact ⟨hXV (n + 1) n (Nat.lt_succ_self n) hx, fun h => hnot n x h hx⟩
  have hmono : ∀ n, Xs n ⊆ Xs (n + 1) := by
    intro n x hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · obtain ⟨m, hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hm, hx⟩ := Set.mem_iUnion.mp hx
      exact Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm.trans (Nat.lt_succ_self n), hx⟩⟩)
  have hrange : #(Set.range emb) = μ := by rw [mk_range_eq emb emb.injective, hJ]
  let T : StripTower Jplus J μ :=
    { X := Xs
      emb := emb
      mono := hmono
      base := fun j => hX0 0 ⟨j, rfl⟩
      card_base := hJ
      card := fun n => le_antisymm ((mk_set_le _).trans_eq hJplus)
        (hrange.symm.le.trans (mk_le_mk_of_subset (hX0 n)))
      fresh_cardX := fun n => by rw [hdiff n]; exact (hV n).2.1
      side := fun n x hx => by
        rw [hdiff n]
        exact hside (hV n).1 x (hnot n x hx) }
  exact infra_615_tower_exhaust P hμ T f hB hf hcard


open Classical in
/-- The embedding of `J` into the enlargement `GapSum J A W` (left of the strip on `A`, right of it
off `A`). -/
noncomputable def gapEmbFun {J : Type u} [LinearOrder J] (A : Set J) (W : Type u) [LinearOrder W]
    (j : J) : GapSum J A W :=
  if h : j ∈ A then Sum.inlₗ ⟨j, h⟩ else Sum.inrₗ (Sum.inrₗ ⟨j, h⟩)

theorem gapEmbFun_strict {J : Type u} [LinearOrder J] {A : Set J} (hA : IsLowerSet A)
    (W : Type u) [LinearOrder W] : StrictMono (gapEmbFun A W) := by
  intro a b hab
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
  · simp only [gapEmbFun, dif_pos ha, dif_pos hb]
    exact (Sum.Lex.inl_lt_inl_iff).mpr (Subtype.mk_lt_mk.mpr hab)
  · simp only [gapEmbFun, dif_pos ha, dif_neg hb]
    exact Sum.Lex.inl_lt_inr _ _
  · exact (ha (hA hab.le hb)).elim
  · simp only [gapEmbFun, dif_neg ha, dif_neg hb]
    exact (Sum.Lex.inr_lt_inr_iff).mpr ((Sum.Lex.inr_lt_inr_iff).mpr (Subtype.mk_lt_mk.mpr hab))

/-- The strip summand of the enlargement. -/
def gapStripIn {J : Type u} [LinearOrder J] (A : Set J) (W : Type u) [LinearOrder W] :
    W ↪o GapSum J A W :=
  OrderEmbedding.ofStrictMono (fun w => Sum.inrₗ (Sum.inlₗ w)) (fun a b h =>
    (Sum.Lex.inr_lt_inr_iff).mpr ((Sum.Lex.inl_lt_inl_iff).mpr h))

theorem gapStripIn_convex {J : Type u} [LinearOrder J] (A : Set J) {W : Type u} [LinearOrder W]
    {C : Set W} (hC : IsConvexRegion C) : IsConvexRegion (gapStripIn A W '' C) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ c hac hcb
  rcases h : ofLex c with x | y
  · have hc : c = Sum.inlₗ x := eq_inlₗ h
    subst hc
    exact absurd hac (not_le.mpr (Sum.Lex.inl_lt_inr _ _))
  · have hc : c = Sum.inrₗ y := eq_inrₗ h
    subst hc
    rcases h2 : ofLex y with w | r
    · have hy : y = Sum.inlₗ w := eq_inlₗ h2
      subst hy
      refine ⟨w, hC a ha b hb w ?_ ?_, rfl⟩
      · exact (gapStripIn A W).le_iff_le.mp hac
      · exact (gapStripIn A W).le_iff_le.mp hcb
    · have hy : y = Sum.inrₗ r := eq_inrₗ h2
      subst hy
      exact absurd hcb (not_le.mpr ((Sum.Lex.inr_lt_inr_iff).mpr (Sum.Lex.inl_lt_inr _ _)))

/-- **Proposition 6.15 for an arbitrary strip, at a cut of `J`.** `infra_615_gap_transfer` with the
hypothesis "`W` contains a copy of the standard fibers `ℕ ×ₗ lvlOrder μ`" replaced by the paper's:
`W` has size `µ` and countably many pairwise disjoint convex substrips `V n` of size `µ`.  The cut may
be at an end (`A` any lower set).  Deduced from `fid_615_arbitrary_strip` with `J⁺ = GapSum J A W`. -/
theorem infra_615_gap_transfer_arbitrary (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra_615_closed P)
    (J : Type u) [LinearOrder J] [Nonempty J] (hJ : #J = μ)
    (A : Set J) (hA : IsLowerSet A)
    (W : Type u) [LinearOrder W] [Nonempty W] (hW : #W = μ) (V : ℕ → Set W)
    (hV : ∀ n, IsConvexRegion (V n) ∧ #(V n) = μ) (hVd : Pairwise (Function.onFun Disjoint V)) :
    ∃ emb : J ↪o GapSum J A W,
      (∀ j (h : j ∈ A), emb j = Sum.inlₗ ⟨j, h⟩) ∧
      (∀ j (h : j ∉ A), emb j = Sum.inrₗ (Sum.inrₗ ⟨j, h⟩)) ∧
      ∀ (B : Model K.τ)
        (f : Language.Embedding K.τ (P.E.obj J).carrier B.carrier),
        K.Mem B → K.Strong f → Model.card B = μ →
        ∃ g : Language.Embedding K.τ B.carrier (P.E.obj (GapSum J A W)).carrier,
          K.Strong g ∧ ∀ a, g (f a) = P.E.map emb a := by
  have hμinf : ℵ₀ ≤ μ := P.aleph0_le hμ.1
  let emb : J ↪o GapSum J A W := OrderEmbedding.ofStrictMono (gapEmbFun A W) (gapEmbFun_strict hA W)
  refine ⟨emb, fun j h => by simp [emb, gapEmbFun, h], fun j h => by simp [emb, gapEmbFun, h], ?_⟩
  have hcard : #(GapSum J A W) = μ := by
    apply le_antisymm
    · change #(GapLeft J A ⊕ (W ⊕ GapRight J A)) ≤ μ
      rw [mk_sum, mk_sum, lift_id, lift_id, lift_id, lift_id, hW]
      have hL : #(GapLeft J A) ≤ μ := hJ ▸ mk_subtype_le _
      have hR : #(GapRight J A) ≤ μ := hJ ▸ mk_subtype_le _
      calc #(GapLeft J A) + (μ + #(GapRight J A)) ≤ μ + (μ + μ) := add_le_add hL (add_le_add le_rfl hR)
        _ = μ := by rw [add_eq_self hμinf, add_eq_self hμinf]
    · rw [← hW]
      exact mk_le_of_injective (gapStripIn A W).injective
  have hstrip : #(Set.range (gapStripIn A W)) = μ := by
    rw [mk_range_eq _ (gapStripIn A W).injective, hW]
  intro B f hB hf hc
  exact (fid_615_arbitrary_strip P hμ J hJ (GapSum J A W) emb (Set.range (gapStripIn A W))
    (fun n => gapStripIn A W '' V n) hcard
    (by
      have := gapStripIn_convex (J := J) A (W := W) (C := Set.univ) (fun a _ b _ c _ _ => Set.mem_univ c)
      rwa [Set.image_univ] at this) hstrip
    (fun n => ⟨gapStripIn_convex (J := J) A (W := W) (hV n).1, by rw [mk_image_eq (gapStripIn A W).injective]; exact (hV n).2,
      Set.image_subset_range _ _⟩)
    (fun m n hmn => (Set.disjoint_image_iff (gapStripIn A W).injective).mpr (hVd hmn))
    (by
      ext x
      simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      rcases h : ofLex x with l | y
      · have hx : x = Sum.inlₗ l := eq_inlₗ h
        exact Or.inl ⟨l.1, by subst hx; simp [emb, gapEmbFun, l.2]⟩
      · have hx : x = Sum.inrₗ y := eq_inrₗ h
        rcases h2 : ofLex y with w | r
        · have hy : y = Sum.inlₗ w := eq_inlₗ h2
          exact Or.inr ⟨w, by subst hx; subst hy; rfl⟩
        · have hy : y = Sum.inrₗ r := eq_inrₗ h2
          exact Or.inl ⟨r.1, by subst hx; subst hy; simp [emb, gapEmbFun, r.2]⟩)
    (by
      rw [Set.disjoint_left]
      rintro _ ⟨j, rfl⟩ ⟨w, hw⟩
      by_cases h : j ∈ A
      · have : emb j = Sum.inlₗ ⟨j, h⟩ := by simp [emb, gapEmbFun, h]
        rw [this] at hw
        exact (Sum.Lex.inl_lt_inr _ _).ne' hw
      · have : emb j = Sum.inrₗ (Sum.inrₗ ⟨j, h⟩) := by simp [emb, gapEmbFun, h]
        rw [this] at hw
        exact ((Sum.Lex.inr_lt_inr_iff).mpr (Sum.Lex.inl_lt_inr _ _)).ne hw)) B f hB hf hc

end Arbitrary

end AEC
