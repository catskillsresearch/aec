module

public import AEC.Section6.FreshStripAbstract

@[expose] public section

/-!
# Proposition 6.15 for a prescribed strip order

Proposition 6.15 inserts into `J` a fresh convex strip of size `µ` with countably many disjoint
convex substrips, each of size `µ`.  `fid_615_arbitrary_strip` is that statement for `G = P.E` and an
arbitrary strip; `infra_615_gap_transfer_arbitrary` is its form at a cut of `J` (Lemma 8.3 invokes it
with a prescribed saturated strip `W`), and `infra_615_strip_enlargement` supplies the standard
enlargement `J ⊕ₗ (ℕ ×ₗ lvlOrder μ)`.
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


section Arbitrary

/-- **The `ω`-tower of a fresh strip.** The order-theoretic content of Proposition 6.15: an enlargement
`Jplus = range emb ⊔ strip` with a convex strip of size `μ` carrying countably many disjoint convex
substrips of size `μ` gives a `StripTower` over `emb` (stage `n` is `range emb ∪ V 0 ∪ … ∪ V (n-1)`). -/
theorem infra_615_stripTower_of_strip {μ : Cardinal.{u}}
    (J : Type u) [LinearOrder J] [Nonempty J] (hJ : #J = μ)
    (Jplus : Type u) [LinearOrder Jplus] [Nonempty Jplus] (emb : J ↪o Jplus)
    (strip : Set Jplus) (V : ℕ → Set Jplus)
    (hJplus : #Jplus = μ) (hstrip : IsConvexRegion strip) (hscard : #strip = μ)
    (hV : ∀ n, IsConvexRegion (V n) ∧ #(V n) = μ ∧ V n ⊆ strip)
    (hVd : Pairwise (Function.onFun Disjoint V))
    (hcover : Set.range emb ∪ strip = Set.univ) (hdisj : Disjoint (Set.range emb) strip) :
    ∃ T : StripTower Jplus J μ, T.emb = emb ∧ ∀ n, T.X (n + 1) \ T.X n = V n := by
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
  exact ⟨T, rfl, hdiff⟩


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
  obtain ⟨T, hT, -⟩ := infra_615_stripTower_of_strip J hJ Jplus emb strip V hJplus hstrip hscard hV hVd hcover hdisj
  subst hT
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
  · simp only [gapEmbFun, dite_eq_left ha, dite_eq_left hb]
    exact (Sum.Lex.inl_lt_inl_iff).mpr (Subtype.mk_lt_mk.mpr hab)
  · simp only [gapEmbFun, dite_eq_left ha, dite_eq_right hb]
    exact Sum.Lex.inl_lt_inr _ _
  · exact (ha (hA hab.le hb)).elim
  · simp only [gapEmbFun, dite_eq_right ha, dite_eq_right hb]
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

/-- **Proposition 6.15 with an explicit strip** (`G = P.E`): `J` with a terminal strip
`ℕ ×ₗ lvlOrder μ`, whose fibers are countably many disjoint convex substrips of size `µ`, is an
enlargement `J⁺` into which every same-level extension of `P.E(J)` embeds over `P.E(J)`.  This is
`fid_615_arbitrary_strip` for the standard strip; the strip is only used to supply a concrete `J⁺`. -/
theorem infra_615_strip_enlargement
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra_615_closed P)
    (J : Type u) [LinearOrder J] [Nonempty J] (hJ : #J = μ) :
    ∃ (Jplus : Type u) (_ : LinearOrder Jplus) (_ : Nonempty Jplus) (emb : J ↪o Jplus)
      (strip : Set Jplus) (V : ℕ → Set Jplus),
      #Jplus = μ ∧
      IsConvexRegion strip ∧ #strip = μ ∧
      (∀ n, IsConvexRegion (V n) ∧ #(V n) = μ ∧ V n ⊆ strip) ∧
      Pairwise (Function.onFun Disjoint V) ∧
      ∀ (B : Model K.τ)
        (f : Language.Embedding K.τ (P.E.obj J).carrier B.carrier),
        K.Mem B → K.Strong f → Model.card B = μ →
        ∃ g : Language.Embedding K.τ B.carrier (P.E.obj Jplus).carrier,
          K.Strong g ∧ ∀ a, g (f a) = P.E.map emb a := by
  have hμinf : ℵ₀ ≤ μ := P.aleph0_le hμ.1
  let H : Type u := ℕ ×ₗ lvlOrder μ
  haveI : Nonempty H := ⟨toLex (0, Classical.arbitrary (lvlOrder μ))⟩
  have hH : #H = μ := freshOrder_card hμinf
  let ι : H ↪o FreshOrder J μ :=
    OrderEmbedding.ofStrictMono (fun h => Sum.inrₗ h) (fun a b h => (Sum.Lex.inr_lt_inr_iff).mpr h)
  have hJplus : #(FreshOrder J μ) = μ := by
    apply le_antisymm
    · change #(J ⊕ H) ≤ μ
      rw [mk_sum, lift_id, lift_id, hJ, hH, add_eq_self hμinf]
    · exact hH.symm.trans_le (mk_le_of_injective (f := fun h => ι h) ι.injective)
  have hstrip : IsConvexRegion (Set.range ι) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ c hac hcb
    rcases h : ofLex c with x | y
    · have hc : c = Sum.inlₗ x := eq_inlₗ h
      subst hc
      exact absurd hac (not_le.mpr (Sum.Lex.inl_lt_inr _ _))
    · have hc : c = Sum.inrₗ y := eq_inrₗ h
      subst hc
      exact ⟨y, rfl⟩
  refine ⟨FreshOrder J μ, inferInstance, ⟨Sum.inlₗ (Classical.arbitrary J)⟩,
    sumLexEmbedLeftIncl J H, Set.range ι, freshFiber μ, hJplus, hstrip,
    by rw [mk_range_eq _ ι.injective, hH],
    fun n => ⟨freshFiber_convex μ n, freshFiber_card hμinf n, fun x hx => by
      obtain ⟨a, rfl⟩ := hx
      exact ⟨toLex (n, a), rfl⟩⟩,
    freshFiber_disjoint μ, ?_⟩
  intro B f hB hf hc
  refine fid_615_arbitrary_strip P hμ J hJ (FreshOrder J μ) (sumLexEmbedLeftIncl J H)
    (Set.range ι) (freshFiber μ) hJplus hstrip (by rw [mk_range_eq _ ι.injective, hH])
    (fun n => ⟨freshFiber_convex μ n, freshFiber_card hμinf n, fun x hx => by
      obtain ⟨a, rfl⟩ := hx
      exact ⟨toLex (n, a), rfl⟩⟩)
    (freshFiber_disjoint μ) ?_ ?_ B f hB hf hc
  · ext x
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    rcases h : ofLex x with l | y
    · exact Or.inl ⟨l, by rw [eq_inlₗ h]; rfl⟩
    · exact Or.inr ⟨y, (eq_inrₗ h).symm⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩ ⟨h, hh⟩
    exact (Sum.Lex.inl_lt_inr _ _).ne' hh

/-- **Proposition 6.15 for the standard two-sided strip.** Every same-level strong extension of
`E(L ⊕ₗ R)` embeds into `E(MTop)` over the inclusion that keeps `L` on the left of the strip and `R`
on the right.  This is `fid_615_arbitrary_strip` for `MTop = L ⊕ₗ (ℕ ×ₗ lvlOrder μ) ⊕ₗ R`. -/
theorem infra_615_middle_exhaust {L R : Type u} [LinearOrder L] [Nonempty L] [LinearOrder R]
    [Nonempty R]
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra_615_closed P)
    (h0 : #(L ⊕ₗ R) = μ)
    {B : Model K.τ}
    (f : Language.Embedding K.τ (P.E.obj (L ⊕ₗ R)).carrier B.carrier)
    (hB : K.Mem B) (hf : K.Strong f) (hcard : Model.card B = μ) :
    ∃ g : Language.Embedding K.τ B.carrier
        (P.E.obj (MTop (L := L) (R := R) μ)).carrier,
      K.Strong g ∧ ∀ a, g (f a) = P.E.map (baseInto (L := L) (R := R) μ) a := by
  have hμinf : ℵ₀ ≤ μ := P.aleph0_le hμ.1
  haveI : Nonempty (L ⊕ₗ R) := ⟨Sum.inlₗ (Classical.arbitrary L)⟩
  haveI : Nonempty (MTop (L := L) (R := R) μ) := ⟨Sum.inlₗ (Classical.arbitrary L)⟩
  refine (fid_615_arbitrary_strip P hμ (L ⊕ₗ R) h0 (MTop (L := L) (R := R) μ)
    (baseInto (L := L) (R := R) μ) (midStrip (L := L) (R := R) μ)
    (midV (L := L) (R := R) μ) (mtop_card hμinf h0) (midStrip_convex μ)
    (midStrip_card hμinf)
    (fun n => ⟨midV_convex μ n, midV_card hμinf n, midV_subset μ n⟩)
    (midV_disjoint μ) ?_ ?_ B f hB hf hcard)
  · ext x
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    rcases h : ofLex x with l | y
    · exact Or.inl ⟨Sum.inlₗ l, by rw [eq_inlₗ h]; rfl⟩
    · rcases h2 : ofLex y with p | r
      · exact Or.inr ⟨toLex (ofLex p), by
          rw [eq_inrₗ h, eq_inlₗ h2]; rfl⟩
      · exact Or.inl ⟨Sum.inrₗ r, by rw [eq_inrₗ h, eq_inrₗ h2]; rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨h, hh⟩
    rcases hz : ofLex z with l | r
    · rw [eq_inlₗ hz] at hh
      exact (Sum.Lex.inl_lt_inr _ _).ne' hh
    · rw [eq_inrₗ hz] at hh
      exact ((Sum.Lex.inr_lt_inr_iff).mpr (Sum.Lex.inl_lt_inr _ _)).ne hh

end Arbitrary

end AEC
