module

public import AEC.Section6.FreshStrip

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

/-- **One-substrip realization (arbitrary convex substrip).** Step of the paper's proof of
Proposition 6.15 for an arbitrary strip: "`G(S ∪ V)` is a level object because `|V| = µ`" and every
element of `G(S ∪ V)` is a term over positions of `S ∪ V`.  This is `infra_615_realize_at_cut` with the
standard fiber `lvlOrder μ ↪o Jt` replaced by an arbitrary convex region `Vs` of size `μ` (which need
not contain a well-ordered copy of `μ`): a bounded tuple of a strong `μ`-extension of `E(I)` lifts to
`E(Jt)`, `I` embedded by `slotEmb`, every slot lying on one side of `Vs` (`color`). Proof: model
saturation of `E(S ∪ Vs)` over a bounded support, Lemma 6.14 for the colored supports. -/
theorem infra_615_realize_in_substrip
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra_615_closed P)
    {I : Type u} [LinearOrder I] [Nonempty I]
    (hI : #I = μ)
    {Jt : Type u} [LinearOrder Jt] [Nonempty Jt]
    (slotEmb : I ↪o Jt) (Vs : Set Jt) (hVc : IsConvexRegion Vs) (hVcard : #Vs = μ)
    (color : I → ℕ)
    (hltF : ∀ i, ∀ a ∈ Vs, slotEmb i < a ↔ color i = 0)
    (hFlt : ∀ i, ∀ a ∈ Vs, a < slotEmb i ↔ color i = 1)
    (hJcard : #Jt = μ)
    {B : Model K.τ}
    (incl : Language.Embedding K.τ (P.E.obj I).carrier B.carrier)
    (hB : K.Mem B) (hstrong : K.Strong incl) (hcard : Model.card B = μ)
    {α : Type u} (d : α → B.carrier) (hα : #α < μ) :
    ∃ z : α → (P.E.obj Jt).carrier,
      LiftsTuple P.E P.D hB incl μ slotEmb d z := by
  sorry

/-- **Proposition 6.15 for an arbitrary strip, at a cut of `J`.** `infra_615_gap_transfer` with the
hypothesis "`W` contains a copy of the standard fibers `ℕ ×ₗ lvlOrder μ`" replaced by the paper's:
`W` has size `µ` and countably many pairwise disjoint convex substrips `V n` of size `µ`.  The cut may
be at an end (`A` any lower set).  Proof: the `ω`-tower of `infra_615_middle_exhaust` with each stage
realized by `infra_615_realize_in_substrip` in the next substrip `V n`. -/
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
  sorry

/-- **Proposition 6.15 at the paper's strength** (`G = P.E`): insert into `J` an *arbitrary* fresh
convex strip of size `µ` with countably many disjoint convex substrips, each of size `µ`, and call
the result `A⁺ = P.E(J⁺)`.  No padding of the substrips is assumed: the paper's proof only uses that
`G(S ∪ V)` is a level object "because `|V| = µ`" (p. 49).  Then every same-level extension of `A = P.E(J)`
embeds strongly into `A⁺` over `A`.  `J⁺` is `J ⊔ strip`, with `J` order-embedded by `emb` and the
strip a convex region disjoint from the image.  Open: needs the `MSeg` tower of `FreshStrip.lean`
over an abstract strip.  `infra_615_realize_at_cut` is abstract in the base but asks for a copy of
`lvlOrder μ` inside the fiber; for an arbitrary substrip the one-substrip step has to be redone as
in the paper, by model saturation of `G(S ∪ V)` (every element of `G(S ∪ V)` is a term over positions
of `S ∪ V`, so no placement lemma is needed). -/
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
  sorry

end Arbitrary

end AEC
