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

/-- The enlargement of `J` by a strip order `W` at the cut `c`: left side, `W`, right side. -/
abbrev StripSum (J : Type u) [LinearOrder J] (c : J) (W : Type u) [LinearOrder W] :=
  CutLeft J c ⊕ₗ (W ⊕ₗ CutRight J c)

instance StripSum.instNonempty {J : Type u} [LinearOrder J] {c : J} {W : Type u} [LinearOrder W]
    [Nonempty W] : Nonempty (StripSum J c W) :=
  ⟨Sum.inrₗ (Sum.inlₗ (Classical.arbitrary W))⟩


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

/-- The exhaustion of `infra_615_two_sided` at an explicit cut, exposing the standard enlargement. -/
theorem infra_615_cut_exhaust (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra_615_closed P)
    (J : Type u) [LinearOrder J] [Nonempty J] (hJ : #J = μ) (c r : J) (hr : c < r)
    {B : Model K.τ} (f : Language.Embedding K.τ (P.E.obj J).carrier B.carrier)
    (hB : K.Mem B) (hf : K.Strong f) (hc : Model.card B = μ) :
    haveI : Nonempty (CutLeft J c) := ⟨⟨c, le_rfl⟩⟩
    haveI : Nonempty (CutRight J c) := ⟨⟨r, hr⟩⟩
    ∃ g : Language.Embedding K.τ B.carrier
        (P.E.obj (MTop (L := CutLeft J c) (R := CutRight J c) μ)).carrier,
      K.Strong g ∧ ∀ a, g (f a) = P.E.map
        ((cutIso c).toOrderEmbedding.trans (baseInto (L := CutLeft J c) (R := CutRight J c) μ)) a := by
  haveI : Nonempty (CutLeft J c) := ⟨⟨c, le_rfl⟩⟩
  haveI : Nonempty (CutRight J c) := ⟨⟨r, hr⟩⟩
  have hμel : μ ∈ P.eligible := hμ.1
  have hμinf : ℵ₀ ≤ μ := P.aleph0_le hμel
  let L := CutLeft J c
  let R := CutRight J c
  have h0 : #(L ⊕ₗ R) = μ :=
    (Cardinal.mk_congr (cutIso c).toEquiv).symm.trans hJ
  let iso := cutIso c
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

/-- **Proposition 6.15 for a prescribed strip order** (`G = P.E`).  If a level-size order `W` with
countably many disjoint convex level-size substrips `V n` carries a copy `ι` of the fibers
`ℕ ×ₗ lvlOrder μ` with the `n`-th block in `V n`, then at a cut `c < r` of `J` every same-level
extension of `P.E(J)` embeds strongly over `P.E(J)` into `P.E(J_{≤c} + W + J_{>c})`.  The
paper's strip is arbitrary; this form covers every strip containing the standard fibers
(in particular the padded saturated strips of Lemma 8.3), and is deduced from
`infra_615_middle_exhaust` by transport along `ι`. -/
theorem infra_615_strip_transfer (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra_615_closed P)
    (J : Type u) [LinearOrder J] [Nonempty J] (hJ : #J = μ)
    (W : Type u) [LinearOrder W] [Nonempty W] (ι : (ℕ ×ₗ lvlOrder μ) ↪o W) :
    ∃ (c r : J), c < r ∧
      ∃ emb : J ↪o StripSum J c W,
        (∀ j (h : j ≤ c), emb j = Sum.inlₗ ⟨j, h⟩) ∧
        (∀ j (h : c < j), emb j = Sum.inrₗ (Sum.inrₗ ⟨j, h⟩)) ∧
        ∀ (B : Model K.τ)
          (f : Language.Embedding K.τ (P.E.obj J).carrier B.carrier),
          K.Mem B → K.Strong f → Model.card B = μ →
          ∃ g : Language.Embedding K.τ B.carrier (P.E.obj (StripSum J c W)).carrier,
            K.Strong g ∧ ∀ a, g (f a) = P.E.map emb a := by
  have hμel : μ ∈ P.eligible := hμ.1
  have hμinf : ℵ₀ ≤ μ := P.aleph0_le hμel
  let w := infra_615_cutWitness hμinf hJ
  let c : J := w.1
  obtain ⟨r, hr⟩ := w.2
  let L := CutLeft J c
  let R := CutRight J c
  haveI : Nonempty L := ⟨⟨c, le_rfl⟩⟩
  haveI : Nonempty R := ⟨⟨r, hr⟩⟩
  have h0 : #(L ⊕ₗ R) = μ :=
    (Cardinal.mk_congr (cutIso c).toEquiv).symm.trans hJ
  let emb0 : J ↪o MTop (L := L) (R := R) μ :=
    (cutIso c).toOrderEmbedding.trans (baseInto (L := L) (R := R) μ)
  let emb : J ↪o StripSum J c W := emb0.trans (stripSwap (L := L) (R := R) μ ι)
  refine ⟨c, r, hr, emb, ?_, ?_, ?_⟩
  · intro j h
    show stripSwap (L := L) (R := R) μ ι (baseInto (L := L) (R := R) μ (cutIso c j)) = _
    rw [cutIso_apply, splitFun_le _ _ h, stripSwap_base]
    rfl
  · intro j h
    show stripSwap (L := L) (R := R) μ ι (baseInto (L := L) (R := R) μ (cutIso c j)) = _
    rw [cutIso_apply, splitFun_gt _ _ h, stripSwap_base]
    rfl
  · intro B f hB hf hc
    obtain ⟨g, hg, hfix⟩ := infra_615_cut_exhaust P hμ J hJ c r hr f hB hf hc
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
