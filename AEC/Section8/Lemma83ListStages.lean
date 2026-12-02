module

public import AEC.Section8.Lemma83PieceMatch
public import AEC.Section8.Lemma83SampleData

@[expose] public section

/-!
# Lemma 8.3, bounded lists: the stages of `infra_83_bounded_list_match`

Paper (proof of Lemma 8.3, "Bounded horizontal arity", p. 63). Fix the template bundle `T`, a
closed well-ordered level `I`, the exhaustion `D`, the arity-bounded pieces `Piece` of `Y_I`
(`PieceSupport83`) and `n`. The proof proceeds in stages; each stage's output is a structure
bundling its witnesses with the clauses that later stages need, and every later stage is stated for
arbitrary earlier witnesses.

* (0) *the sample* (`SampleData83`, `infra_83_stage0_sample`): "Take an actual sample homogeneous at
  these arities, with a horizontal index set containing an order copy of `H` ... Choose the sample
  with order saturation above `λ`", chosen independently of the piece.
* (1) *the template piece* (`Stage1Data83`): a piece `X_I ≤ Y_u ≤ Y_I` holding a preimage `d` of the
  mark and the nested list, with the mark part of `d` at positions `m`.
* (2) *the bounded hull match* (`Stage2Data83`): an order copy `e : I ↪o S.α` and, for every finite
  support `s ⊆ I` of at most `q` indices, an embedding of the template hull piece of `s` into the
  sample sending generators to the moved bundles, compatibly along `s ⊆ t`: "The specified positions
  match those representing an actual tuple `u_*`".
* (3) *the matched piece* (`Stage3Data83`): "Extend the partial matches to embeddings of the entire
  orders `J_H, W_H` into the respective sample orders. In a recursion of at most `λ` steps, each next
  position specifies an order pattern over at most `λ` earlier positions, and sample order saturation
  realizes it": `J₀, ψ, e₀, gY`, the square `gY ∘ inclu = F(emb) ∘ F(e₀) ∘ ψ`, the actual tuple `u_*`
  read by `gY`, and "the images of `u_*` under the `λ` selected actual retractions belong to the
  embedded `X_H`, because their representing positions were included in the partial matching".
* (4) *the retraction count* `hcnt`, from (3) and the evaluation law of the Cor 6.16 family.
* (5) *the mark reading* `gY ∘ m = F ∘ markY`, from (3) (the mark is the first part of `u_*`).

The assembly into `ListPieceData83` then only re-bundles these witnesses.

Order of the stages. The matched positions of (2) come before `gY` of (3): the order maps of (3)
extend the partial map given by the hull match of (2), so (2) is an input of (3).
-/

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- **The arity of the sample for the `n`-th nested list.** The entries of `nestedList83 D Piece n`
have horizontal width at most `n + 1` (`PieceSupport83`: `|J| ≤ n` plus the base point); the
positions of the retraction images `r_i(u)` need one more index `i`; comparing two such positions
needs twice that (paper: "The positions representing `r_i(u)` in `J_H` ... require only the
additional index `i`. Comparing two such positions requires at most twice a fixed finite arity"). -/
def arity83 (n : ℕ) : ℕ := 2 * (n + 2)

section Stages

variable {P : SingleModelData K} {Pr : StationaryPrescription K oneVertexShape P.scheme}
  {X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    P.scheme.Object #I hI}
  {incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI)) (P.scheme.asSystem hI (Y I hI))}
  {mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))}

/-- **Stage 1: the template piece.** A piece `X_I ≤ Y_u ≤ Y_I` (`inclu ; j = incl`) holding a
preimage `d` of the mark `mk_I` and the entries of the `n`-th nested list, the mark part of `d` at
the positions `m`. -/
structure Stage1Data83 (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      P.scheme.Object #I hI)
    (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
        (P.scheme.asSystem hI (Y I hI)))
    (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI)))
    (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) (D : ℕ → Set I)
    (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier) (n : ℕ) : Type (u + 1) where
  Yu : P.scheme.Object #I hI
  inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI)) (P.scheme.asSystem hI Yu)
  j : SystemArrow K oneVertexShape (P.scheme.asSystem hI Yu) (P.scheme.asSystem hI (Y I hI))
  m : Fin Pr.n → ((P.scheme.asSystem hI Yu).obj PUnit.unit).carrier
  d : ULift.{u} (Fin Pr.n) ⊕ nestedList83 D (fun J => (Piece J : Set (Y I hI).model.carrier)) n →
    Occurrence K oneVertexShape (P.scheme.asSystem hI Yu)
  hj : SystemArrow.comp inclu j = incl I hI
  hjd : ∀ s, j.mapOcc (d s) = seqJoint (fun a : ULift.{u} (Fin Pr.n) => mk I hI a.down)
    (fun k => (Y I hI).occ k.1) s
  hdm : ∀ a, d (Sum.inl a) = ⟨PUnit.unit, m a.down⟩

/-- **Stage 1 (proved from `infra_83_piece_for_list`).** Paper (proof of Lemma 8.3): the piece
`Y_u` is built to contain the tested list; it exists because the `n`-th nested list is bounded
(`infra_83_nested_lists`). -/
theorem infra_83_stage1_piece (I : Type u) [LinearOrder I] [Nonempty I]
    (hI : #I ∈ P.eligible) (D : ℕ → Set I)
    (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier)
    (hDm : Monotone D) (hDc : ∀ z, ∃ n, z ∈ D n) (hDk : ∀ n, #(D n) < #I)
    (hPk : ∀ J, #(Piece J) ≤ ls K) (n : ℕ) :
    Nonempty (Stage1Data83 P Pr X Y incl mk I hI D Piece n) := by
  obtain ⟨hcard, -, -⟩ := infra_83_nested_lists (P.aleph0_lt hI) (P.ls_lt hI) D hDm hDc hDk
    (fun J => (Piece J : Set (Y I hI).model.carrier)) hPk
  obtain ⟨Yu, inclu, j, m, d, hj, hjd, hdm⟩ := infra_83_piece_for_list P (incl I hI)
    (fun a : ULift.{u} (Fin Pr.n) => mk I hI a.down)
    (fun k : nestedList83 D (fun J => (Piece J : Set (Y I hI).model.carrier)) n =>
      (Y I hI).occ k.1) (hcard n)
  exact ⟨⟨Yu, inclu, j, m, d, hj, hjd, hdm⟩⟩

variable (T : Template83Data P Pr X Y incl mk)

/-- **Stage 2: the bounded hull match.** An order copy `e : I ↪o S.α` of the index order in the
sample's horizontal index set and, for every support `s ⊆ I` with `1 ≤ |s| ≤ q`, an `L`-embedding
of the template hull piece of `s` into the sample structure sending the generators to the moved
bundles `base ∘ e`, compatible along `s ⊆ t`. -/
structure Stage2Data83 (n : ℕ) {lam : Cardinal.{u}}
    (sd : SampleData83 P Pr T.c (arity83 n) lam) (I : Type u) [LinearOrder I] where
  e : I ↪o sd.S.α
  m : ∀ s : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n},
    Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc s.1.card.pred).v ↪[LS83.pairLangM3 P.E Pr.n]
      sd.N
  gen : ∀ s p, m s (Quotient.mk _ (FirstOrder.Language.Term.var p)) =
    Hull83.bundleOf (fun i => sd.base (e i)) s.1
      (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr s.2.1)).symm p
  compat : ∀ {s t : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n}} (h : s.1 ⊆ t.1),
    (m t).comp (Hull83.hullMapEmb (Prod.map (placeSucc h s.2.1 t.2.1) id)
      (Hull83.tpPieceB_tp T.hc T.hcoh (placeSucc h s.2.1 t.2.1))) = m s

/-- **Stage 2 (proved from `infra_83_piece_matches_bounded_along` and `SampleData83.orderCopy`).**
The sample of stage 0 has a horizontal index set containing an order copy of the well-order `I`
(`#I ≤ lam`), and is homogeneous through arity `q`, so the template hull pieces of the supports
of at most `q` indices embed along it. -/
theorem infra_83_stage2_hull_match (n : ℕ) {lam : Cardinal.{u}}
    (sd : SampleData83 P Pr T.c (arity83 n) lam) (I : Type u) [LinearOrder I] [WellFoundedLT I]
    (hI : #I ≤ lam) : Nonempty (Stage2Data83 T n sd I) := by
  obtain ⟨e⟩ := sd.orderCopy I hI
  obtain ⟨m, hm1, hm2⟩ := infra_83_piece_matches_bounded_along
    (P := fun N _ => pairMAdmittedS2 P.E Pr.n N) T.hc T.hcoh sd.base sd.col_eq sd.hom e
  exact ⟨⟨e, m, hm1, hm2⟩⟩

/-- **Stage 3: the matched piece.** For the sample `sd`, the piece of stage 1 and the hull match of
stage 2: orders `J₀` with a strong `ψ : X_I → F(J₀)` and `e₀ : J₀ ↪o J`, and a strong
`gY : Y_u → F(Jp)` inside `F[M.Y]` with `gY ∘ inclu = F(emb) ∘ F(e₀) ∘ ψ` (the square); an actual
tuple `u_*` of the sample's `Y` beginning with the sample mark, read by `gY` along `d`
(`gY (d s) = F (u_* s)`: "the host-order embedding identifies `u` with `u_*`"); and `#I` many
codes of the Cor 6.16 family whose retractions send every entry of `u_*` into `gY[X_I]`: "The images
of `u_*` under the `λ` selected actual retractions belong to the embedded `X_H`, because their
representing positions were included in the partial matching". -/
structure Stage3Data83 (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) (D : ℕ → Set I)
    (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier)
    (s1 : Stage1Data83 P Pr X Y incl mk I hI D Piece n) (s2 : Stage2Data83 T n sd I) :
    Type (u + 1) where
  J0 : Type u
  [ordJ0 : LinearOrder J0]
  [neJ0 : Nonempty J0]
  ψ : Language.Embedding K.τ ((P.scheme.asSystem hI (X I hI)).obj PUnit.unit).carrier
    (P.E.obj J0).carrier
  e0 : J0 ↪o sd.J
  gY : Language.Embedding K.τ ((P.scheme.asSystem hI s1.Yu).obj PUnit.unit).carrier
    (P.E.obj sd.Jp).carrier
  ustar : ULift.{u} (Fin Pr.n) ⊕
      nestedList83 D (fun J => (Piece J : Set (Y I hI).model.carrier)) n →
    ((P.scheme.asSystem sd.M.hμ sd.M.Y).obj PUnit.unit).carrier
  ψ_strong : K.Strong ψ
  gY_strong : K.Strong gY
  gY_range : ∀ x, gY x ∈ Set.range sd.F
  X_square : ∀ x, gY (s1.inclu.onVertex PUnit.unit x) =
    P.E.map sd.emb (P.E.map e0 (ψ x))
  read : ∀ s, gY (s1.d s).2 = sd.F (ustar s)
  mark_u : ∀ a : ULift.{u} (Fin Pr.n), ustar (Sum.inl a) = markY sd.M a.down
  ret_X : ∃ Ret : Set sd.R.index, #I ≤ #Ret ∧ ∀ i ∈ Ret, ∀ s, ∃ y,
    sd.F (sd.M.incl.onVertex PUnit.unit ((sd.R.retr i).onVertex PUnit.unit (ustar s))) =
      gY (s1.inclu.onVertex PUnit.unit y)

attribute [instance] Stage3Data83.ordJ0 Stage3Data83.neJ0

/-- **Stage 3 (open).** Paper (proof of Lemma 8.3, "Bounded horizontal arity"): "The specified
positions match those representing an actual tuple `u_* ∈ Y` and its images under the corresponding
actual retractions. ... Extend the partial matches to embeddings of the entire orders `J_H, W_H`
into the respective sample orders. In a recursion of at most `λ` steps, each next position
specifies an order pattern over at most `λ` earlier positions, and sample order saturation realizes
it. The initial partial maps are order embeddings by the recorded comparisons. ... The host-order
embedding identifies `u` with `u_*` and embeds `X_H` into `X`. ... The images of `u_*` under the
`λ` selected actual retractions belong to the embedded `X_H`, because their representing positions
were included in the partial matching." Content: `Y_u ↪ Y_I ≅ F(Z_H)` through a support set
`S ⊆ Z_H` (`infra_83_FZ_piece_for_list`), the positions of the entries `d s` and of `r_i(d s)`
read off the hull match of stage 2 (arity `q`: `PieceSupport83`), the partial order map extended by
`infra_83_square_extension` (saturation of `J` and `W`, `StripSat83`), then `gY = F(e_Z) ∘ ψY`
(`infra_83_gY_strong_of_FZ`), the range clause by `infra_83_hull_image_closed` (`Y` closed under the
`Y`-language), and `X_H = F(J_H)` from `ColimitData83` for `ψ`.

**Not fillable in the present colors.** The paper's positions live in `J_H + W_H` with
`L_H = F(J_H + W_H)`; the Lean colors record the orders of the `J`- and `Z`-charts only, and the
template has no chart data for the `L`-pieces. See `HOLES-NOTES.md` ("Stage 3 analysis") for the
gaps and the sub-stub plan (3a)-(3g). -/
theorem infra_83_stage3_matched_piece (n : ℕ)
    (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ P.eligible)
    (D : ℕ → Set I) (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier)
    (hDm : Monotone D) (hDc : ∀ z, ∃ n, z ∈ D n) (hDk : ∀ n, #(D n) < #I)
    (hPm : Monotone Piece) (hPk : ∀ J, #(Piece J) ≤ ls K)
    (hPS : ∀ J, K.Strong (M := subM83 (Piece J)) (N := (Y I hI).model) (Piece J).subtype)
    (hPc : ∀ y, ∃ J, y ∈ Piece J) (hPsup : PieceSupport83 T I hI Piece)
    (s1 : Stage1Data83 P Pr X Y incl mk I hI D Piece n) (s2 : Stage2Data83 T n sd I) :
    Nonempty (Stage3Data83 T n sd I hI D Piece s1 s2) := by
  sorry

/-- **Stage 4: the retraction count (proved from stage 3).** At least `#I` codes of the Cor 6.16
family whose evaluation `G` sends every entry `gY (d s)` of the tested list into `gY[X_I]`: for
`i` in the retained set of stage 3, `G (code i) (gY (d s)) = G (code i) (F (u_* s)) =
F (incl (retr_i (u_* s)))` (`SampleData83.G_eval`), which lies in `gY[X_I]`. -/
theorem infra_83_stage4_hcnt (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) (D : ℕ → Set I)
    (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier)
    (s1 : Stage1Data83 P Pr X Y incl mk I hI D Piece n) (s2 : Stage2Data83 T n sd I)
    (s3 : Stage3Data83 T n sd I hI D Piece s1 s2) :
    #I ≤ #{i : sd.R.index // ∀ s, ∃ y, s3.gY (s1.inclu.onVertex PUnit.unit y) =
      sd.G (P.E.map sd.emb (sd.code i)) (s3.gY (s1.d s).2)} := by
  obtain ⟨Ret, hRet, hgood⟩ := s3.ret_X
  refine hRet.trans (Cardinal.mk_le_mk_of_subset (t := {i : sd.R.index | ∀ s, ∃ y,
    s3.gY (s1.inclu.onVertex PUnit.unit y) =
      sd.G (P.E.map sd.emb (sd.code i)) (s3.gY (s1.d s).2)}) fun i hi s => ?_)
  obtain ⟨y, hy⟩ := hgood i hi s
  exact ⟨y, by rw [s3.read s, sd.G_eval, hy]⟩

/-- **Stage 5: the mark reading (proved from stage 3).** `gY (m k) = F (markY M k)`: the mark part of
`d` sits at the positions `m` (stage 1) and `gY` reads `d` as `u_*`, whose mark part is the sample
mark (stage 3). -/
theorem infra_83_stage5_mark_reading (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) (D : ℕ → Set I)
    (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier)
    (s1 : Stage1Data83 P Pr X Y incl mk I hI D Piece n) (s2 : Stage2Data83 T n sd I)
    (s3 : Stage3Data83 T n sd I hI D Piece s1 s2) :
    ∀ k, s3.gY (s1.m k) = sd.F (markY sd.M k) := by
  intro k
  have h1 := s3.read (Sum.inl ⟨k⟩)
  rw [s1.hdm ⟨k⟩, s3.mark_u ⟨k⟩] at h1
  exact h1

/-- **The mark realizes the prescribed type, from one list's piece data (proved).** Paper (proof of
Lemma 8.3): "The mixed stationary prescription first shows that the mark in `Y_H` realizes
`p_{X_H}`": the mark part of the piece data of any one nested list is matched into the marked
sample pair `N`, whose mark realizes `p_{N.X}`, and `Pr.along` carries this to `X_I`
(`infra_83_sgt_of_piece_arrow`, `infra_83_realizes_of_match`). -/
theorem infra_83_realization_of_tail (I : Type u) [LinearOrder I] [Nonempty I]
    (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P) (D : ℕ → Set I)
    (Piece : Finset I → K.τ.Substructure (Y I hI.2.1).model.carrier) (n : ℕ)
    (tail : ListPieceTail83 P Pr X Y incl mk I hI D Piece n) :
    ∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hI.2.1 (X I hI.2.1)).idx,
      SameGaloisType (asTuple (incl I hI.2.1) trivial
        (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down))
        (Pr.assign hI.2.1 (X I hI.2.1)) realEq (Equiv.refl _) := by
  obtain ⟨N, hlC, hlT, hνl, J, Jp, J0, i1, i2, i3, i4, i5, i6, emb, eX, F, R, code, G, Yu, ψ, e0,
    inclu, j, gY, m, d, hsX, hsF, hF, hev, hψ, hgY, hr, hX, hcnt, hm, hj, hjd, hdm⟩ := tail
  obtain ⟨toA, h, τ, hsq, hτ, -⟩ := infra_83_one_match_of_piece P emb eX F hsX hsF hF
    R code G hev ψ hψ e0 inclu gY hgY hr hX m hm d hcnt
  have hd : #(ULift.{u} (Fin Pr.n)) < #I := by
    exact (Cardinal.lt_aleph0_of_finite _).trans (P.aleph0_lt hI.2.1)
  have hD0 := infra_83_sgt_of_piece_arrow P inclu (incl I hI.2.1) j hj toA N.incl h hsq
    (fun a : ULift.{u} (Fin Pr.n) => d (Sum.inl a)) hd
  have e1 : (fun k : ULift.{u} (Fin Pr.n) => j.mapOcc (d (Sum.inl k))) =
      fun a => mk I hI.2.1 a.down := funext fun k => hjd (Sum.inl k)
  have e2 : (fun k : ULift.{u} (Fin Pr.n) => h.mapOcc (d (Sum.inl k))) =
      fun a => N.b (τ a) := funext fun k => by rw [hdm]; exact hτ k
  rw [e1, e2] at hD0
  have hD : SameGaloisType (asTuple (incl I hI.2.1) trivial
      (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down))
      ((asTuple N.incl trivial N.b).restrict toA trivial) τ (Equiv.refl _) := by
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩ := hD0
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun j' => ?_⟩
    obtain ⟨k, rfl⟩ := τ.surjective j'
    have h2 := hv k
    have hk : τ.symm (τ k) = k := τ.symm_apply_apply k
    refine Eq.trans ?_ h2
    show (⟨(mk I hI.2.1 (τ.symm (τ k)).down).1, f1.onVertex _ (mk I hI.2.1 (τ.symm (τ k)).down).2⟩ :
      Occurrence K oneVertexShape (P.scheme.asSystem hρ top)) =
        ⟨(mk I hI.2.1 k.down).1, f1.onVertex _ (mk I hI.2.1 k.down).2⟩
    rw [hk]
  exact infra_83_realizes_of_match P Pr (incl I hI.2.1) N.incl toA
    (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down) N.b τ hD N.realEq N.realizes

/-- **The tail of `ListPieceData83` from the stages (proved).** Stage 0 gives the sample for arity
`arity83 n` and `lam = succ #I`; stage 1 the piece; stage 2 the hull match; stage 3 the matched
piece; stages 4 and 5 the retraction count and the mark reading. -/
theorem infra_83_list_piece_tail_of_stages (I : Type u) [LinearOrder I] [WellFoundedLT I]
    [Nonempty I] (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P) (D : ℕ → Set I)
    (Piece : Finset I → K.τ.Substructure (Y I hI.2.1).model.carrier)
    (hDm : Monotone D) (hDc : ∀ z, ∃ n, z ∈ D n) (hDk : ∀ n, #(D n) < #I)
    (hPm : Monotone Piece) (hPk : ∀ J, #(Piece J) ≤ ls K)
    (hPS : ∀ J, K.Strong (M := subM83 (Piece J)) (N := (Y I hI.2.1).model) (Piece J).subtype)
    (hPc : ∀ y, ∃ J, y ∈ Piece J) (hPsup : PieceSupport83 T I hI.2.1 Piece) (n : ℕ) :
    ListPieceTail83 P Pr X Y incl mk I hI D Piece n := by
  obtain ⟨sd⟩ := infra_83_stage0_sample P Pr T.hc3.2 (arity83 n) (Order.succ #I)
  obtain ⟨s1⟩ := infra_83_stage1_piece (P := P) (Pr := Pr) (X := X) (Y := Y) (incl := incl)
    (mk := mk) I hI.2.1 D Piece hDm hDc hDk hPk n
  obtain ⟨s2⟩ := infra_83_stage2_hull_match T n sd I (Order.le_succ _)
  obtain ⟨s3⟩ := infra_83_stage3_matched_piece T n sd I hI.2.1 D Piece hDm hDc hDk hPm hPk hPS
    hPc hPsup s1 s2
  exact ⟨sd.M, sd.mu_closed.2, sd.mu_closed.1, (Order.le_succ _).trans sd.lam_le_mu, sd.J, sd.Jp,
    s3.J0, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    sd.emb, sd.eX, sd.F, sd.R, sd.code, sd.G, s1.Yu, s3.ψ, s3.e0, s1.inclu, s1.j, s3.gY, s1.m, s1.d,
    sd.eX_strong, sd.F_strong, sd.F_incl, sd.G_eval, s3.ψ_strong, s3.gY_strong, s3.gY_range,
    s3.X_square, infra_83_stage4_hcnt T n sd I hI.2.1 D Piece s1 s2 s3,
    infra_83_stage5_mark_reading T n sd I hI.2.1 D Piece s1 s2 s3, s1.hj, s1.hjd, s1.hdm⟩

/-- **Lemma 8.3, bounded lists, assembled from the stages.** For the template bundle `T`, the nested
lists of arity-bounded pieces of `Y_I` over `X_I` carry template-side piece data matched into a
marked sample pair (`ListPieceData83`): the realization of the mark (from one list,
`infra_83_realization_of_tail`) and, for every list, the stages (0)-(5)
(`infra_83_list_piece_tail_of_stages`). The only open stage is (3), `infra_83_stage3_matched_piece`. -/
theorem infra_83_bounded_list_match (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
    (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
        (P.scheme.asSystem hI (Y I hI)))
    (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI)))
    (T : Template83Data P Pr X Y incl mk) : ListPieceData83 P Pr X Y incl mk T := by
  intro I _ _ _ hI
  refine ⟨?_, fun D Piece hDm hDc hDk hPm hPk hPS hPc hPsup n =>
    infra_83_list_piece_tail_of_stages T I hI D Piece hDm hDc hDk hPm hPk hPS hPc hPsup n⟩
  obtain ⟨D, Piece, -, hDm, hDc, hDk, hPm, hPk, hPS, hPc, hPsup⟩ :=
    infra_83_eligible_list_data P (yPieces83 P Pr T.hc T.hcoh T.hY) I hI.2.1
      (T.eY I hI.2.1 PUnit.unit) T.hsm
  exact infra_83_realization_of_tail I hI D Piece 0
    (infra_83_list_piece_tail_of_stages T I hI D Piece hDm hDc hDk hPm hPk hPS hPc hPsup 0)

/-- **Lemma 8.3 for the Prop 5.6 scheme, faithful form.** The restated `Lemma83Conclusion`
(matching the English: the template values are the marked pairs, edge and marks included; order
embeddings give the marked arrows `F^b(f)`; every marked pair is isomorphic as a marked pair to the
value of its size) for `W := P.scheme`. English (Lemma 8.3): "There is a fixed set-sized finitary
term template F^b such that, on a further class of sufficiently closed eligible levels, its values
on well-orders are objects of C^b. Order embeddings give the componentwise arrows of Definition 8.1,
also between such levels. Every marked pair at a level is isomorphic to a value of this template of
that size." Proved from the template bundle (`infra_83_pair_template_clauses_small`) and the
bounded-list piece data (`infra_83_bounded_list_match`) via
`infra_83_full_single_of_template_list_piece_data`. -/
theorem infra_83_lemma_8_3_full_single (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    Lemma83Conclusion P.scheme Pr := by
  obtain ⟨X, Y, incl, mk, ⟨T⟩⟩ := infra_83_pair_template_clauses_small P Pr
  exact infra_83_full_single_of_template_list_piece_data P Pr X Y incl mk T
    (infra_83_bounded_list_match P Pr X Y incl mk T)

end Stages
end AEC
