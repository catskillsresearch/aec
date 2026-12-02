module

public import AEC.Section8.Lemma83Stages12
public import AEC.Section8.Lemma83Stage3X
public import AEC.Section8.Lemma83Stage3F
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
section Stages

variable {P : SingleModelData K} {Pr : StationaryPrescription K oneVertexShape P.scheme}
  {X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    P.scheme.Object #I hI}
  {incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI)) (P.scheme.asSystem hI (Y I hI))}
  {mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))}

variable (T : Template83Data P Pr X Y incl mk)

/-- **Stage 3: the matched piece.** For the sample `sd`, the piece of stage 1 and the hull match of
stage 2: orders `J₀` with a strong `ψ : X_I → F(J₀)` and `e₀ : J₀ ↪o J`, and a strong
`gY : Y_u → F(Jp)` (no range clause: the paper matches only `u_*` and `X_H`) with `gY ∘ inclu = F(emb) ∘ F(e₀) ∘ ψ` (the square); an actual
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
  X_square : ∀ x, gY (s1.inclu.onVertex PUnit.unit x) =
    P.E.map sd.emb (P.E.map e0 (ψ x))
  read : ∀ s, gY (s1.d s).2 = sd.F (ustar s)
  mark_u : ∀ a : ULift.{u} (Fin Pr.n), ustar (Sum.inl a) = markY sd.M a.down
  ret_X : ∃ Ret : Set sd.R.index, #I ≤ #Ret ∧ ∀ i ∈ Ret, ∀ s, ∃ y,
    sd.F (sd.M.incl.onVertex PUnit.unit ((sd.R.retr i).onVertex PUnit.unit (ustar s))) =
      gY (s1.inclu.onVertex PUnit.unit y)

attribute [instance] Stage3Data83.ordJ0 Stage3Data83.neJ0

/-- **(3f.14) `ψ : X_I → F(J_H)` (proved).** Paper: "`X_H = F(J_H)`". The strong bijective identification
`m_I : F(I) ≅ F(Col^X_I)` of the `X`-colimit data (`ColimitData83`, `hm`) composed with the template's
presentation `eX`: it sends the canonical image of `x` at the support `s` to `F(ι_s)(ε_s x)`
(`hcanon`). -/
theorem infra_83_stage3_psi (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) :
    ∃ ψ : Language.Embedding K.τ ((P.scheme.asSystem hI (X I hI)).obj PUnit.unit).carrier
        (P.E.obj (T.JH I)).carrier,
      K.Strong ψ ∧ ∀ (s : OCol83.Idx I) (x : (T.FX.obj s.1.card.pred).carrier),
        ψ (T.eX I hI PUnit.unit ((T.FX.limit I).canon s x)) =
          P.E.map (T.JHinj I s) ((T.xcol.ch _).ε x) := by
  have hXmem := (P.scheme.asSystem hI (X I hI)).inK PUnit.unit
  have hes : K.Strong (T.eX I hI PUnit.unit).symm.toEmbedding :=
    by
      have := K.transport_strong (Language.Embedding.refl K.τ _) (T.eX I hI PUnit.unit).symm
        (K.strong_refl _ hXmem)
      exact this
  refine ⟨(T.xcol.cd.m I).comp (T.eX I hI PUnit.unit).symm.toEmbedding,
    K.strong_trans _ _ hes (T.xcol.cd.hm I).1, fun s x => ?_⟩
  show T.xcol.cd.m I ((T.eX I hI PUnit.unit).symm (T.eX I hI PUnit.unit _)) = _
  have h := (T.eX I hI PUnit.unit).symm_apply_apply ((T.FX.limit I).canon s x)
  rw [h]
  exact T.xcol.cd.hcanon I s x

/-- **The first half of the matched piece (the `gY` data).** The strong `ψ : X_I → F(J_H)`, the strong
`gY : Y_u → F(J⁺)` (no range clause), and the square `gY ∘ inclu = F(emb) ∘ F(e₀) ∘ ψ`, for the joint
extension `sj` (so `J₀ = J_H`, `e₀ = sj.e0`). -/
structure Stage3GData83 (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) (D : ℕ → Set I)
    (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier)
    (s1 : Stage1Data83 P Pr X Y incl mk I hI D Piece n) (s2 : Stage2Data83 T n sd I)
    (sj : Stage3jData83 T n sd I s2) : Type (u + 1) where
  ψ : Language.Embedding K.τ ((P.scheme.asSystem hI (X I hI)).obj PUnit.unit).carrier
    (P.E.obj (T.JH I)).carrier
  gY : Language.Embedding K.τ ((P.scheme.asSystem hI s1.Yu).obj PUnit.unit).carrier
    (P.E.obj sd.Jp).carrier
  ψ_strong : K.Strong ψ
  gY_strong : K.Strong gY
  X_square : ∀ x, gY (s1.inclu.onVertex PUnit.unit x) =
    P.E.map sd.emb (P.E.map sj.e0 (ψ x))
  /-- `Y_u ↪ F(J^L_I)`, with `gY = F(e_L) ∘ ψY`. -/
  ψY : Language.Embedding K.τ ((P.scheme.asSystem hI s1.Yu).obj PUnit.unit).carrier
    (P.E.obj (T.JL I)).carrier
  gY_eq : ∀ y, gY y = P.E.map sj.eL (ψY y)
  /-- The canonical reading of `ψY` on an element of `Y_u` whose image in `Y_I` has finite support
  `s`: `ψY y = F(JLinj_s)(ε_s (yHull x'))`. -/
  ψY_canon : ∀ (s : OCol83.Idx I)
    (x' : ((yPieces83 P Pr T.hc T.hcoh T.hY).obj s.1.card.pred).carrier)
    (y : ((P.scheme.asSystem hI s1.Yu).obj PUnit.unit).carrier),
    s1.j.onVertex PUnit.unit y = T.eY I hI PUnit.unit
      (((yPieces83 P Pr T.hc T.hcoh T.hY).limit I).canon s x') →
    ψY y = P.E.map (T.JLinj I s) ((T.lcol.ch s.1.card.pred).ε
      (yHull83 P Pr T.hc T.hcoh T.hY _ x'))

/-- **(3f.15) `ψY : Y_u → F(J^L_I)` (proved).** Paper: "`Y_H ≃ F(Z_H)`, `L_H = F(J_H + W_H)`", `Y` over `X`
in `L`. The piece `Y_u ≤ Y_I`, `Y_I ≅ F(Col^Y_I)` (`ColimitData83`, `hYb`, `heY`), sits in
`L_H = F(J^L_I)` by the `Y ⊆ L` chart embedding (`YLLink`, as `infra_83_X_to_L_chart` for `X`); on the
`X`-part it is `F(ι) ∘ ψ` (the `X ⊆ Y ⊆ L` naturality, `XLLink0`). Strong as `Y_I → L_H` is.
From `infra_83_YL_hom` (3f.15a, `Y_H ⊆ L_H`) and `infra_83_X_to_L_eps` (3f.15b, the `X`-part): `ψY = m^L_I ∘ lim(ηYL) ∘ eY⁻¹ ∘ j`, and on `X_I` the canonical images are matched by `hcanon`. -/
theorem infra_83_stage3_psiY (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) (D : ℕ → Set I)
    (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier)
    (s1 : Stage1Data83 P Pr X Y incl mk I hI D Piece n) (s2 : Stage2Data83 T n sd I)
    (sj : Stage3jData83 T n sd I s2)
    (ψ : Language.Embedding K.τ ((P.scheme.asSystem hI (X I hI)).obj PUnit.unit).carrier
      (P.E.obj (T.JH I)).carrier)
    (hψ : ∀ (s : OCol83.Idx I) (x : (T.FX.obj s.1.card.pred).carrier),
        ψ (T.eX I hI PUnit.unit ((T.FX.limit I).canon s x)) =
          P.E.map (T.JHinj I s) ((T.xcol.ch _).ε x)) :
    ∃ ψY : Language.Embedding K.τ ((P.scheme.asSystem hI s1.Yu).obj PUnit.unit).carrier
        (P.E.obj (T.JL I)).carrier,
      K.Strong ψY ∧ (∀ x, ψY (s1.inclu.onVertex PUnit.unit x) = P.E.map sj.ιI (ψ x)) ∧
      ∀ (s : OCol83.Idx I)
        (x' : ((yPieces83 P Pr T.hc T.hcoh T.hY).obj s.1.card.pred).carrier)
        (y : ((P.scheme.asSystem hI s1.Yu).obj PUnit.unit).carrier),
        s1.j.onVertex PUnit.unit y = T.eY I hI PUnit.unit
          (((yPieces83 P Pr T.hc T.hcoh T.hY).limit I).canon s x') →
        ψY y = P.E.map (T.JLinj I s) ((T.lcol.ch s.1.card.pred).ε
          (yHull83 P Pr T.hc T.hcoh T.hY _ x')) := by
  obtain ⟨ηYL, hηYL⟩ := infra_83_YL_hom T
  have hYm := (P.scheme.asSystem hI (Y I hI)).inK PUnit.unit
  have hes : K.Strong (T.eY I hI PUnit.unit).symm.toEmbedding :=
    K.transport_strong (Language.Embedding.refl K.τ _) (T.eY I hI PUnit.unit).symm
      (K.strong_refl _ hYm)
  refine ⟨(T.lcol.cd.m I).comp ((ηYL.limMap I).comp
      ((T.eY I hI PUnit.unit).symm.toEmbedding.comp (s1.j.onVertex PUnit.unit))),
    K.strong_trans _ _ (K.strong_trans _ _ (K.strong_trans _ _ (s1.j.onVertex_strong _) hes)
      (ηYL.limMap_strong I)) (T.lcol.cd.hm I).1, fun x => ?_, fun s x' y hy => ?_⟩
  swap
  · show T.lcol.cd.m I (ηYL.limMap I ((T.eY I hI PUnit.unit).symm (s1.j.onVertex PUnit.unit y))) = _
    have h3 : (T.eY I hI PUnit.unit).symm (s1.j.onVertex PUnit.unit y) =
        ((yPieces83 P Pr T.hc T.hcoh T.hY).limit I).canon s x' := by
      rw [hy]
      exact (T.eY I hI PUnit.unit).symm_apply_apply _
    have h5 : ηYL.limMap I (((yPieces83 P Pr T.hc T.hcoh T.hY).limit I).canon s x') =
        ((LPieces83 P Pr T.hc T.hcoh T.hL).limit I).canon s (ηYL.app _ x') :=
      congrFun (congrArg (⇑) (ηYL.limMap_canon I s)) x'
    rw [h3, h5, T.lcol.cd.hcanon I s, hηYL]
  obtain ⟨s, x0, hx0⟩ := (T.FX.limit I).joint ((T.eX I hI PUnit.unit).symm x)
  have hx : x = T.eX I hI PUnit.unit ((T.FX.limit I).canon s x0) := by
    rw [hx0]; exact ((T.eX I hI PUnit.unit).apply_symm_apply x).symm
  rw [hx, hψ s x0]
  have h1 : s1.j.onVertex PUnit.unit (s1.inclu.onVertex PUnit.unit
      (T.eX I hI PUnit.unit ((T.FX.limit I).canon s x0))) =
      (incl I hI).onVertex PUnit.unit (T.eX I hI PUnit.unit ((T.FX.limit I).canon s x0)) :=
    congrArg (fun a => a.onVertex PUnit.unit (T.eX I hI PUnit.unit ((T.FX.limit I).canon s x0)))
      s1.hj
  have h2 := T.hincl I hI PUnit.unit ((T.FX.limit I).canon s x0)
  have h3 : (T.eY I hI PUnit.unit).symm (s1.j.onVertex PUnit.unit (s1.inclu.onVertex PUnit.unit
      (T.eX I hI PUnit.unit ((T.FX.limit I).canon s x0)))) =
      T.η.limMap I ((T.FX.limit I).canon s x0) := by
    rw [h1, h2]
    exact (T.eY I hI PUnit.unit).symm_apply_apply _
  have h4 : T.η.limMap I ((T.FX.limit I).canon s x0) =
      ((yPieces83 P Pr T.hc T.hcoh T.hY).limit I).canon s (T.η.app _ x0) :=
    congrFun (congrArg (⇑) (T.η.limMap_canon I s)) x0
  have h5 : ηYL.limMap I (((yPieces83 P Pr T.hc T.hcoh T.hY).limit I).canon s (T.η.app _ x0)) =
      ((LPieces83 P Pr T.hc T.hcoh T.hL).limit I).canon s (ηYL.app _ (T.η.app _ x0)) :=
    congrFun (congrArg (⇑) (ηYL.limMap_canon I s)) (T.η.app _ x0)
  show T.lcol.cd.m I (ηYL.limMap I ((T.eY I hI PUnit.unit).symm (s1.j.onVertex PUnit.unit
    (s1.inclu.onVertex PUnit.unit (T.eX I hI PUnit.unit ((T.FX.limit I).canon s x0)))))) = _
  rw [h3, h4, h5, T.lcol.cd.hcanon I s, hηYL]
  exact sj.hιε s x0

/-- **(3f) The `gY` data (proved from 3f.13-3f.16).** `gY = F(e_L) ∘ ψY`: strong by
`infra_83_gY_strong_of_FZ`; the square `gY ∘ inclu = F(emb) ∘ F(e₀) ∘ ψ` by functoriality of `F` and
`emb ∘ e₀ = e_L ∘ ι` (`Stage3jData83.hsq`). -/
theorem infra_83_stage3_G (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ P.eligible)
    (D : ℕ → Set I) (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier)
    (hDm : Monotone D) (hDc : ∀ z, ∃ n, z ∈ D n) (hDk : ∀ n, #(D n) < #I)
    (hPm : Monotone Piece) (hPk : ∀ J, #(Piece J) ≤ ls K)
    (hPS : ∀ J, K.Strong (M := subM83 (Piece J)) (N := (Y I hI).model) (Piece J).subtype)
    (hPc : ∀ y, ∃ J, y ∈ Piece J) (hPsup : PieceSupport83 T I hI Piece)
    (s1 : Stage1Data83 P Pr X Y incl mk I hI D Piece n) (s2 : Stage2Data83 T n sd I)
    (sj : Stage3jData83 T n sd I s2) :
    Nonempty (Stage3GData83 T n sd I hI D Piece s1 s2 sj) := by
  obtain ⟨ψ, hψs, hψ⟩ := infra_83_stage3_psi T I hI
  obtain ⟨ψY, hψYs, hψY, hcan⟩ := infra_83_stage3_psiY T n sd I hI D Piece s1 s2 sj ψ hψ
  refine ⟨⟨ψ, (P.E.map sj.eL).comp ψY, hψs, ?_, fun x => ?_, ψY, fun y => rfl, hcan⟩⟩
  · exact infra_83_gY_strong_of_FZ P.E (A := (P.scheme.asSystem hI s1.Yu).obj PUnit.unit) ψY
      hψYs sj.eL _ (fun y => rfl)
  · show P.E.map sj.eL (ψY (s1.inclu.onVertex PUnit.unit x)) = _
    rw [hψY]
    have h1 := congrArg (fun φ => φ (ψ x)) (P.E.map_comp sj.ιI sj.eL)
    have h2 := congrArg (fun φ => φ (ψ x)) (P.E.map_comp sj.e0 sd.emb)
    simp only [Language.Embedding.comp_apply] at h1 h2
    have hs : sj.ιI.trans sj.eL = sj.e0.trans sd.emb := by
      ext y; exact sj.hsq y
    rw [← h1, ← h2, hs]

/-- **(3g) The actual tuple and the retained retractions (open).** Paper: "The specified positions
match those representing an actual tuple `u_* ∈ Y` and its images under the corresponding actual
retractions. ... The host-order embedding identifies `u` with `u_*` and embeds `X_H` into `X`. ... The
images of `u_*` under the `λ` selected actual retractions belong to the embedded `X_H`, because their
representing positions were included in the partial matching." The tuple `u_*` is read off the matched
positions (`mark_u`: its first part is the sample mark; `read`: `gY (d s) = F(u_* s)`, the entries of
the piece's tested list sit at supports of at most `n + 2` indices, whose matches are the `g`-values of
the hull match), and for the `#I` retained retractions the images of `u_*` lie at matched `X`-chart
positions, hence in `gY[X_I]` by the square. -/
theorem infra_83_stage3_U (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ P.eligible)
    (D : ℕ → Set I) (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier)
    (hDm : Monotone D) (hDc : ∀ z, ∃ n, z ∈ D n) (hDk : ∀ n, #(D n) < #I)
    (hPm : Monotone Piece) (hPk : ∀ J, #(Piece J) ≤ ls K)
    (hPS : ∀ J, K.Strong (M := subM83 (Piece J)) (N := (Y I hI).model) (Piece J).subtype)
    (hPc : ∀ y, ∃ J, y ∈ Piece J) (hPsup : PieceSupport83 T I hI Piece)
    (s1 : Stage1Data83 P Pr X Y incl mk I hI D Piece n) (s2 : Stage2Data83 T n sd I)
    (sj : Stage3jData83 T n sd I s2) (G : Stage3GData83 T n sd I hI D Piece s1 s2 sj) :
    ∃ ustar : ULift.{u} (Fin Pr.n) ⊕
        nestedList83 D (fun J => (Piece J : Set (Y I hI).model.carrier)) n →
      ((P.scheme.asSystem sd.M.hμ sd.M.Y).obj PUnit.unit).carrier,
      (∀ s, G.gY (s1.d s).2 = sd.F (ustar s)) ∧
      (∀ a : ULift.{u} (Fin Pr.n), ustar (Sum.inl a) = markY sd.M a.down) ∧
      ∃ Ret : Set sd.R.index, #I ≤ #Ret ∧ ∀ i ∈ Ret, ∀ s, ∃ y,
        sd.F (sd.M.incl.onVertex PUnit.unit ((sd.R.retr i).onVertex PUnit.unit (ustar s))) =
          G.gY (s1.inclu.onVertex PUnit.unit y) := by
  sorry

/-- **Stage 3 (proved from the stubs).** Paper (proof of Lemma 8.3, "Bounded horizontal arity"): "The specified
positions match those representing an actual tuple `u_* ∈ Y` and its images under the corresponding
actual retractions. ... Extend the partial matches to embeddings of the entire orders `J_H, W_H`
into the respective sample orders. In a recursion of at most `λ` steps, each next position
specifies an order pattern over at most `λ` earlier positions, and sample order saturation realizes
it. The initial partial maps are order embeddings by the recorded comparisons. ... The host-order
embedding identifies `u` with `u_*` and embeds `X_H` into `X`. ... The images of `u_*` under the
`λ` selected actual retractions belong to the embedded `X_H`, because their representing positions
were included in the partial matching." Assembled from `infra_83_stage3j_joint` (the joint extension of
`J_H` and `W_H`), `infra_83_stage3_G` (`gY`, the square, the range) and `infra_83_stage3_U` (`u_*`). -/
theorem infra_83_stage3_matched_piece (n : ℕ)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I)) (hI : #I ∈ P.eligible)
    (D : ℕ → Set I) (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier)
    (hDm : Monotone D) (hDc : ∀ z, ∃ n, z ∈ D n) (hDk : ∀ n, #(D n) < #I)
    (hPm : Monotone Piece) (hPk : ∀ J, #(Piece J) ≤ ls K)
    (hPS : ∀ J, K.Strong (M := subM83 (Piece J)) (N := (Y I hI).model) (Piece J).subtype)
    (hPc : ∀ y, ∃ J, y ∈ Piece J) (hPsup : PieceSupport83 T I hI Piece)
    (s1 : Stage1Data83 P Pr X Y incl mk I hI D Piece n) (s2 : Stage2Data83 T n sd I) :
    Nonempty (Stage3Data83 T n sd I hI D Piece s1 s2) := by
  obtain ⟨sj⟩ := infra_83_stage3j_joint T sd s2 hI (Order.lt_succ (#I))
  obtain ⟨G⟩ := infra_83_stage3_G T n sd I hI D Piece hDm hDc hDk hPm hPk hPS hPc hPsup s1 s2 sj
  obtain ⟨ustar, hread, hmark, Ret, hRet, hgood⟩ :=
    infra_83_stage3_U T n sd I hI D Piece hDm hDc hDk hPm hPk hPS hPc hPsup s1 s2 sj G
  exact ⟨⟨T.JH I, G.ψ, sj.e0, G.gY, ustar, G.ψ_strong, G.gY_strong, G.X_square,
    hread, hmark, Ret, hRet, hgood⟩⟩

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
(`infra_83_sgt_of_piece_cospan`, `infra_83_realizes_of_match`). -/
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
  obtain ⟨toA, τ, ρ0, hρ0, top0, f1', f2', u, hsq, hdu, hτ, -⟩ := infra_83_one_match_of_piece P
    emb eX F hsX hsF hF R code G hev ψ hψ e0 inclu gY hgY hX m hm d hdm hr hcnt
  have hd : #(ULift.{u} (Fin Pr.n)) < #I := by
    exact (Cardinal.lt_aleph0_of_finite _).trans (P.aleph0_lt hI.2.1)
  have hD0 := infra_83_sgt_of_piece_cospan P inclu (incl I hI.2.1) j hj toA N.incl f1' f2' hsq
    (fun a : ULift.{u} (Fin Pr.n) => d (Sum.inl a)) (fun a => u (Sum.inl a))
    (fun a => hdu (Sum.inl a)) hd
  have e1 : (fun k : ULift.{u} (Fin Pr.n) => j.mapOcc (d (Sum.inl k))) =
      fun a => mk I hI.2.1 a.down := funext fun k => hjd (Sum.inl k)
  have e2 : (fun k : ULift.{u} (Fin Pr.n) => u (Sum.inl k)) =
      fun a => N.b (τ a) := funext hτ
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
  obtain ⟨s3⟩ := infra_83_stage3_matched_piece T n I sd hI.2.1 D Piece hDm hDc hDk hPm hPk hPS
    hPc hPsup s1 s2
  exact ⟨sd.M, sd.mu_closed.2, sd.mu_closed.1, (Order.le_succ _).trans sd.lam_le_mu, sd.J, sd.Jp,
    s3.J0, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    sd.emb, sd.eX, sd.F, sd.R, sd.code, sd.G, s1.Yu, s3.ψ, s3.e0, s1.inclu, s1.j, s3.gY, s1.m, s1.d,
    sd.eX_strong, sd.F_strong, sd.F_incl, sd.G_eval, s3.ψ_strong, s3.gY_strong, fun s => ⟨s3.ustar s, (s3.read s).symm⟩,
    s3.X_square, infra_83_stage4_hcnt T n sd I hI.2.1 D Piece s1 s2 s3,
    infra_83_stage5_mark_reading T n sd I hI.2.1 D Piece s1 s2 s3, s1.hj, s1.hjd, s1.hdm⟩

/-- **Lemma 8.3, bounded lists, assembled from the stages.** For the template bundle `T`, the nested
lists of arity-bounded pieces of `Y_I` over `X_I` carry template-side piece data matched into a
marked sample pair (`ListPieceData83`): the realization of the mark (from one list,
`infra_83_realization_of_tail`) and, for every list, the stages (0)-(5)
(`infra_83_list_piece_tail_of_stages`). Stage (3) `infra_83_stage3_matched_piece` is assembled from the stubs `infra_83_stage3j_joint`, `infra_83_stage3_G`, `infra_83_stage3_U`. -/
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
