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
  /-- The canonical reading of `ψ` on `X_I`: `ψ (eX (canon_s x)) = F(JHinj_s)(ε_s x)`. -/
  ψ_canon : ∀ (s : OCol83.Idx I) (x : (T.FX.obj s.1.card.pred).carrier),
    ψ (T.eX I hI PUnit.unit ((T.FX.limit I).canon s x)) =
      P.E.map (T.JHinj I s) ((T.xcol.ch _).ε x)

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
  refine ⟨⟨ψ, (P.E.map sj.eL).comp ψY, hψs, ?_, fun x => ?_, ψY, fun y => rfl, hcan, hψ⟩⟩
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

/-- **(3g.6) `gY` on an element of bounded support is the hull match (proved).** Paper: "The
specified positions match those representing an actual tuple `u_*`". If the image `j y` of `y ∈ Y_u`
in `Y_I` is `eY(canon_s x')` for a support `s` of at most `n + 2` indices, then `gY y = F(e_L)(ψY y)`
`= F(e_L ∘ JLinj_s)(ε_s (yHull x')) = F(κ^L_s)(ε_s (yHull x')) = g (m_s (yHull x'))`
(`Stage3GData83.gY_eq`, `ψY_canon`, `Stage3jData83.hposL`, `infra_83_kapL_val`). -/
theorem infra_83_stage3_gY_hull (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) (D : ℕ → Set I)
    (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier)
    (s1 : Stage1Data83 P Pr X Y incl mk I hI D Piece n) (s2 : Stage2Data83 T n sd I)
    (sj : Stage3jData83 T n sd I s2) (G : Stage3GData83 T n sd I hI D Piece s1 s2 sj)
    (σ : OCol83.Idx I) (hσ : σ.1.card ≤ n + 2)
    (x' : ((yPieces83 P Pr T.hc T.hcoh T.hY).obj σ.1.card.pred).carrier)
    (y : ((P.scheme.asSystem hI s1.Yu).obj PUnit.unit).carrier)
    (hy : s1.j.onVertex PUnit.unit y = T.eY I hI PUnit.unit
      (((yPieces83 P Pr T.hc T.hcoh T.hY).limit I).canon σ x')) :
    G.gY y = sd.g (s2.m (smallSup83 n σ hσ) (yHull83 P Pr T.hc T.hcoh T.hY _ x')) := by
  rw [G.gY_eq, G.ψY_canon σ x' y hy]
  have h1 := congrArg (fun φ => φ ((T.lcol.ch σ.1.card.pred).ε
    (yHull83 P Pr T.hc T.hcoh T.hY _ x'))) (P.E.map_comp (T.JLinj I σ) sj.eL)
  simp only [Language.Embedding.comp_apply] at h1
  rw [← h1]
  have hs : (T.JLinj I σ).trans sj.eL = OrderEmbedding.ofStrictMono
      (Stage2Data83.kapL T sd s2 (smallSup83 n σ hσ))
      (infra_83_kapL_strictMono T sd s2 (smallSup83 n σ hσ)) := by
    ext p
    exact sj.hposL ⟨⟨σ, hσ⟩, p⟩
  rw [hs]
  exact infra_83_kapL_val T sd s2 (smallSup83 n σ hσ) _

/-- **(3g.7) The tested entries have supports of at most `n + 1` indices (proved).** Paper ("Bounded
horizontal arity": "at each step every entry uses at most a fixed finite number of horizontal
indices"): an entry `k` of the `n`-th nested list lies in `Piece J` with `|J| ≤ n`, so by
`PieceSupport83` it is `eY(canon_s x')` with `|s| ≤ |J| + 1 ≤ n + 1`. -/
theorem infra_83_stage3_entry_support (n : ℕ)
    (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) (D : ℕ → Set I)
    (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier)
    (hPsup : PieceSupport83 T I hI Piece)
    (s1 : Stage1Data83 P Pr X Y incl mk I hI D Piece n)
    (k : nestedList83 D (fun J => (Piece J : Set (Y I hI).model.carrier)) n) :
    ∃ (σ : OCol83.Idx I) (_ : σ.1.card ≤ n + 1)
      (x' : ((yPieces83 P Pr T.hc T.hcoh T.hY).obj σ.1.card.pred).carrier),
      s1.j.onVertex PUnit.unit (s1.d (Sum.inr k)).2 = T.eY I hI PUnit.unit
        (((yPieces83 P Pr T.hc T.hcoh T.hY).limit I).canon σ x') := by
  obtain ⟨J, hk⟩ := Set.mem_iUnion.1 k.2
  obtain ⟨σ, hσ, x', hx'⟩ := hPsup J.1 k.1 hk
  refine ⟨σ, hσ.trans (by have := J.2.2; omega), x', ?_⟩
  have h := s1.hjd (Sum.inr k)
  have h2 : s1.j.onVertex PUnit.unit (s1.d (Sum.inr k)).2 = k.1 :=
    congrArg Sigma.snd h
  rw [h2]
  exact hx'.symm

/-- **(3g.8) The mark part of `d` is the mark-constant class (proved).** The template mark is
`eY(canon_s (markY piece i))` at every support (`Template83Data.hmk`), and `j` carries the mark part
`m` of `d` to the template mark (`hjd`, `hdm`). -/
theorem infra_83_stage3_mark_support (n : ℕ)
    (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) (D : ℕ → Set I)
    (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier)
    (s1 : Stage1Data83 P Pr X Y incl mk I hI D Piece n) (a : ULift.{u} (Fin Pr.n))
    (σ : OCol83.Idx I) :
    s1.j.onVertex PUnit.unit (s1.d (Sum.inl a)).2 = T.eY I hI PUnit.unit
      (((yPieces83 P Pr T.hc T.hcoh T.hY).limit I).canon σ
        (pairMS2_markY P Pr T.c T.hc T.hcoh T.hY _ a.down)) := by
  have h := s1.hjd (Sum.inl a)
  have h2 : s1.j.onVertex PUnit.unit (s1.d (Sum.inl a)).2 = (mk I hI a.down).2 :=
    congrArg Sigma.snd h
  rw [h2, T.hmk I hI a.down σ]

/-- **The `Y`-hull class of a mark constant is the mark constant of the `L`-hull (proved).** -/
theorem infra_83_yHull_mark (k : ℕ) (i : Fin Pr.n) :
    yHull83 P Pr T.hc T.hcoh T.hY k (pairMS2_markY P Pr T.c T.hc T.hcoh T.hY k i) =
      Structure.funMap (L := LS83.pairLangM3 P.E Pr.n)
        ((psiM P.E Pr.n).onFunction (Sum.inr (Sum.inr ⟨⟨i⟩, rfl⟩) :
          (LS83.pairLangM2 P.E Pr.n).Functions 0)) (Fin.elim0 :
            Fin 0 → Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc k).v) := by
  apply Hull83.hullVal_injective
  rw [hullVal_yHull83]
  show _ = Term.realize _ (Term.func _ _)
  simp only [Term.realize]
  have h0 : ∀ (f : Fin 0 → (LS83.pairLangM3 P.E Pr.n).Term (Fin (k + 1) × Fin 3)),
      (fun i : Fin 0 => Term.realize (Hull83.witB T.hc k).v (f i)) = Fin.elim0 :=
    fun f => funext fun i => i.elim0
  rw [h0]
  unfold yPieceVal83 pairMS2_markY
  unfold Hull83.subHullEmb
  show @Term.realize _ _ ((psiM P.E Pr.n).reduct _) _ _ (Term.func _ Fin.elim0) = _
  show @Structure.funMap (LS83.pairLangM2 P.E Pr.n) _ ((psiM P.E Pr.n).reduct _) _ _ _ = _
  show @Structure.funMap (LS83.pairLangM3 P.E Pr.n) _ _ _ _ (fun i => _) = _
  congr 1
  funext i
  exact i.elim0

/-- **(3g.9) The hull match reads the template mark as the sample mark (proved).** Paper ("The mixed
stationary prescription first shows that the mark in `Y_H` realizes `p_{X_H}`"): the mark constant of
the `Y`-piece goes under the full-language hull match `m_s` to the mark constant of the sample, which
is `F ∘ markY` (`SampleData83.mark_val`, "Expand a sample by ... the mark"). -/
theorem infra_83_mark_hull_val (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [Nonempty I] (s2 : Stage2Data83 T n sd I)
    (σ : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n}) (i : Fin Pr.n) :
    sd.g (s2.m σ (yHull83 P Pr T.hc T.hcoh T.hY _
      (pairMS2_markY P Pr T.c T.hc T.hcoh T.hY σ.1.card.pred i))) = sd.F (markY sd.M i) := by
  rw [infra_83_yHull_mark, (s2.m σ).map_fun]
  refine Eq.trans (congrArg sd.g ?_) (sd.mark_val i)
  show @Structure.funMap (LS83.pairLangM3 P.E Pr.n) _ _ _ _ _ = @Structure.funMap (LS83.pairLangM3 P.E Pr.n) _ _ _ _ _
  congr 1
  funext j
  exact j.elim0

/-- **(3g.10) The mark part of `d` is read by `gY` as the sample mark (proved).** Paper ("The mixed
stationary prescription first shows that the mark in `Y_H` realizes `p_{X_H}`"): `j (m a)` is the
template mark, i.e. the class of the mark constant at the support `{i₀}` (`infra_83_stage3_mark_support`),
which `gY` reads as `g (m_{i₀} (yHull ·))` (`infra_83_stage3_gY_hull`) `= F (markY M a)`
(`infra_83_mark_hull_val`). -/
theorem infra_83_stage3_mark_read (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ P.eligible)
    (D : ℕ → Set I) (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier)
    (hDm : Monotone D) (hDc : ∀ z, ∃ n, z ∈ D n) (hDk : ∀ n, #(D n) < #I)
    (hPm : Monotone Piece) (hPk : ∀ J, #(Piece J) ≤ ls K)
    (hPS : ∀ J, K.Strong (M := subM83 (Piece J)) (N := (Y I hI).model) (Piece J).subtype)
    (hPc : ∀ y, ∃ J, y ∈ Piece J) (hPsup : PieceSupport83 T I hI Piece)
    (s1 : Stage1Data83 P Pr X Y incl mk I hI D Piece n) (s2 : Stage2Data83 T n sd I)
    (sj : Stage3jData83 T n sd I s2) (G : Stage3GData83 T n sd I hI D Piece s1 s2 sj) (a : ULift.{u} (Fin Pr.n)) :
    G.gY (s1.d (Sum.inl a)).2 = sd.F (markY sd.M a.down) := by
  let i0 : I := Classical.arbitrary I
  let σ : OCol83.Idx I := ⟨{i0}, Finset.singleton_nonempty i0⟩
  have hσ : σ.1.card ≤ n + 2 := by simp [σ]
  rw [infra_83_stage3_gY_hull T n sd I hI D Piece s1 s2 sj G σ hσ _ _
    (infra_83_stage3_mark_support T n I hI D Piece s1 a σ)]
  exact infra_83_mark_hull_val T n sd I s2 (smallSup83 n σ hσ) a.down

/-- **(3g.11) Every tested entry has a bounded support (proved).** The mark part (`hmk`) and the
nested-list entries (`PieceSupport83`): `j (d s)` is `eY(canon_σ x')` for a support `σ` of at most
`n + 1` indices. -/
theorem infra_83_stage3_d_support (n : ℕ) (I : Type u) [LinearOrder I] [Nonempty I]
    (hI : #I ∈ P.eligible) (D : ℕ → Set I)
    (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier)
    (hPsup : PieceSupport83 T I hI Piece)
    (s1 : Stage1Data83 P Pr X Y incl mk I hI D Piece n)
    (s : ULift.{u} (Fin Pr.n) ⊕ nestedList83 D (fun J => (Piece J : Set (Y I hI).model.carrier)) n) :
    ∃ (σ : OCol83.Idx I) (_ : σ.1.card ≤ n + 1)
      (x' : ((yPieces83 P Pr T.hc T.hcoh T.hY).obj σ.1.card.pred).carrier),
      s1.j.onVertex PUnit.unit (s1.d s).2 = T.eY I hI PUnit.unit
        (((yPieces83 P Pr T.hc T.hcoh T.hY).limit I).canon σ x') := by
  rcases s with a | k
  · let i0 : I := Classical.arbitrary I
    let σ : OCol83.Idx I := ⟨{i0}, Finset.singleton_nonempty i0⟩
    exact ⟨σ, by simp [σ], _, infra_83_stage3_mark_support T n I hI D Piece s1 a σ⟩
  · exact infra_83_stage3_entry_support T n I hI D Piece hPsup s1 k

theorem infra_83_chartYM_emb (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
    {A B : Type u} [(LS83.pairLangM3 P.E Pr.n).Structure A]
    [(LS83.pairLangM3 P.E Pr.n).Structure B] (f : A ↪[LS83.pairLangM3 P.E Pr.n] B) (a : A) :
    chartYM P.E Pr.n (f a) ↔ chartYM P.E Pr.n a := by
  have h := f.map_rel (Sum.inr (Sum.inl ⟨⟨1⟩, rfl⟩) : (LS83.pairLangM3 P.E Pr.n).Relations 1) ![a]
  have h2 : (⇑f ∘ ![a]) = ![f a] := by funext i; fin_cases i; rfl
  rw [h2] at h
  exact h

/-- **(3g.12) The `Y`-hull image lies in `F[M.Y]` (proved).** Paper ("Y_H ≃ F(Z_H)", "`Y` inside `L`"):
the hull match sends every element of the `Y`-piece `Y_σ` (a term of the `Y`-language in the
coordinates `(a, 0)`, `(a, 1)`) to a point of `N` whose `g`-image is in `F[M.Y]`. The coordinate
`(a, 1)` is a `Y`-chart point (`hθ`, `chart_Y`); the coordinate `(a, 0)` is an `X`-chart point
(`hθ`, `chart_X`), and `g` of it is `E(emb)` of a skeleton point, which is `F(incl(eX ·))`
(`F_incl`, `skeleton_natural`); `F[M.Y]` is closed under the `Y`-language
(`SampleData83.Y_closed`). The term induction runs over the hull representative
(`infra_83_hull_mk_realize`, `LHom.realize_onTerm`). -/
theorem infra_83_hull_range (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [Nonempty I] (s2 : Stage2Data83 T n sd I)
    (σ : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n})
    (x' : ((yPieces83 P Pr T.hc T.hcoh T.hY).obj σ.1.card.pred).carrier) :
    sd.g (s2.m σ (yHull83 P Pr T.hc T.hcoh T.hY _ x')) ∈ Set.range sd.F := by
  classical
  let k := σ.1.card.pred
  let gen : Fin (k + 1) × Fin 3 → Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc k).v :=
    fun p => Quotient.mk (Hull83.hullSetoid _) (Term.var p)
  have hgen : ∀ (a : Fin (k + 1)) (i : Fin 3), (i = 0 ∨ i = 1) →
      sd.g (s2.m σ (gen (a, i))) ∈ Set.range sd.F := by
    intro a i hi
    rcases hi with rfl | rfl
    · have hX : chartXM P.E Pr.n (s2.m σ (gen (a, 0))) := by
        refine (chartXM_emb P Pr (s2.m σ) _).2 ?_
        refine (chartXM_emb P Pr (Hull83.hullEmb (L := LS83.pairLangM3 P.E Pr.n) _) _).1 ?_
        show chartXM P.E Pr.n ((Hull83.witB T.hc k).v (a, 0))
        exact (thetaM_zero _ _ _).1 (Hull83.witB_realize T.hc T.hθ k a 0)
      obtain ⟨j, hj⟩ := (sd.chart_X _).1 hX
      exact ⟨_, (sd.F_incl _).trans ((P.E.skeleton_natural sd.emb j).trans hj)⟩
    · have hY : chartYM P.E Pr.n (s2.m σ (gen (a, 1))) := by
        refine (infra_83_chartYM_emb P Pr (s2.m σ) _).2 ?_
        refine (infra_83_chartYM_emb P Pr (Hull83.hullEmb (L := LS83.pairLangM3 P.E Pr.n) _) _).1 ?_
        show chartYM P.E Pr.n ((Hull83.witB T.hc k).v (a, 1))
        exact (thetaM_one' _ _ _).1 (Hull83.witB_realize T.hc T.hθ k a 1)
      obtain ⟨z, hz⟩ := (sd.chart_Y _).1 hY
      exact ⟨_, hz⟩
  -- the match of a term of the `Y`-language in the generators `(a, 0)`, `(a, 1)`
  have hterm : ∀ t : (LS83.pairLangM2 P.E Pr.n).Term (Fin (k + 1) × Fin 2),
      sd.g (@Term.realize _ sd.N ((psiM P.E Pr.n).reduct sd.N) _
        (fun p => s2.m σ (gen (p.1, p.2.castSucc))) t) ∈ Set.range sd.F := by
    intro t
    induction t with
    | var p => exact hgen p.1 p.2.castSucc (by rcases p with ⟨a, i⟩; fin_cases i <;> simp)
    | func f ts ih =>
      exact sd.Y_closed f _ ih
  revert x'
  intro x'
  induction x' using Quotient.inductionOn with
  | _ t =>
    have h1 : yHull83 P Pr T.hc T.hcoh T.hY k (Quotient.mk _ t) =
        Quotient.mk (Hull83.hullSetoid _) (((psiM P.E Pr.n).onTerm t).relabel
          (Prod.map id (fun i : Fin 2 => i.castSucc))) := rfl
    rw [h1, infra_83_hull_mk_realize, ← HomClass.realize_term, Term.realize_relabel]
    letI := (psiM P.E Pr.n).reduct sd.N
    rw [LHom.realize_onTerm]
    exact hterm t

/-- **(3g.13a) The retraction codes of the retained indices (open).** Paper: the `λ` selected actual
retractions. The retraction code `i_a` of `a ∈ I` is the code at the `X`-chart position `base (e a) 0`
(`chart_X`: it is `skeleton (emb j)`; `code_bij` gives the index); `a ↦ i_a` is injective (`base_inj`,
`e` injective, `g` injective, `skeleton` injective), and `E(emb)(code i_a) = g (base (e a) 0)`. -/
theorem infra_83_ret_code (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [Nonempty I] (s2 : Stage2Data83 T n sd I) :
    ∃ iA : I → sd.R.index, Function.Injective iA ∧
      ∀ a, P.E.map sd.emb (sd.code (iA a)) = sd.g (sd.base (s2.e a) 0) := by
  classical
  have hX : ∀ a, ∃ j, P.E.skeleton (sd.emb j) = sd.g (sd.base (s2.e a) 0) := by
    intro a
    let s : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n} :=
      ⟨{a}, Finset.singleton_nonempty a, by simp only [Finset.card_singleton, arity83]; omega⟩
    have h1 := s2.gen s (0, 0)
    have hv : sd.base (s2.e a) 0 = s2.m s (Quotient.mk _ (Term.var (0, 0))) := by
      rw [h1]
      unfold Hull83.bundleOf
      have hm := Finset.orderEmbOfFin_mem s.1 (Nat.succ_pred_eq_of_pos
        (Finset.card_pos.mpr s.2.1)).symm (0 : Fin (s.1.card.pred + 1))
      have : s.1.orderEmbOfFin (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr s.2.1)).symm 0 = a := by
        exact Finset.mem_singleton.1 hm
      simp only [this]
    rw [hv]
    refine (sd.chart_X _).1 ?_
    refine (chartXM_emb P Pr (s2.m s) _).2 ?_
    refine (chartXM_emb P Pr (Hull83.hullEmb (L := LS83.pairLangM3 P.E Pr.n) _) _).1 ?_
    show chartXM P.E Pr.n ((Hull83.witB T.hc s.1.card.pred).v (0, 0))
    exact (thetaM_zero _ _ _).1 (Hull83.witB_realize T.hc T.hθ _ 0 0)
  choose j hj using hX
  refine ⟨fun a => Function.surjInv sd.code_bij.2 (P.E.skeleton (j a)), fun a b hab => ?_, fun a => ?_⟩
  · have h1 : P.E.skeleton (j a) = P.E.skeleton (j b) := by
      have := congrArg sd.code hab
      simpa [Function.surjInv_eq sd.code_bij.2] using this
    have h2 : sd.g (sd.base (s2.e a) 0) = sd.g (sd.base (s2.e b) 0) := by
      rw [← hj a, ← hj b]
      exact congrArg (fun q => P.E.skeleton (sd.emb q)) (by
        have := P.E.skeleton.injective h1
        rw [this])
    have h3 := sd.base_inj 0 (sd.g.injective h2)
    exact (s2.e.injective h3)
  · rw [Function.surjInv_eq sd.code_bij.2, P.E.skeleton_natural, hj]

/-- **The full-language match of a `Y`-piece element is its value in the sample (proved).** The match
`m_σ` of the hull class of the `Y`-term `t` is the value of `t` at the sample bundle (Y-language of
the sample), by `Stage2Data83.gen`. -/
theorem infra_83_m_yHull_mk (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [Nonempty I] (s2 : Stage2Data83 T n sd I)
    (σ : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n})
    (t : (LS83.pairLangM2 P.E Pr.n).Term (Fin (σ.1.card.pred + 1) × Fin 2)) :
    s2.m σ (yHull83 P Pr T.hc T.hcoh T.hY _ (Quotient.mk _ t)) =
      @Term.realize _ sd.N ((psiM P.E Pr.n).reduct sd.N) _
        (fun p => Hull83.bundleOf (fun i => sd.base (s2.e i)) σ.1
          (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr σ.2.1)).symm (p.1, p.2.castSucc)) t := by
  have h1 : yHull83 P Pr T.hc T.hcoh T.hY _ (Quotient.mk _ t) =
      Quotient.mk (Hull83.hullSetoid _) (((psiM P.E Pr.n).onTerm t).relabel
        (Prod.map id (fun i : Fin 2 => i.castSucc))) := rfl
  rw [h1, infra_83_hull_mk_realize, ← HomClass.realize_term, Term.realize_relabel]
  letI := (psiM P.E Pr.n).reduct sd.N
  rw [LHom.realize_onTerm]
  congr 1
  funext p
  exact s2.gen σ (p.1, p.2.castSucc)

/-- **(3g.13b) The retraction image is a hull element of the enlarged support (open).** Paper: "their
representing positions were included in the partial matching". For `a ∉ σ` (`|σ| ≤ n + 1`) the sample
value `ret (base (e a) 0, m_σ (yHull x'))` is the match `m_τ` of a `Y`-piece element `w` of
`τ = σ ∪ {a}` (`|τ| ≤ n + 2`): `ret` is a function of the `Y`-language (`pairLangR ⊆ pairLangM2`),
`w = ret (x_a, x')` with the generator `x_a = (a, 0)` of `τ` and `x'` moved along `σ ⊆ τ`
(`Stage2Data83.gen`, `compat`, `yHull83_map`). -/
theorem infra_83_ret_hull_eq (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [Nonempty I] (s2 : Stage2Data83 T n sd I)
    (σ : OCol83.Idx I) (hσ : σ.1.card ≤ n + 1) (a : I) (ha : a ∉ σ.1)
    (hτ : (insert a σ.1).card ≤ n + 2)
    (x' : ((yPieces83 P Pr T.hc T.hcoh T.hY).obj σ.1.card.pred).carrier) :
    ∃ w : ((yPieces83 P Pr T.hc T.hcoh T.hY).obj (insert a σ.1).card.pred).carrier,
      sd.g (s2.m (smallSup83 n ⟨insert a σ.1, Finset.insert_nonempty a σ.1⟩ hτ)
          (yHull83 P Pr T.hc T.hcoh T.hY _ w)) =
        sd.g (Structure.funMap (retM3 P.E Pr.n)
          ![sd.base (s2.e a) 0, s2.m (smallSup83 n σ (hσ.trans (Nat.le_succ _)))
            (yHull83 P Pr T.hc T.hcoh T.hY _ x')]) := by
  classical
  let τ : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n} :=
    smallSup83 n ⟨insert a σ.1, Finset.insert_nonempty a σ.1⟩ hτ
  let σ' : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n} :=
    smallSup83 n σ (hσ.trans (Nat.le_succ _))
  have hst : σ'.1 ⊆ τ.1 := Finset.subset_insert a σ.1
  have hmem : a ∈ τ.1 := Finset.mem_insert_self a σ.1
  obtain ⟨pos, hpos⟩ : ∃ pos : Fin ((insert a σ.1).card.pred + 1),
      τ.1.orderEmbOfFin (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr τ.2.1)).symm pos = a := by
    have : a ∈ Set.range (τ.1.orderEmbOfFin
        (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr τ.2.1)).symm) := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    exact this
  induction x' using Quotient.inductionOn with
  | _ t =>
    refine ⟨Quotient.mk _ (Term.func (Sum.inl (Sum.inl (Sum.inl (Sum.inr PUnit.unit))) :
      (LS83.pairLangM2 P.E Pr.n).Functions 2)
      ![Term.var (pos, 0), t.relabel (Prod.map (placeSucc hst σ'.2.1 τ.2.1) id)]), ?_⟩
    rw [infra_83_m_yHull_mk T n sd I s2 τ, infra_83_m_yHull_mk T n sd I s2 σ' t]
    show sd.g (Structure.funMap (retM3 P.E Pr.n) _) = sd.g (Structure.funMap (retM3 P.E Pr.n) _)
    congr 2
    funext i
    fin_cases i
    · show Hull83.bundleOf (fun i => sd.base (s2.e i)) τ.1 _ (pos, (0 : Fin 2).castSucc) = _
      simp only [Hull83.bundleOf, hpos]
      rfl
    · show @Term.realize _ sd.N ((psiM P.E Pr.n).reduct sd.N) _ _
        (t.relabel (Prod.map (placeSucc hst σ'.2.1 τ.2.1) id)) = _
      rw [@Term.realize_relabel]
      congr 1
      funext p
      exact infra_83_bundleOf_placeSucc (fun i => sd.base (s2.e i)) hst σ'.2.1 τ.2.1 _ _
        (p.1, p.2.castSucc)

/-- **The sample set of the `Y`-piece hull of a support:** `g[m_τ[Y_τ-hull]]`. -/
noncomputable def yHullSet83 (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [Nonempty I] (s2 : Stage2Data83 T n sd I) (τ : OCol83.Idx I)
    (hτ : τ.1.card ≤ n + 2) : Set (P.E.obj sd.Jp).carrier :=
  Set.range fun z : ((yPieces83 P Pr T.hc T.hcoh T.hY).obj τ.1.card.pred).carrier =>
    sd.g (s2.m (smallSup83 n τ hτ) (yHull83 P Pr T.hc T.hcoh T.hY _ z))

/-- **(3g.13c.1) The hull set is closed under the `X`-language (open).** The `Y`-piece is closed under
the functions of the `Y`-language, which contains the `X`-language (`pairLangR ⊆ pairLangM2`); the match
`m_τ` commutes with them (`infra_83_m_yHull_mk`, `xFun_emb`). -/
theorem infra_83_yHullSet_closed (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [Nonempty I] (s2 : Stage2Data83 T n sd I) (τ : OCol83.Idx I)
    (hτ : τ.1.card ≤ n + 2) :
    ∀ {k} (f : (LS83.pairLangR P.E).Functions k) (x : Fin k → sd.N),
      (∀ i, sd.g (x i) ∈ yHullSet83 T n sd I s2 τ hτ) →
        sd.g (xFun P.E Pr.n f x) ∈ yHullSet83 T n sd I s2 τ hτ := by
  classical
  intro k' f x hx
  choose z hz using hx
  have hz' : ∀ i, s2.m (smallSup83 n τ hτ) (yHull83 P Pr T.hc T.hcoh T.hY _ (z i)) = x i :=
    fun i => sd.g.injective (hz i)
  choose t ht using fun i => Quotient.exists_rep (z i)
  refine ⟨Quotient.mk _ (Term.func (Sum.inl f : (LS83.pairLangM2 P.E Pr.n).Functions k') t), ?_⟩
  show sd.g (s2.m (smallSup83 n τ hτ) (yHull83 P Pr T.hc T.hcoh T.hY _ (Quotient.mk _ _))) = _
  rw [infra_83_m_yHull_mk T n sd I s2 (smallSup83 n τ hτ)]
  congr 1
  change Structure.funMap (L := LS83.pairLangM3 P.E Pr.n) ((psiM P.E Pr.n).onFunction (Sum.inl f))
    (fun i => @Term.realize _ sd.N ((psiM P.E Pr.n).reduct sd.N) _ _ (t i)) =
    Structure.funMap (L := LS83.pairLangM3 P.E Pr.n)
      (((psiM P.E Pr.n).comp (chiM P.E Pr.n)).onFunction f) x
  congr 1
  funext i
  rw [← infra_83_m_yHull_mk T n sd I s2 (smallSup83 n τ hτ), ht i, hz' i]

/-- **(3g.13c.2) The hull set meets the `X`-chart (open).** A chart-`X` point of the hull: the generator
`(0, 0)` (`hθ`, `chartXM_emb`, `chart_X`). -/
theorem infra_83_yHullSet_chart_ne (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [Nonempty I] (s2 : Stage2Data83 T n sd I) (τ : OCol83.Idx I)
    (hτ : τ.1.card ≤ n + 2) :
    ∃ j : sd.J, P.E.skeleton (sd.emb j) ∈ yHullSet83 T n sd I s2 τ hτ := by
  classical
  let k := τ.1.card.pred
  have hX : chartXM P.E Pr.n (s2.m (smallSup83 n τ hτ)
      (Quotient.mk _ (Term.var ((0 : Fin (k + 1)), (0 : Fin 3))))) := by
    refine (chartXM_emb P Pr (s2.m (smallSup83 n τ hτ)) _).2 ?_
    refine (chartXM_emb P Pr (Hull83.hullEmb (L := LS83.pairLangM3 P.E Pr.n) _) _).1 ?_
    show chartXM P.E Pr.n ((Hull83.witB T.hc k).v (0, 0))
    exact (thetaM_zero _ _ _).1 (Hull83.witB_realize T.hc T.hθ k 0 0)
  obtain ⟨j, hj⟩ := (sd.chart_X _).1 hX
  refine ⟨j, Quotient.mk _ (Term.var ((0 : Fin (k + 1)), (0 : Fin 2))), ?_⟩
  rw [hj]
  rfl

/-- **(3g.13c.3) The chart of the hull set consists of matched positions (open).** Paper: "their
representing positions were included in the partial matching". A chart-`X` point of the sample lying in
the hull set is the match of a chart-`X` point of the `Y`-piece, i.e. of `η` of an `X`-piece point
(`chartXM_emb`, `hullVal_yHull83`, `xSortSet83`, `hηr`, `xcol.facts`), whose position `p` is matched to
`e₀ (JHinj_τ p)` (`Stage3jData83.hmatch`). -/
theorem infra_83_yHullSet_chart (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [Nonempty I] (s2 : Stage2Data83 T n sd I)
    (sj : Stage3jData83 T n sd I s2) (τ : OCol83.Idx I) (hτ : τ.1.card ≤ n + 2) (j : sd.J)
    (hj : P.E.skeleton (sd.emb j) ∈ yHullSet83 T n sd I s2 τ hτ) :
    ∃ p : ↥(T.xcol.ch τ.1.card.pred).H, sj.e0 (T.JHinj I τ p) = j := by
  classical
  obtain ⟨z, hz⟩ := hj
  have h1 : chartXM P.E Pr.n (s2.m (smallSup83 n τ hτ)
      (yHull83 P Pr T.hc T.hcoh T.hY _ z)) := (sd.chart_X _).2 ⟨j, hz.symm⟩
  have h2 : chartXM (M := (Hull83.witB T.hc τ.1.card.pred).M) P.E Pr.n
      (yPieceVal83 P Pr T.hc T.hcoh T.hY _ z) := by
    have h3 := (chartXM_emb P Pr (s2.m (smallSup83 n τ hτ)) _).1 h1
    have h4 := (chartXM_emb P Pr (Hull83.hullEmb (L := LS83.pairLangM3 P.E Pr.n) _) _).2 h3
    rw [Hull83.hullEmb_apply, hullVal_yHull83] at h4
    exact h4
  have h5 : z ∈ xSortSet83 P Pr T.hc T.hcoh T.hY τ.1.card.pred :=
    ⟨Term.var ⟨z, h2⟩, rfl⟩
  obtain ⟨x1, rfl⟩ := (T.hηr _ _).2 h5
  obtain ⟨p, hp⟩ := ((T.xcol.facts τ.1.card.pred).2.1 x1).2 h2
  obtain ⟨hh, hhv, hhm⟩ := sj.hmatch τ.1 τ.2 (hτ) x1
  have hhh : hh = yHull83 P Pr T.hc T.hcoh T.hY _ (T.η.app _ x1) :=
    Hull83.hullVal_injective (L := LS83.pairLangM3 P.E Pr.n) _ (hhv.trans (hullVal_yHull83 _ _ _ _ _ _ _).symm)
  subst hhh
  refine ⟨p, ?_⟩
  have hz' : sd.g (s2.m (smallSup83 n τ hτ) (yHull83 P Pr T.hc T.hcoh T.hY _ (T.η.app _ x1))) =
      P.E.skeleton (sd.emb j) := hz
  rw [hhm, hp] at hz'
  have h6 : P.E.skeleton (sd.emb (sj.e0 (T.JHinj I τ p))) = P.E.skeleton (sd.emb j) := by
    rw [← hz', P.E.skeleton_natural]
    rfl
  exact sd.emb.injective (P.E.skeleton.injective h6)

/-- **(3g.13c.4) Reindexing along an order embedding (proved).** If the set `C ⊆ J` lies in the range of
`φ : A ↪o J`, every element of `E(C)` is, in `E(J)`, the image of an element of `E(A)`. -/
theorem infra_83_reindex (E : OrderPresentation K) {A J : Type u} [LinearOrder A] [Nonempty A]
    [LinearOrder J] [Nonempty J] (φ : A ↪o J) (C : Set J) [Nonempty C]
    (hC : ∀ j ∈ C, j ∈ Set.range φ) (w : (E.obj C).carrier) :
    ∃ z : (E.obj A).carrier,
      E.map (OrderEmbedding.subtype (fun j => j ∈ C)) w = E.map φ z := by
  classical
  let r : C ↪o A := OrderEmbedding.ofStrictMono (fun j => (hC j.1 j.2).choose) (by
    intro j j' hjj
    by_contra hle
    have h1 : (hC j'.1 j'.2).choose ≤ (hC j.1 j.2).choose := not_lt.mp hle
    have h2 := φ.monotone h1
    rw [(hC j.1 j.2).choose_spec, (hC j'.1 j'.2).choose_spec] at h2
    exact absurd hjj (not_lt.mpr h2))
  refine ⟨E.map r w, ?_⟩
  have h1 := congrArg (fun ψ => ψ w) (E.map_comp r φ)
  simp only [Language.Embedding.comp_apply] at h1
  rw [← h1]
  congr 2
  ext j
  exact (hC j.1 j.2).choose_spec.symm

/-- **(3g.13c) A `Y`-piece element matched into the `X`-copy is matched like an `X`-piece element
(proved from 3g.13c.1-4).** Paper: "belong to the embedded `X_H`, because their representing positions
were included in the partial matching". The hull set `T' = g[m_τ[Y_τ-hull]]` is closed under the
`X`-language (3g.13c.1), so `X_inter` puts the value in `E(chart T')`; the chart consists of matched
positions `e₀ (JHinj_τ p)` (3g.13c.3), so by reindexing (3g.13c.4) the value is
`F(emb ∘ e₀ ∘ JHinj_τ)(z)` with `z ∈ E(H^X_τ)`, `z = ε x₀`. -/
theorem infra_83_ret_Xsort (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [Nonempty I] (s2 : Stage2Data83 T n sd I)
    (sj : Stage3jData83 T n sd I s2) (τ : OCol83.Idx I) (hτ : τ.1.card ≤ n + 2)
    (w : ((yPieces83 P Pr T.hc T.hcoh T.hY).obj τ.1.card.pred).carrier)
    (hw : sd.g (s2.m (smallSup83 n τ hτ) (yHull83 P Pr T.hc T.hcoh T.hY _ w)) ∈
      Set.range (P.E.map sd.emb)) :
    ∃ x0 : (T.FX.obj τ.1.card.pred).carrier,
      sd.g (s2.m (smallSup83 n τ hτ) (yHull83 P Pr T.hc T.hcoh T.hY _ w)) =
        P.E.map (((T.JHinj I τ).trans sj.e0).trans sd.emb) ((T.xcol.ch _).ε x0) := by
  classical
  obtain ⟨j0, hj0⟩ := infra_83_yHullSet_chart_ne T n sd I s2 τ hτ
  haveI : Nonempty (Lab83.chart sd.emb (yHullSet83 T n sd I s2 τ hτ)) := ⟨⟨j0, hj0⟩⟩
  have hmem : sd.g (s2.m (smallSup83 n τ hτ) (yHull83 P Pr T.hc T.hcoh T.hY _ w)) ∈
      yHullSet83 T n sd I s2 τ hτ ∩ Set.range (P.E.map sd.emb) := ⟨⟨w, rfl⟩, hw⟩
  rw [sd.X_inter _ (infra_83_yHullSet_closed T n sd I s2 τ hτ)] at hmem
  obtain ⟨w2, hw2⟩ := hmem
  obtain ⟨z, hz⟩ := infra_83_reindex P.E ((T.JHinj I τ).trans sj.e0)
    (Lab83.chart sd.emb (yHullSet83 T n sd I s2 τ hτ))
    (fun j hj => by
      obtain ⟨p, hp⟩ := infra_83_yHullSet_chart T n sd I s2 sj τ hτ j hj
      exact ⟨p, hp⟩) w2
  obtain ⟨x0, rfl⟩ := (T.xcol.ch τ.1.card.pred).bij.2 z
  refine ⟨x0, ?_⟩
  rw [← hw2]
  have h1 := congrArg (fun ψ => ψ w2) (P.E.map_comp (OrderEmbedding.subtype
    (fun j => j ∈ Lab83.chart sd.emb (yHullSet83 T n sd I s2 τ hτ))) sd.emb)
  have h2 := congrArg (fun ψ => ψ ((T.xcol.ch τ.1.card.pred).ε x0))
    (P.E.map_comp ((T.JHinj I τ).trans sj.e0) sd.emb)
  simp only [Language.Embedding.comp_apply] at h1 h2
  exact h1.trans ((congrArg (P.E.map sd.emb) hz).trans h2.symm)

/-- **(3g.13) The retained retractions (proved from 3g.13a-c).** Paper: "The images of `u_*` under the
`λ` selected actual retractions belong to the embedded `X_H`, because their representing positions
were included in the partial matching." For `a ∉ σ` and `u = u_*` read from `y` with
`j y = eY(canon_σ x')` (`gY y = F u`): `F(incl(retr_{i_a} u)) = g (ret (base (e a) 0, m_σ (yHull x')))`
(`ret_eval`, `infra_83_stage3_gY_hull`, 3g.13a) `= g (m_τ (yHull w))` (3g.13b) lies in `E(emb)[E(J)]`
(`F_incl`, `eX_surj`), so (3g.13c) it is `F(emb ∘ e₀ ∘ JHinj_τ)(ε x₀)`, which is `gY` of
`eX (canon_τ x₀) ∈ X_I` (`X_square`, `ψ_canon`). -/
theorem infra_83_ret_core (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ P.eligible)
    (D : ℕ → Set I) (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier)
    (hDm : Monotone D) (hDc : ∀ z, ∃ n, z ∈ D n) (hDk : ∀ n, #(D n) < #I)
    (hPm : Monotone Piece) (hPk : ∀ J, #(Piece J) ≤ ls K)
    (hPS : ∀ J, K.Strong (M := subM83 (Piece J)) (N := (Y I hI).model) (Piece J).subtype)
    (hPc : ∀ y, ∃ J, y ∈ Piece J) (hPsup : PieceSupport83 T I hI Piece)
    (s1 : Stage1Data83 P Pr X Y incl mk I hI D Piece n) (s2 : Stage2Data83 T n sd I)
    (sj : Stage3jData83 T n sd I s2) (G : Stage3GData83 T n sd I hI D Piece s1 s2 sj) :
    ∃ iA : I → sd.R.index, Function.Injective iA ∧
      ∀ (σ : OCol83.Idx I) (_ : σ.1.card ≤ n + 1)
        (x' : ((yPieces83 P Pr T.hc T.hcoh T.hY).obj σ.1.card.pred).carrier) (a : I), a ∉ σ.1 →
        ∀ (y : ((P.scheme.asSystem hI s1.Yu).obj PUnit.unit).carrier)
          (u : ((P.scheme.asSystem sd.M.hμ sd.M.Y).obj PUnit.unit).carrier),
          s1.j.onVertex PUnit.unit y = T.eY I hI PUnit.unit
            (((yPieces83 P Pr T.hc T.hcoh T.hY).limit I).canon σ x') →
          G.gY y = sd.F u →
          ∃ yX, sd.F (sd.M.incl.onVertex PUnit.unit
            ((sd.R.retr (iA a)).onVertex PUnit.unit u)) =
            G.gY (s1.inclu.onVertex PUnit.unit yX) := by
  obtain ⟨iA, hiA, hcode⟩ := infra_83_ret_code T n sd I s2
  refine ⟨iA, hiA, fun σ hσ x' a ha y u hy hu => ?_⟩
  have hσ2 : σ.1.card ≤ n + 2 := hσ.trans (Nat.le_succ _)
  have hτ : (insert a σ.1).card ≤ n + 2 :=
    (Finset.card_insert_le a σ.1).trans (by omega)
  let τ : OCol83.Idx I := ⟨insert a σ.1, Finset.insert_nonempty a σ.1⟩
  have hFu : sd.F u = sd.g (s2.m (smallSup83 n σ hσ2) (yHull83 P Pr T.hc T.hcoh T.hY _ x')) :=
    hu.symm.trans (infra_83_stage3_gY_hull T n sd I hI D Piece s1 s2 sj G σ hσ2 x' y hy)
  have hev := sd.ret_eval (iA a) u
  rw [hcode, Equiv.symm_apply_apply, hFu, Equiv.symm_apply_apply] at hev
  obtain ⟨w, hw⟩ := infra_83_ret_hull_eq T n sd I s2 σ hσ a ha hτ x'
  have hval : sd.F (sd.M.incl.onVertex PUnit.unit
      ((sd.R.retr (iA a)).onVertex PUnit.unit u)) =
      sd.g (s2.m (smallSup83 n τ hτ) (yHull83 P Pr T.hc T.hcoh T.hY _ w)) := by
    rw [← hev, hw]
  have hX : sd.F (sd.M.incl.onVertex PUnit.unit
      ((sd.R.retr (iA a)).onVertex PUnit.unit u)) ∈ Set.range (P.E.map sd.emb) := by
    obtain ⟨x1, hx1⟩ := sd.eX_surj ((sd.R.retr (iA a)).onVertex PUnit.unit u)
    exact ⟨x1, by rw [← hx1]; exact (sd.F_incl x1).symm⟩
  obtain ⟨x0, hx0⟩ := infra_83_ret_Xsort T n sd I s2 sj τ hτ w (hval ▸ hX)
  refine ⟨T.eX I hI PUnit.unit ((T.FX.limit I).canon τ x0), ?_⟩
  rw [hval, hx0, G.X_square, G.ψ_canon]
  have h1 := congrArg (fun φ => φ ((P.E.map (T.JHinj I τ)) ((T.xcol.ch _).ε x0)))
    (P.E.map_comp sj.e0 sd.emb)
  have h2 := congrArg (fun φ => φ ((T.xcol.ch _).ε x0))
    (P.E.map_comp (T.JHinj I τ) (sj.e0.trans sd.emb))
  simp only [Language.Embedding.comp_apply] at h1 h2
  rw [← h1, ← h2]
  rfl

/-- **(3g.14) Many indices avoid all the supports of the tested entries (proved).** A family of fewer
than `#I` finite supports in an infinite `I` of size above `ℵ₀` leaves `#I` indices free (cardinal
arithmetic: `#(⋃ σ) ≤ #ι · ℵ₀ < #I`). -/
theorem infra_83_ret_avoid {I ι : Type u} (hI : ℵ₀ < #I) (hι : #ι < #I) (σ : ι → Finset I) :
    ∃ A : Set I, #A = #I ∧ ∀ s, ∀ a ∈ A, a ∉ σ s := by
  classical
  haveI : Infinite I := Cardinal.infinite_iff.2 hI.le
  let E : Set I := ⋃ s, (σ s : Set I)
  have hE : #E < #I := by
    have h1 : #E ≤ #ι * ⨆ s, #(σ s : Set I) := Cardinal.mk_iUnion_le _
    have h2 : (⨆ s, #(σ s : Set I)) ≤ ℵ₀ :=
      ciSup_le' fun s => (Cardinal.lt_aleph0_of_finite _).le
    have h3 : #ι * ℵ₀ ≤ max (max #ι ℵ₀) ℵ₀ := Cardinal.mul_le_max _ _
    exact lt_of_le_of_lt (h1.trans (mul_le_mul' le_rfl h2) |>.trans h3)
      (max_lt (max_lt hι hI) hI)
  refine ⟨Eᶜ, Cardinal.mk_compl_of_infinite E hE, fun s a ha has => ha ?_⟩
  exact Set.mem_iUnion.2 ⟨s, has⟩

/-- **(3g.15) The retained retractions of `u_*` land in `X_I` (proved from 3g.11-3g.14).** -/
theorem infra_83_stage3_ret_X (n : ℕ) (sd : SampleData83 P Pr T.c (arity83 n) (Order.succ #I))
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ P.eligible)
    (D : ℕ → Set I) (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier)
    (hDm : Monotone D) (hDc : ∀ z, ∃ n, z ∈ D n) (hDk : ∀ n, #(D n) < #I)
    (hPm : Monotone Piece) (hPk : ∀ J, #(Piece J) ≤ ls K)
    (hPS : ∀ J, K.Strong (M := subM83 (Piece J)) (N := (Y I hI).model) (Piece J).subtype)
    (hPc : ∀ y, ∃ J, y ∈ Piece J) (hPsup : PieceSupport83 T I hI Piece)
    (s1 : Stage1Data83 P Pr X Y incl mk I hI D Piece n) (s2 : Stage2Data83 T n sd I)
    (sj : Stage3jData83 T n sd I s2) (G : Stage3GData83 T n sd I hI D Piece s1 s2 sj)
    (ustar : ULift.{u} (Fin Pr.n) ⊕
        nestedList83 D (fun J => (Piece J : Set (Y I hI).model.carrier)) n →
      ((P.scheme.asSystem sd.M.hμ sd.M.Y).obj PUnit.unit).carrier)
    (hread : ∀ s, G.gY (s1.d s).2 = sd.F (ustar s)) :
    ∃ Ret : Set sd.R.index, #I ≤ #Ret ∧ ∀ i ∈ Ret, ∀ s, ∃ y,
      sd.F (sd.M.incl.onVertex PUnit.unit ((sd.R.retr i).onVertex PUnit.unit (ustar s))) =
        G.gY (s1.inclu.onVertex PUnit.unit y) := by
  obtain ⟨iA, hiA, hcore⟩ := infra_83_ret_core T n sd I hI D Piece hDm hDc hDk hPm hPk hPS hPc hPsup
    s1 s2 sj G
  choose σ hσ x' hx' using fun s => infra_83_stage3_d_support T n I hI D Piece hPsup s1 s
  obtain ⟨hcard, -, -⟩ := infra_83_nested_lists (P.aleph0_lt hI) (P.ls_lt hI) D hDm hDc hDk
    (fun J => (Piece J : Set (Y I hI).model.carrier)) hPk
  have hι : #(ULift.{u} (Fin Pr.n) ⊕
      nestedList83 D (fun J => (Piece J : Set (Y I hI).model.carrier)) n) < #I := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (P.aleph0_le hI)
      ((Cardinal.lt_aleph0_of_finite _).trans_le (P.aleph0_le hI)) (hcard n)
  obtain ⟨A, hA, hAσ⟩ := infra_83_ret_avoid (P.aleph0_lt hI) hι (fun s => (σ s).1)
  refine ⟨iA '' A, ?_, ?_⟩
  · rw [Cardinal.mk_image_eq hiA, hA]
  · rintro _ ⟨a, ha, rfl⟩ s
    exact hcore (σ s) (hσ s) (x' s) a (hAσ s a ha) _ _ (hx' s) (hread s)

/-- **(3g) The actual tuple and the retained retractions (proved from 3g.9-3g.15; two open stubs
remain: `infra_83_hull_range`, `infra_83_ret_core`).** Paper: "The specified positions match those
representing an actual tuple `u_* ∈ Y` and its images under the corresponding actual retractions. ...
The host-order embedding identifies `u` with `u_*` and embeds `X_H` into `X`. ... The images of `u_*`
under the `λ` selected actual retractions belong to the embedded `X_H`, because their representing
positions were included in the partial matching." `u_*` is read off `gY (d s)` (range from
`infra_83_hull_range` through `infra_83_stage3_gY_hull`); its mark part is the sample mark
(`infra_83_stage3_mark_read`, `F` injective). -/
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
  have hrange : ∀ s, ∃ u, G.gY (s1.d s).2 = sd.F u := by
    intro s
    obtain ⟨σ, hσ1, x', hx'⟩ := infra_83_stage3_d_support T n I hI D Piece hPsup s1 s
    have hσ : σ.1.card ≤ n + 2 := hσ1.trans (Nat.le_succ _)
    exact ⟨_, (infra_83_stage3_gY_hull T n sd I hI D Piece s1 s2 sj G σ hσ x' _ hx').trans
      (infra_83_hull_range T n sd I s2 (smallSup83 n σ hσ) x').choose_spec.symm⟩
  choose ustar hread using hrange
  refine ⟨ustar, hread, fun a => ?_, ?_⟩
  · apply sd.F_inj
    rw [← hread, infra_83_stage3_mark_read T n sd I hI D Piece hDm hDc hDk hPm hPk hPS hPc hPsup
      s1 s2 sj G a]
  · exact infra_83_stage3_ret_X T n sd I hI D Piece hDm hDc hDk hPm hPk hPS hPc hPsup s1 s2 sj G
      ustar hread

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
theorem infra_83_lemma_8_3_full_single_closed (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    Lemma83ConclusionIn P.scheme Pr (infra_615_closed P) := by
  obtain ⟨X, Y, incl, mk, ⟨T⟩⟩ := infra_83_pair_template_clauses_small P Pr
  exact infra_83_full_single_of_template_list_piece_data P Pr X Y incl mk T
    (infra_83_bounded_list_match P Pr X Y incl mk T)

/-- **Lemma 8.3 for the Prop 5.6 scheme.** `Lemma83Conclusion`, forgetting that the tail lies in
`infra_615_closed P` (`infra_83_lemma_8_3_full_single_closed`). -/
theorem infra_83_lemma_8_3_full_single (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    Lemma83Conclusion P.scheme Pr :=
  (infra_83_lemma_8_3_full_single_closed P Pr).toConclusion

end Stages
end AEC
