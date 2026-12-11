module

public import AEC.Section11.Proposition116Clauses
public import AEC.Section11.infra_11_4_extend_of_preserves

/-!
- result: Proposition 11.6 (Tiled presentations)
- source: aec.tex 4388-4422
- step: clause (2), induced arrows.
- excerpt: 4397 '2. Order embeddings of the corresponding tiles and buffers, fixing the initial pointed data, induce arrows, including between different eligible levels.'; 4418 'Next consider componentwise order embeddings into enlarged tiles and buffers ... This contradicts independence of a over D_s(X). Lemma 11.4 therefore gives an arrow. The proof did not require equal source and target sizes.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in `Proposition116Clauses.lean`, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}

namespace TiledOrders.Embedding

variable {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))}
  {σ : ActiveLabel L ↪ ℕ} {d d' : TiledOrders J₀ σ}

theorem vertexMap_incl (e : TiledOrders.Embedding d d') {s t : Finset (Fin n)} (h : s ⊆ t) :
    (d.incl h).trans (e.vertexMap t) = (e.vertexMap s).trans (d'.incl h) := by
  ext p
  rfl

theorem vertexMap_initIncl (e : TiledOrders.Embedding d d') (s : Finset (Fin n)) :
    (d.initIncl s).trans (e.vertexMap s) = d'.initIncl s := by
  ext j
  rfl

end TiledOrders.Embedding

variable {T : PointedOrderTemplate D} {n : ℕ} {L : Set (Finset (Fin n))}
  {σ : ActiveLabel L ↪ ℕ} {d d' : TiledOrders T.J₀ σ}
  {X Y : GeometricSystem K n L} {PX : X.IsPointed D} {PY : Y.IsPointed D}

/-- The vertex map induced by an embedding of tiled orders. -/
noncomputable def tiledMap (pX : TiledPresentation T d PX) (pY : TiledPresentation T d' PY)
    (e : TiledOrders.Embedding d d') (s : Finset (Fin n)) :
    Language.Embedding K.τ (X.vertex s).carrier (Y.vertex s).carrier :=
  (pY.iso s).symm.toEmbedding.comp ((T.E.map (e.vertexMap s)).comp (pX.iso s).toEmbedding)

theorem iso_tiledMap (pX : TiledPresentation T d PX) (pY : TiledPresentation T d' PY)
    (e : TiledOrders.Embedding d d') (s : Finset (Fin n)) (x : (X.vertex s).carrier) :
    pY.iso s (tiledMap pX pY e s x) = T.E.map (e.vertexMap s) (pX.iso s x) := by
  simp [tiledMap]

/-- The system embedding induced by an embedding of tiled orders: `E(I_s ↪ I'_s)` read through
the two presentations (aec.tex 4418 "identifying the source with its image"). -/
noncomputable def tiledEmb (pX : TiledPresentation T d PX) (pY : TiledPresentation T d' PY)
    (e : TiledOrders.Embedding d d') : PointedSystemEmb PX PY where
  onVertex := tiledMap pX pY e
  onVertex_strong s :=
    have h1 := strong_of_equiv K (pX.iso s) (X.inK s)
    have h2 := K.strong_trans _ _ h1 (T.E.map_strong (e.vertexMap s))
    K.strong_trans _ _ h2 (strong_of_equiv K (pY.iso s).symm (K.strong_mem_cod _ h2))
  comm := by
    intro s t h
    ext x
    apply (pY.iso t).injective
    change pY.iso t (tiledMap pX pY e t (X.le h x)) =
      pY.iso t (Y.le h (tiledMap pX pY e s x))
    rw [iso_tiledMap, pY.comm h, iso_tiledMap, pX.comm h]
    have := congrArg (fun g => T.E.map g (pX.iso s x)) (e.vertexMap_incl h)
    simpa [T.E.map_comp] using this
  pointed := by
    intro s
    ext a
    apply (pY.iso s).injective
    change pY.iso s (tiledMap pX pY e s (PX.copy s a)) = pY.iso s (PY.copy s a)
    rw [iso_tiledMap, pX.pointed, pY.pointed]
    have := congrArg (fun g => T.E.map g (T.copy a)) (e.vertexMap_initIncl s)
    simpa [T.E.map_comp] using this

/-- **Relative independence is preserved by an embedding of tiled orders** (aec.tex 4418). -/
theorem tiledEmb_preservesRelIndep [CategoricalUnbounded K] (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0) {μ ν : Cardinal.{u}} (hd : d.IsAt μ) (hd' : d'.IsAt ν)
    (pX : TiledPresentation T d PX) (pY : TiledPresentation T d' PY)
    (e : TiledOrders.Embedding d d') (hX : X.LargeVertices D) (hY : Y.LargeVertices D) :
    (tiledEmb pX pY e).PreservesRelIndep := by
  /- Proof notes for a later attempt (aec.tex 4418):
     * Vertex independence is matroid independence (`GeometricSystem.IsPointed.indepOver_iff`,
       `PointedSystemEmb.mat_comap`): `X.mat t` is the comap of `Y.mat t` along the vertex map, so
       it suffices to show that a finite `G ⊆ F` stays independent over a finite independent
       `Λ ⊆ D_t(Y)`.
     * `D_t(Y)` is the closure of the lower `P`-sets, so after replacing `Λ` by a finite
       independent set with `Λ ⊆ cl(Λ₀)` one may assume `Λ₀` consists of points `λᵢ ∈ P(Y_{rᵢ})`,
       `rᵢ ⊂ t`; independence of `G ∪ Λ₀` implies that of `G ∪ Λ` (contraction by a subset of
       the closure).
     * Each element of `Y_{rᵢ} = E(I'_{rᵢ})` is `realize τ` for a finitely supported term
       (`realize_surjective`), and `realize_map` makes `E.map` act by substitution. Let `Z` be
       the finite set of all positions supporting the `λᵢ` and the (image of the) support of `G`,
       together with the initial order `J₀`.
     * `Mathlib.Order.CountableDenseLinearOrder` (`PartialIso.exists_across`) gives, block by
       block (initial order, each buffer, each tile), an order embedding `g : Z ↪o I_t` fixing the
       old positions, since the old tiles and buffers are dense without endpoints (`hd`). It
       preserves `tileOf`, so `λᵢ` goes to a point of a lower vertex of `X`.
     * `E(Z)` embeds strongly into `Y_t` by the inclusion and by `E.map (e ∘ g)`; both are maps
       over `M₀` (the copy lives on `J₀`), so `pointMatroid_comap` identifies independence of the
       two images. The second image is `f(G) ∪ f(Λ')` with `Λ' ⊆ D_t(X)`, and independence there
       pulls back to `X` along `f`, contradicting independence of `F` over `D_t(X)`.
  -/
  sorry

/-- Proposition 11.6(2). -/
theorem infra_11_6_arrows (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∀ T : PointedOrderTemplate D, ∃ μ0 : Cardinal.{u}, ∀ μ ν, μ0 ≤ μ → ℵ₀ ≤ μ → μ0 ≤ ν → ℵ₀ ≤ ν →
      Prop116Arrows T n L μ ν := by
  intro T
  refine ⟨D.lam0, fun μ ν _ _ _ _ σ d d' hd hd' X Y PX PY pX pY e => ?_⟩
  have large : ∀ (Z : GeometricSystem K n L) (PZ : Z.IsPointed D), Z.LargeVertices D := by
    intro Z PZ t
    have := Cardinal.mk_le_of_injective (PZ.copy t).injective
    rw [← D.card_eq]
    exact this
  have hX := large X PX
  have hY := large Y PY
  have hpres := tiledEmb_preservesRelIndep hD hls0 hd hd' pX pY e hX hY
  obtain ⟨Q, hQ, hRQ⟩ := infra_11_4_extend_of_preserves K D hD hls0 X Y PX PY hX hY
    (tiledEmb pX pY e) hpres X.piece PX.piece_witnessing
  exact ⟨⟨(tiledEmb pX pY e).onVertex, (tiledEmb pX pY e).onVertex_strong,
    (tiledEmb pX pY e).comm, (tiledEmb pX pY e).pointed,
    ⟨X.piece, Q, PX.piece_witnessing, hQ, hRQ⟩⟩,
    fun s x => iso_tiledMap pX pY e s x⟩

end
end AEC
