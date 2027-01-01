module

public import AEC.Section11.Proposition116Clauses
public import AEC.Section11.Infra_11_4_b
public import AEC.Section11.TiledMoveGeom

@[expose] public section
/-! ### From infra_11_6_arrows -/
section
/-!
- result: Proposition 11.6 (Tiled presentations)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:227-255
- step: clause (2), induced arrows.
- excerpt: 4397 '2. Order embeddings of the corresponding tiles and buffers, fixing the initial pointed data, induce arrows, including between different eligible levels.'; 4418 'Next consider componentwise order embeddings into enlarged tiles and buffers ... This contradicts independence of a over D_s(X). Lemma 11.4 therefore gives an arrow. The proof did not require equal source and target sizes.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in `Proposition116Clauses.lean`, not a repair. Proof: the induced embedding `tiledEmb` (`TiledInduced.lean`) preserves relative independence (`tiledEmb_preservesRelIndep`, `TiledMoveGeom.lean`: the finite dependence witness is moved into the old tiles by `exists_zdata`, `TiledMove.lean`), so Lemma 11.4 makes it an arrow. The standing hypothesis `lsNumber K ≤ D.lam0` is used by Lemma 11.4.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}

/-- Proposition 11.6(2). -/
theorem infra_11_6_arrows (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∀ T : PointedOrderTemplate D, ∃ μ0 : Cardinal.{u}, ∀ μ ν, μ0 ≤ μ → ℵ₀ ≤ μ → μ0 ≤ ν → ℵ₀ ≤ ν →
      Prop116Arrows T n L μ ν := by
  intro T
  refine ⟨D.lam0, fun μ ν _ hμ _ _ σ d d' hd hd' X Y PX PY pX pY e => ?_⟩
  have large : ∀ (Z : GeometricSystem K n L) (PZ : Z.IsPointed D), Z.LargeVertices D := by
    intro Z PZ t
    have := Cardinal.mk_le_of_injective (PZ.copy t).injective
    rw [← D.card_eq]
    exact this
  have hX := large X PX
  have hY := large Y PY
  have hpres := tiledEmb_preservesRelIndep hD hls0 hd hμ pX pY e hX hY
  obtain ⟨Q, hQ, hRQ⟩ := infra_11_4_extend_of_preserves K D hD hls0 X Y PX PY hX hY
    (tiledEmb pX pY e) hpres X.piece PX.piece_witnessing
  exact ⟨⟨(tiledEmb pX pY e).onVertex, (tiledEmb pX pY e).onVertex_strong,
    (tiledEmb pX pY e).comm, (tiledEmb pX pY e).pointed,
    ⟨X.piece, Q, PX.piece_witnessing, hQ, hRQ⟩⟩,
    fun s x => iso_tiledMap pX pY e s x⟩

end
end AEC
end

/-! ### From infra_11_6_strips -/
section
/-!
- result: Proposition 11.6 (Tiled presentations)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:249-253
- step: clause (4), disjoint convex substrips of a tile.
- excerpt: 4400 '4. Tiles may be chosen with µ pairwise disjoint convex substrips, each of size µ.'; 4422 'Finally a lexicographic sum, indexed by a linear order of size µ, of dense endpoint-free orders of size µ is still dense and endpoint-free and has size µ. Its summands are the desired convex substrips.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in `Proposition116Clauses.lean`, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

/-- Proposition 11.6(4): a tile at `µ` with `µ` pairwise disjoint convex substrips of size `µ`. -/
theorem infra_11_6_strips (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) : Prop116Strips μ := by
  -- aec.tex 4422: "a lexicographic sum, indexed by a linear order of size µ, of dense
  -- endpoint-free orders of size µ is still dense and endpoint-free and has size µ. Its summands
  -- are the desired convex substrips." Index `ι` of size `µ`; summand `W = ι ×ₗ ℚ`.
  let ι : Type u := μ.ord.ToType
  have hι : #ι = μ := Cardinal.mk_ord_toType μ
  have hW : #(ι ×ₗ ℚ) = μ := by
    change #(ι × ℚ) = μ
    rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_eq_aleph0 ℚ, hι, Cardinal.lift_aleph0]
    exact Cardinal.mul_eq_left hμ hμ (by simpa using aleph0_pos.ne')
  have hT : #(ι ×ₗ (ι ×ₗ ℚ)) = μ := by
    change #(ι × (ι ×ₗ ℚ)) = μ
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hι, hW]
    exact Cardinal.mul_eq_self hμ
  refine ⟨ι ×ₗ (ι ×ₗ ℚ), inferInstance, inferInstance, inferInstance, inferInstance, hT, ι,
    fun i => {p | (ofLex p).1 = i}, hι, ?_, fun i => ⟨?_, ?_⟩⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro p hp hq
    exact hij (hp.symm.trans hq)
  · refine ⟨fun a ha b hb x hx => ?_⟩
    have h1 : (ofLex a).1 ≤ (ofLex x).1 := (Prod.Lex.monotone_fst _ _ hx.1)
    have h2 : (ofLex x).1 ≤ (ofLex b).1 := (Prod.Lex.monotone_fst _ _ hx.2)
    have ha' : (ofLex a).1 = i := ha
    have hb' : (ofLex b).1 = i := hb
    show (ofLex x).1 = i
    exact le_antisymm (hb' ▸ h2) (ha' ▸ h1)
  · rw [← hW]
    refine Cardinal.mk_congr ⟨fun p => (ofLex p.1).2, fun w => ⟨toLex (i, w), rfl⟩,
      fun p => ?_, fun w => rfl⟩
    obtain ⟨p, hp⟩ := p
    have hp' : (ofLex p).1 = i := hp
    apply Subtype.ext
    change toLex (i, (ofLex p).2) = p
    rw [← hp']
    rfl

end
end AEC
end

/-! ### From infra_11_6_template -/
section
/-!
- result: Proposition 11.6 (Tiled presentations)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:227-255
- step: the fixed pointed template.
- excerpt: 4388 'The order template E gives a presentation in G_L as follows. Choose a fixed initial order carrying the whole enumeration of M_0.'; 4406 'using the literal embeddings supplied by Theorem 2.6 ... The initial order was chosen to contain the supports of the fixed enumeration of M_0.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in `Proposition116Clauses.lean`, not a repair.
- note: INTERPRETATION (Dec 15): the template is the fixed placement of aec.tex 4015 ("Fix the stabilized diagram ∆ of this entire enumeration"), so it carries ∆.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The order template of Theorem 2.6 with a fixed initial order carrying a pointed copy of `M₀`.
At the sufficiently closed level `λ₀` the model `E(J₀)` of the initial order `J₀` of size `λ₀` is
isomorphic to `M₀` (categoricity at `λ₀`), which gives the pointed copy with its diagram `Δ`. -/
theorem infra_11_6_template (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    Nonempty (PointedOrderTemplate D) := by
  haveI : HasArbitrarilyLargeModels K := arbitrarilyLarge_of_categoricalUnbounded K
  obtain ⟨E, hmem, -⟩ := theorem_2_6 K
  let P := singleModelData_of_categorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have hinf : ℵ₀ ≤ D.lam0 := P.aleph0_le hμ
  have hls : lsNumber K < D.lam0 := P.ls_lt hμ
  let J : Type u := lvlOrder D.lam0
  have hJ : #J = D.lam0 := mk_lvlOrder hinf
  have hcard : Model.card (E.obj J) = D.lam0 := by
    apply le_antisymm
    · calc Model.card (E.obj J) ≤ #J + E.ell := E.card_upper
        _ = D.lam0 := by rw [hJ, E.ell_eq]; exact Cardinal.add_eq_left hinf hls.le
    · calc D.lam0 = #J := hJ.symm
        _ ≤ Model.card (E.obj J) := E.card_lower (I := J)
  obtain ⟨iso⟩ := hD0.categorical.unique_model D.M0 (E.obj J) D.inM0 (hmem J) D.card_eq hcard
  have hs : K.Strong iso.toEmbedding := strong_of_equiv K iso D.inM0
  -- INTERPRETATION (Dec 15): the template is the fixed placement of aec.tex 4015, whose large
  -- presentation carries the fixed diagram ∆ by definition.
  have hne : Nonempty D.Placement := ⟨⟨E, J, inferInstance, inferInstance, iso.toEmbedding, hs⟩⟩
  let Pl := Classical.choice hne
  have hPm : K.Mem (Pl.E.obj Pl.J₀) := K.strong_mem_cod _ Pl.copy_strong
  have h := D.Delta_strong D.M0 (Pl.E.obj Pl.J₀) (Language.Embedding.refl K.τ D.M0.carrier)
    Pl.copy D.inM0 hPm Pl.copy_strong D.Delta_base
  exact ⟨{ E := Pl.E
           J₀ := Pl.J₀
           order := Pl.order
           nonempty := Pl.nonempty
           copy := Pl.copy
           copy_strong := Pl.copy_strong
           copy_delta := by simpa using h
           copy_diagram := fun _ => MinimalTypeData.Placement.fixed_hasDiagram hne }⟩

end
end AEC
end
