module

public import AEC.Section11.Proposition116Clauses
import AEC.Section10.Results
import AEC.Section11.Lemma115Union
import AEC.Section11.TiledRank
public import AEC.Section11.TiledRich
public import AEC.Section11.TiledSystem
import AEC.Section11.Infra_11_4_b

@[expose] public section
/-! ### From infra_11_6_rank -/
section
/-!
- result: Proposition 11.6 (Tiled presentations)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:227-255
- step: clause (1), rank of the relative pieces.
- excerpt: 4396 '1. Each active relative piece has rank µ.'; 4414 'For an active t, omit T_t from I_t. ... By Corollary 10.10, each successor adds a point of P. ... There are µ choices, so the rank over the proper lower vertices is at least µ. It is at most µ by the size of X_t. This proves the first assertion, including the root case t = ∅.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in `Proposition116Clauses.lean`, not a repair.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false in
/-- Proposition 11.6(1): every relative basis at an active label has cardinality `μ`. -/
theorem infra_11_6_rank (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∀ T : PointedOrderTemplate D, ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → ℵ₀ ≤ μ →
      Prop116Rank T n L μ := by
  classical
  intro T
  obtain ⟨lam, hlam, noPair, -, -⟩ := corollary_10_10 K D hD hD0 hls0
  refine ⟨max lam (#T.J₀), ?_⟩
  intro μ hμ hinf σ d hd X PX pres s hs B hB
  obtain ⟨p⟩ := pres
  obtain ⟨hlevel, hJ⟩ := max_le_iff.mp hμ
  let t : SlotLabel σ := ⟨s, hs⟩
  have hX : X.LargeVertices D := fun r => D.card_eq ▸ mk_le_of_injective (PX.copy r).injective
  have upper : Model.card (X.vertex s) ≤ μ := calc
    Model.card (X.vertex s) = Model.card (T.E.obj (d.Vertex s)) := mk_congr (p.iso s).toEquiv
    _ ≤ #(d.Vertex s) + T.E.ell := T.E.card_upper
    _ ≤ μ := add_le_of_le hinf (d.vertex_card_le hd hinf hJ s)
      (T.E.ell_eq ▸ hls0.trans (hlam.le.trans hlevel))
  let I := μ.ord.ToType
  obtain ⟨e⟩ : Nonempty (I ≃ d.tile t) :=
    Cardinal.eq.mp ((mk_ord_toType μ).trans (hd.1 t).2.2.2.symm)
  let before (i : I) := e.symm ⁻¹' Set.Iio i
  let through (i : I) := e.symm ⁻¹' Set.Iic i
  have gain (i : I) : ∃ x ∈ p.cutPoints t (through i), x ∉ p.cutPoints t (before i) := by
    have h : before i ⊆ through i := Set.preimage_mono Set.Iio_subset_Iic_self
    apply p.cutPoints_gain t h (z := e i) (by simp [through]) (by simp [before])
    let A := TiledPresentation.cutModel (T := T) t (before i)
    let A' := TiledPresentation.cutModel (T := T) t (through i)
    have : Nonempty (d.cut t (before i)) := d.cutNonempty t _
    have : Nonempty (d.cut t (through i)) := d.cutNonempty t _
    exact noPair A A' _ (T.E.map_strong (d.cutIncl t h)) (TiledPresentation.cutIncl_pointed t h)
      (hlevel.trans ((d.cut_card_ge t hd _).trans T.E.card_lower))
  choose x hit fresh using gain
  let M := PX.mat hD hls0 hX s
  let C := RelativeSpan K X s
  have base (i : I) : C ⊆ p.cutPoints t (before i) := by
    rw [show C = M.closure (X.lowerPts s) from X.relativeSpan_eq_closure hD hls0 PX hX s]
    apply Set.Subset.trans (M.closure_subset_closure ?_) (p.cutPoints_closed t hD hls0 hX _)
    rintro _ ⟨r, hr, z, hz, rfl⟩
    exact p.lower_mem_cutPoints t _ hr hz
  obtain ⟨inj, ind⟩ := independent_gains M C x (fun i => p.cutPoints t (before i)) base
    (fun _ => p.cutPoints_closed t hD hls0 hX _)
    (fun i => (PX.mat_E hD hls0 hX s) ▸ p.cutPoints_ground t _ (hit i))
    (fun {j i} h => p.cutPoints_mono t (U := through j) (V := before i)
      (Set.preimage_mono (Set.Iic_subset_Iio.mpr h)) (hit j))
    fresh
  apply le_antisymm ((mk_set_le B).trans upper)
  calc μ = #(Set.range x) := (mk_ord_toType μ).symm.trans (mk_range_eq x inj).symm
       _ ≤ #B := ind.cardinalMk_le_isBase (PX.isRelBasis_isBase hD hls0 hX hB)

end
end AEC
end

/-! ### From infra_11_6_presents -/
section
/-!
- result: Proposition 11.6 (Tiled presentations)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:227-255
- step: the tiled orders present objects of G_L at µ.
- excerpt: 4406 'Let I_s be the indicated suborder and set X_s = E(I_s) ... All I_s have size µ, since they contain all buffers. The models have size µ and are strongly included according to their labels. ... coherence gives the required strong inclusion of M_0.'; 4408 'Choose a relative basis H_s of P(X_s) over the union of its proper lower P-sets for every active s. We first prove that the indexed family of these choices is independent ... This proves the decomposition without first assuming the system axioms.'; 4410 'Theorem 10.5 preserves and reflects the independence relation.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in `Proposition116Clauses.lean`, not a repair.
- note: INTERPRETATION (Dec 15): the threshold µ₀ also covers the fixed-diagram bound, so the tiled roots carry ∆ (aec.tex 4388 "Choose a fixed initial order carrying the whole enumeration of M₀"; 4015).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Every tiled datum at a sufficiently large `µ` presents a pointed system uniform at `µ`. -/
theorem infra_11_6_presents (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∀ T : PointedOrderTemplate D, ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → ℵ₀ ≤ μ →
      Prop116Presents T n L μ := by
  /- aec.tex 4406-4410, via `TiledSystem.lean`: the vertices `X_s = E(I_s)` with their
     intrinsic point matroids (Theorem 10.5), the pieces `H_s` chosen as bases over the relative
     spans before any system is assembled, joint independence and disjointness by the finite move
     (`TiledSys.transfer`), spanning by induction on labels, and uniform rank from
     `infra_11_6_rank` applied to the assembled presentation. -/
  intro T
  obtain ⟨μr, hr⟩ := infra_11_6_rank K D hD hD0 hls0 hL T
  -- INTERPRETATION (Dec 15): the threshold also covers the stable-diagram bound of the fixed
  -- diagram ∆ (aec.tex 4015 "a sufficiently large well-ordered presentation").
  refine ⟨max (max μr D.diagramBound) (max D.lam0 #T.J₀), ?_⟩
  intro μ hμ hinf σ d hd
  obtain ⟨hμrb, hμ'⟩ := max_le_iff.mp hμ
  obtain ⟨hμr, hbig⟩ := max_le_iff.mp hμrb
  obtain ⟨hlam, hJ⟩ := max_le_iff.mp hμ'
  let X := TiledSys.tsys d hD hls0 hL μ
  let PX : X.IsPointed D := TiledSys.tsysP d hD hls0 hL hd hinf hbig
  let pres : TiledPresentation T d PX := TiledSys.tsysPres d hD hls0 hL hd hinf hbig
  refine ⟨X, PX, ⟨rfl, fun s hs => ?_⟩, TiledSys.tobj_card_eq d hL hd hinf hJ (hls0.trans hlam),
    ⟨pres⟩⟩
  exact hr μ hμr hinf σ d hd X PX ⟨pres⟩ s hs _ (TiledSys.tsys_isRelBasis d hD hls0 hL hd hinf hbig s)

end
end AEC
end

/-! ### From infra_11_6_rich -/
section
/-!
- result: Proposition 11.6 (Tiled presentations)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:227-255
- step: clause (3), simultaneous rich extension.
- excerpt: 4399 '3. A presentation has an extension by an arrow gaining µ independent complementary coordinates at every active label simultaneously.'; 4420 'To obtain simultaneous gains, enlarge all tiles with µ fresh points and, if desired, enlarge the buffers. ... Hence the complementary rank at t is µ. The preceding arrow assertion allows any old pieces to extend, and Lemma 11.4 combines the relative choices into one partition. This proves the simultaneous assertion.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in `Proposition116Clauses.lean`, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- One active label of Proposition 11.6(3) (aec.tex 4420). In a system presenting the enlarged
tiles, the image of the old piece at `s` extends to a basis over the relative span with at least
`µ` further points: the strict-growth argument of clause (1), begun over the cut keeping the old
`t`-tile, adjoins the `µ` fresh points of the tile one at a time. -/
theorem rich_label_gain (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
    {T : PointedOrderTemplate D} {n : ℕ} {L : Set (Finset (Fin n))} {σ : ActiveLabel L ↪ ℕ}
    {d : TiledOrders T.J₀ σ} {lam μ : Cardinal.{u}} (hlam : lam ≤ μ) (hinf : ℵ₀ ≤ μ)
    (noPair : ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
      K.Strong f → f.comp A.copy = B.copy → lam ≤ Model.card A.M →
      (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
      Function.Bijective f)
    (hd : d.IsAt μ) {X Y : GeometricSystem K n L} {PX : X.IsPointed D} {PY : Y.IsPointed D}
    (pX : TiledPresentation T d PX) (pY : TiledPresentation T d.enlarge PY)
    (hX : X.LargeVertices D) (hY : Y.LargeVertices D) (s : Finset (Fin n)) (hs : s ∈ L) :
    ∃ Q, Y.IsRelBasis s Q ∧ tiledMap pX pY d.enlargeEmb s '' X.piece s hs ⊆ Q ∧
      μ ≤ #↥(Q \ tiledMap pX pY d.enlargeEmb s '' X.piece s hs) := by
  classical
  let t : SlotLabel σ := ⟨s, hs⟩
  have hd' := d.enlarge_isAt hd hinf
  let gP := tiledMap pX pY d.enlargeEmb s '' X.piece s hs
  let M := PY.mat hD hls0 hY s
  let RS := RelativeSpan K Y s
  have hpiece := infra_11_4_piece_relbasis K D hD hls0 X PX hX X.piece PX.piece_witnessing s hs
  -- aec.tex 4420 "The preceding arrow assertion allows any old pieces to extend" (4418).
  have hgP : (M.contract RS).Indep gP := (PY.indepOver_iff hD hls0 hY s gP).1
    ((tiledEmb_preservesRelIndep hD hls0 hd hinf pX pY d.enlargeEmb hX hY).image hpiece.1)
  -- The `µ` fresh points of the `t`-tile, enumerated by `µ`; a cut keeps the old tile.
  let I := μ.ord.ToType
  obtain ⟨eF⟩ : Nonempty (I ≃ d.tile t) :=
    Cardinal.eq.mp ((mk_ord_toType μ).trans (hd.1 t).2.2.2.symm)
  let V (S : Set I) : Set (d.enlarge.tile t) := {z | ∀ y, z = d.freshPt t y → eF.symm y ∈ S}
  have V_mono {S S' : Set I} (h : S ⊆ S') : V S ⊆ V S' := fun z hz y hy => h (hz y hy)
  have old_mem (S : Set I) (x : d.tile t) : d.enlargeEmb.onTile t x ∈ V S :=
    fun y hy => absurd hy (d.oldPt_ne_freshPt t x y)
  have fresh_mem {S : Set I} {i : I} : d.freshPt t (eF i) ∈ V S ↔ i ∈ S := by
    refine ⟨fun h => by simpa using h (eF i) rfl, fun h y hy => ?_⟩
    obtain rfl := d.freshPt_injective t hy
    simpa using h
  -- aec.tex 4414 "By Corollary 10.10, each successor adds a point of P."
  have gain (i : I) :
      ∃ x ∈ pY.cutPoints t (V (Set.Iic i)), x ∉ pY.cutPoints t (V (Set.Iio i)) := by
    have h : V (Set.Iio i) ⊆ V (Set.Iic i) := V_mono Set.Iio_subset_Iic_self
    apply pY.cutPoints_gain t h (z := d.freshPt t (eF i)) (fresh_mem.2 (Set.mem_Iic.2 le_rfl))
      (fun h' => lt_irrefl i (fresh_mem.1 h'))
    let A := TiledPresentation.cutModel (T := T) t (V (Set.Iio i))
    let A' := TiledPresentation.cutModel (T := T) t (V (Set.Iic i))
    have : Nonempty (d.enlarge.cut t (V (Set.Iio i))) := d.enlarge.cutNonempty t _
    have : Nonempty (d.enlarge.cut t (V (Set.Iic i))) := d.enlarge.cutNonempty t _
    exact noPair A A' _ (T.E.map_strong (d.enlarge.cutIncl t h))
      (TiledPresentation.cutIncl_pointed t h)
      (hlam.trans ((d.enlarge.cut_card_ge t hd' _).trans T.E.card_lower))
  choose x hit fresh using gain
  -- aec.tex 4420 "This base contains X_t and all proper lower vertices of Y."
  have base (i : I) : RS ∪ gP ⊆ pY.cutPoints t (V (Set.Iio i)) := by
    refine Set.union_subset ?_ ?_
    · rw [show RS = M.closure (Y.lowerPts s) from Y.relativeSpan_eq_closure hD hls0 PY hY s]
      apply Set.Subset.trans (M.closure_subset_closure ?_) (pY.cutPoints_closed t hD hls0 hY _)
      rintro _ ⟨r, hr, z, hz, rfl⟩
      exact pY.lower_mem_cutPoints t _ hr hz
    · rintro _ ⟨z, hz, rfl⟩
      exact TiledPresentation.tiledMap_mem_cutPoints pX pY d.enlargeEmb t _ (old_mem _)
        (hpiece.1.1 hz)
  -- aec.tex 4420 "Adjoining the fresh points of the t-tile yields µ independent points over
  -- that larger base."
  obtain ⟨inj, ind⟩ := independent_gains M (RS ∪ gP) x
    (fun i => pY.cutPoints t (V (Set.Iio i))) base
    (fun _ => pY.cutPoints_closed t hD hls0 hY _)
    (fun i => (PY.mat_E hD hls0 hY s) ▸ pY.cutPoints_ground t _ (hit i))
    (fun {j i} h => pY.cutPoints_mono t (V_mono (Set.Iic_subset_Iio.mpr h)) (hit j))
    fresh
  rw [← Matroid.contract_contract] at ind
  obtain ⟨hdisj, hind⟩ := hgP.contract_indep_iff.1 ind
  obtain ⟨Q, hsub, hQ⟩ := infra_11_4_extend_relbasis K D hD hls0 Y PY hY s _
    ((PY.indepOver_iff hD hls0 hY s _).2 hind)
  refine ⟨Q, hQ, Set.subset_union_right.trans hsub, ?_⟩
  -- aec.tex 4420 "Hence the complementary rank at t is µ."
  calc μ = #(Set.range x) := (mk_ord_toType μ).symm.trans (mk_range_eq x inj).symm
    _ ≤ #↥(Q \ gP) := mk_le_mk_of_subset fun y hy =>
      ⟨hsub (Or.inl hy), Set.disjoint_left.1 hdisj hy⟩

/-- Proposition 11.6(3). -/
theorem infra_11_6_rich (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∀ T : PointedOrderTemplate D, ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → ℵ₀ ≤ μ →
      Prop116Rich T n L μ := by
  /- aec.tex 4420: enlarge every tile by `µ` fresh points (`TiledOrders.enlarge`, buffers
     unchanged), present the enlarged orders by `infra_11_6_presents`, gain `µ` complementary
     points at each active label (`rich_label_gain`), and combine the relative bases into one
     partition by Lemma 11.4 (`infra_11_4_assemble`). Re-piecing the presented system along that
     partition makes the tiled embedding a piece-carrying arrow. -/
  classical
  intro T
  obtain ⟨lam, -, noPair, -, -⟩ := corollary_10_10 K D hD hD0 hls0
  obtain ⟨μp, hpres⟩ := infra_11_6_presents K D hD hD0 hls0 hL T
  refine ⟨max lam μp, ?_⟩
  intro μ hμ hinf σ d hd X PX pX
  obtain ⟨hlam, hμp⟩ := max_le_iff.mp hμ
  have hd' := d.enlarge_isAt hd hinf
  obtain ⟨Y0, PY0, hY0u, hY0card, ⟨pY0⟩⟩ := hpres μ hμp hinf σ d.enlarge hd'
  have hX : X.LargeVertices D := fun r => D.card_eq ▸ mk_le_of_injective (PX.copy r).injective
  have hY0 : Y0.LargeVertices D :=
    fun r => D.card_eq ▸ mk_le_of_injective (PY0.copy r).injective
  choose Q hQ hgQ hQμ using fun s (hs : s ∈ L) =>
    rich_label_gain K D hD hls0 hlam hinf noPair hd pX pY0 hX hY0 s hs
  -- aec.tex 4420 "Lemma 11.4 combines the relative choices into one partition."
  have hW := infra_11_4_assemble K D hD hls0 Y0 PY0 hY0 Q hQ
  let Y := Y0.repiece Q
  let PY : Y.IsPointed D := PY0.repiece Q hW
  let pY : TiledPresentation T d.enlarge PY := ⟨pY0.iso, pY0.comm, pY0.pointed⟩
  let f := tiledEmb pX pY d.enlargeEmb
  let g := f.toGeometricArrow hD hls0 hX hgQ
  have card (s) {S : Set (Y0.vertex s).carrier} : #S ≤ μ :=
    (mk_set_le _).trans (hY0card s).le
  refine ⟨d.enlarge, d.enlargeEmb, Y, PY, pY, g, hd', ⟨hY0u.1, fun s hs => ?_⟩, f.pointed,
    fun s hs => ?_, iso_tiledMap pX pY d.enlargeEmb⟩
  · exact le_antisymm (card s) ((hQμ s hs).trans (mk_le_mk_of_subset Set.sdiff_subset))
  · exact le_antisymm (card s) (hQμ s hs)

end
end AEC
end
