module

public import AEC.Section11.Infra_11_10_s0_b_a
public import AEC.Section11.Infra_11_10_s0_b_b
public import AEC.Section11.TiledRich
public import AEC.Section11.GLObjectCode
public import AEC.Section11.Infra_11_11_a_b_a
public import AEC.Section11.GLRichExtension
public import AEC.Section11.Theorem119
public import AEC.Section11.Proposition116
public import AEC.Section11.Claim1110
public import AEC.Section10.Results
public import AEC.Section10.PointMatroid
public import AEC.Section10.Infra_10_7_s1
public import AEC.Section11.Infra_11_10_s0_a
public import AEC.Section11.Claim1110Pos
public import AEC.Section11.GLComplementaryRank

@[expose] public section
/-! ### From infra_11_10_tb_transport -/
section
/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:623-627
- step: transport of a witness extension along the return isomorphism: a child of the node V.
- excerpt: aec.tex 4494 "Transport the two witness extensions along this isomorphism to form the children of V. Their marked tuples are fresh over V, and their diagrams with f have the two specified different values. ... Extend chosen basis pieces at every step."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own. The child is the witness `Y c`, reached from `V` by the return isomorphism (`infra_11_10_tb_return_iso`) followed by `X → Y c`, re-pieced by `infra_11_10_tb_exchange` and realized as an object of `G_L` (aec.tex 4428).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A child of the node `V` for the witness `c` (aec.tex 4494): an extension `V → V'` with
complementary pieces `extra'` over `V`, a fresh tuple `m'` in them, and the diagram of `m'`
with the image of `f` equal to that of `b^c` with `f`. -/
theorem infra_11_10_tb_transport {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L} [CategoricalInUnboundedlyMany K]
    (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
    (w : TbWitness Gb hμ X labs hlabs) {β : Type u} (f : β → Occurrence K S (W.asSystem hμ X))
    (hβ : #β < μ) {V : W.Object μ hμ} (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V))
    (hsf : W.permitted (X := X) (Y := V) sf) (c : Bool) :
    ∃ (V' : W.Object μ hμ) (sk : SystemArrow K S (W.asSystem hμ V) (W.asSystem hμ V'))
      (kg : GeometricArrow K (Gb.G V) (Gb.G V'))
      (extra' : ∀ s, s ∈ L → Set ((Gb.G V').vertex s).carrier)
      (m' : ∀ i : ULift.{u} (Fin k), ((Gb.G V').vertex (labs i.down)).carrier),
      W.permitted (X := V) (Y := V') sk ∧ kg.IsPointed (Gb.P V) (Gb.P V') ∧
      SchemeFacesAgree kg sk (Gb.F V) (Gb.F V') ∧ IsPieceExtension kg extra' ∧
      (∀ i, m' i ∈ extra' (labs i.down) (hlabs i.down)) ∧
      Function.Injective (fun i => (⟨labs i.down, m' i⟩ :
        Σ t : Finset (Fin n), ((Gb.G V').vertex t).carrier)) ∧
      TbDiag w f c V' (SystemArrow.comp sf sk) m' := by
  -- aec.tex 4494: "Transport the two witness extensions along this isomorphism to form the
  -- children of V. ... Extend chosen basis pieces at every step."
  classical
  have hμinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hlen : #(ULift.{u} (Fin k) ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hμinf ((by simp : #(ULift.{u} (Fin k)) < ℵ₀).trans_le hμinf) hβ
  have hcard : ∀ (Z : W.Object μ hμ), (Gb.G Z).LargeVertices D := fun Z t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective ((Gb.P Z).copy t).injective
  have hpiece : ∀ (Z : W.Object μ hμ) s (hs : s ∈ L), #((Gb.G Z).piece s hs) = μ :=
    fun Z s hs => ((Gb.G Z).piece_card s hs).trans ((Gb.uniform μ hμ Z).2 s hs)
  -- the return isomorphism d : V → X fixing f (aec.tex 4494)
  obtain ⟨d, hdi, hdf⟩ := infra_11_10_tb_return_iso W sf hsf f hβ
  have hdp : W.permitted (X := V) (Y := X) d := W.structural_iso V X d hdi
  have hdb := W.isStructIso_bijective V X d hdi
  obtain ⟨dP, hdag⟩ := (Gb.permitted_iff μ μ hμ hμ V X d).1 hdp
  have hcb : ∀ {Z : GeometricSystem K n L} {s t : Finset (Fin n)} (h : s = t),
      Function.Bijective (castCarrier (Y := Z) h) := by
    intro Z s t h; subst h; exact ⟨fun a b hab => hab, fun y => ⟨y, rfl⟩⟩
  have hdPb : ∀ t, Function.Bijective (dP.onVertex t) := by
    intro t
    obtain ⟨v, rfl⟩ := (Gb.F V).vertex.surjective t
    obtain ⟨h1, e1⟩ := hdag v
    have hcomp : (castCarrier h1 ∘ dP.onVertex ((Gb.F V).vertex v)) ∘ ((Gb.F V).carrier v) =
        ((Gb.F X).carrier v) ∘ d.onVertex v := by
      funext x; exact (e1 x).symm
    have hb : Function.Bijective (((Gb.F X).carrier v) ∘ d.onVertex v) :=
      ((Gb.F X).carrier v).bijective.comp (hdb v)
    rw [← hcomp, Function.Bijective.of_comp_iff _ ((Gb.F V).carrier v).bijective,
      Function.Bijective.of_comp_iff' (hcb h1)] at hb
    exact hb
  -- the image of the named pieces of V is a witnessing partition of X; exchange in Y c
  have hRw := GLObjectCode.imageWitness hD hls0 (hcard V) dP hdPb (Gb.P V).piece_witnessing
  obtain ⟨⟨extra, hdisj, hunion, hmem⟩, hinj⟩ := w.hfr c
  have hpe : IsPieceExtension (w.g c) extra := fun s hs => ⟨hdisj s hs, hunion s hs⟩
  obtain ⟨hNw, hNd⟩ := infra_11_10_tb_exchange K hD hls0 (Gb.P X) (Gb.P (w.Y c)) (w.g c)
    (w.hp c) extra hpe _ hRw
  set N : ∀ s, s ∈ L → Set ((Gb.G (w.Y c)).vertex s).carrier := fun s hs =>
    (w.g c).onVertex s '' (dP.onVertex s '' (Gb.G V).piece s hs) ∪ extra s hs with hN
  have hNc : ∀ s (hs : s ∈ L), #(N s hs) = μ := by
    intro s hs
    have hA : #((w.g c).onVertex s '' (dP.onVertex s '' (Gb.G V).piece s hs)) = μ := by
      rw [mk_image_eq ((w.g c).onVertex s).injective, mk_image_eq (dP.onVertex s).injective,
        hpiece V s hs]
    apply le_antisymm
    · refine (mk_union_le _ _).trans ?_
      rw [hA]
      have hB : #(extra s hs) ≤ μ :=
        (mk_le_mk_of_subset (by rw [← hunion s hs]; exact Set.subset_union_right)).trans
          (hpiece (w.Y c) s hs).le
      exact (add_le_add le_rfl hB).trans (add_eq_self hμinf).le
    · exact hA.symm.le.trans (mk_le_mk_of_subset Set.subset_union_left)
  let PY' := (Gb.P (w.Y c)).repiece N hNw
  have hU : ((Gb.G (w.Y c)).repiece N).UniformAt μ := ⟨(Gb.uniform μ hμ (w.Y c)).1, hNc⟩
  obtain ⟨V', φ, hφp, hφb, hφpc⟩ := Gb.realize μ hμ _ PY' hU
  -- the geometric arrow from V to the re-pieced Y c: (w.g c) after dP
  let qE : PointedSystemEmb (Gb.P V) PY' :=
    { onVertex := fun t => ((w.g c).onVertex t).comp (dP.onVertex t)
      onVertex_strong := fun t => K.strong_trans (dP.onVertex t) ((w.g c).onVertex t)
        (dP.onVertex_strong t) ((w.g c).onVertex_strong t)
      comm := by
        intro s t h
        ext x
        have hf : dP.onVertex t ((Gb.G V).le h x) = (Gb.G X).le h (dP.onVertex s x) :=
          DFunLike.congr_fun (dP.comm h) x
        have hg : (w.g c).onVertex t ((Gb.G X).le h (dP.onVertex s x)) =
            (Gb.G (w.Y c)).le h ((w.g c).onVertex s (dP.onVertex s x)) :=
          DFunLike.congr_fun ((w.g c).comm h) _
        show (w.g c).onVertex t (dP.onVertex t ((Gb.G V).le h x)) = _
        rw [hf]
        exact hg
      pointed := fun t => by
        ext x
        show (w.g c).onVertex t (dP.onVertex t ((Gb.P V).copy t x)) = (Gb.P (w.Y c)).copy t x
        rw [show dP.onVertex t ((Gb.P V).copy t x) = (Gb.P X).copy t x from
          DFunLike.congr_fun (dP.pointed t) x]
        exact DFunLike.congr_fun (w.hp c t) x }
  let q := qE.toGeometricArrow hD hls0 (hcard V) (fun s hs => by
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inl ⟨dP.onVertex s x, ⟨x, hx, rfl⟩, rfl⟩)
  obtain ⟨kg, hkg⟩ := GeometricArrow.exists_comp K (Gb.G V) _ (Gb.G V') q φ
  have hkgx : ∀ t x, kg.onVertex t x = φ.onVertex t ((w.g c).onVertex t (dP.onVertex t x)) :=
    fun t x => by rw [hkg]; rfl
  have hkp : kg.IsPointed (Gb.P V) (Gb.P V') := by
    intro t
    ext x
    show kg.onVertex t ((Gb.P V).copy t x) = (Gb.P V').copy t x
    rw [hkgx, show dP.onVertex t ((Gb.P V).copy t x) = (Gb.P X).copy t x from
        DFunLike.congr_fun (dP.pointed t) x,
      show (w.g c).onVertex t ((Gb.P X).copy t x) = (Gb.P (w.Y c)).copy t x from
        DFunLike.congr_fun (w.hp c t) x]
    exact DFunLike.congr_fun (hφp t) x
  -- the scheme arrow from Y c to V' of the realizing isomorphism
  let eP : PointedSystemMap (Gb.P (w.Y c)) (Gb.P V') :=
    { onVertex := φ.onVertex
      onVertex_strong := φ.onVertex_strong
      comm := φ.comm
      pointed := hφp
      extends_witness := ⟨N, (Gb.G V').piece, hNw, (Gb.P V').piece_witnessing,
        fun s hs => (hφpc s hs).subset⟩ }
  obtain ⟨e, heag⟩ := Gb.arrow_exists μ μ hμ hμ (w.Y c) V' eP
  have he : W.permitted (X := w.Y c) (Y := V') e :=
    (Gb.permitted_iff μ μ hμ hμ (w.Y c) V' e).2 ⟨_, heag⟩
  have hcast3 : ∀ {a b c' d' : Finset (Fin n)} (H1 : a = b) (H2 : b = c') (H3 : c' = d')
      (y : ((Gb.G V).vertex a).carrier),
      castCarrier (Y := Gb.G V') H3 (φ.onVertex c' (castCarrier (Y := Gb.G (w.Y c)) H2
        ((w.g c).onVertex b (castCarrier (Y := Gb.G X) H1 (dP.onVertex a y))))) =
      castCarrier (H1.trans (H2.trans H3)) (kg.onVertex a y) := by
    intro a b c' d' H1 H2 H3 y
    subst H1; subst H2; subst H3
    exact (hkgx a y).symm
  have hφinj : ∀ s, Function.Injective (φ.onVertex s) := fun s => (φ.onVertex s).injective
  refine ⟨V', SystemArrow.comp (SystemArrow.comp d (w.sf c)) e, kg,
    fun s hs => φ.onVertex s '' extra s hs, fun i => φ.onVertex _ (w.m c i.down),
    W.comp _ _ (W.comp _ _ hdp (w.hf c)) he, hkp, ?_, ?_, ?_, ?_, ?_⟩
  · -- faces agree: compose the three agreements
    intro v
    obtain ⟨h1, e1⟩ := hdag v
    obtain ⟨h2, e2⟩ := w.hface c v
    obtain ⟨h3, e3⟩ := heag v
    refine ⟨h1.trans (h2.trans h3), fun x => ?_⟩
    show (Gb.F V').carrier v (e.onVertex v ((w.sf c).onVertex v (d.onVertex v x))) = _
    rw [e3, e2, e1]
    exact hcast3 h1 h2 h3 _
  · -- complementary pieces of V' over V
    intro s hs
    have himg : kg.onVertex s '' (Gb.G V).piece s hs =
        φ.onVertex s '' ((w.g c).onVertex s '' (dP.onVertex s '' (Gb.G V).piece s hs)) := by
      ext y
      simp only [Set.mem_image, hkgx]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [himg]
    refine ⟨(Set.disjoint_image_iff (hφinj s)).2 (hNd s hs), ?_⟩
    rw [← hφpc s hs]
    exact (Set.image_union _ _ _).symm
  · intro i
    exact ⟨w.m c i.down, hmem i.down, rfl⟩
  · intro i j hij
    apply ULift.ext
    apply hinj
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp hij
    have hl : labs i.down = labs j.down := h1
    show (⟨labs i.down, w.m c i.down⟩ : Σ t : Finset (Fin n), ((Gb.G (w.Y c)).vertex t).carrier) =
      ⟨labs j.down, w.m c j.down⟩
    refine Sigma.ext hl ?_
    have key : ∀ {s t : Finset (Fin n)} (hst : s = t) (x : ((Gb.G (w.Y c)).vertex s).carrier)
        (y : ((Gb.G (w.Y c)).vertex t).carrier),
        HEq (φ.onVertex s x) (φ.onVertex t y) → HEq x y := by
      intro s t hst x y hxy
      subst hst
      exact heq_of_eq ((φ.onVertex s).injective (eq_of_heq hxy))
    exact key hl _ _ h2
  · -- the diagram of the new marks with f, carried from Y c along e
    have hT := W.diagram_preserved (w.Y c) V' e he
      (typeJoint (p := asTuple (w.sf c) (w.hf c) (freshOcc Gb (w.Y c) labs hlabs (w.m c))) f)
      hlen hlen
    have heq : (fun t => (⟨(typeJoint (p := asTuple (w.sf c) (w.hf c)
        (freshOcc Gb (w.Y c) labs hlabs (w.m c))) f t).1, e.onVertex _ (typeJoint
        (p := asTuple (w.sf c) (w.hf c) (freshOcc Gb (w.Y c) labs hlabs (w.m c))) f t).2⟩ :
        Occurrence K S (W.asSystem hμ V'))) =
        Sum.elim (fun i : ULift.{u} (Fin k) => (Gb.F V').toOccurrence
          (⟨labs i.down, hlabs i.down, φ.onVertex _ (w.m c i.down)⟩ : Coordinate (Gb.G V')))
          (fun j => (SystemArrow.comp sf (SystemArrow.comp (SystemArrow.comp d (w.sf c)) e)).mapOcc
            (f j)) := by
      funext t
      rcases t with i | j
      · exact infra_11_11_occ_map (Gb.F (w.Y c)) (Gb.F V') e (fun t => φ.onVertex t) heag
          ⟨labs i.down, hlabs i.down, w.m c i.down⟩
      · show e.mapOcc ((w.sf c).mapOcc (f j)) =
          e.mapOcc ((w.sf c).mapOcc (d.mapOcc (sf.mapOcc (f j))))
        rw [hdf j]
    rw [heq] at hT
    exact W.diagram_symm _ _ _ _ hT

end
end AEC
end

/-! ### From infra_11_10_tbc_rich -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:634-643
- step: rich extensions of arbitrary systems at categorical levels.
- excerpt: aec.tex 4498 "There is a common system U with the same property: present any system and make a rich extension, transporting it over X using categoricity."; 4399 Proposition 11.6(3) "A presentation has an extension by an arrow gaining µ independent complementary coordinates at every active label simultaneously."; 4388 "let µ be sufficiently large for the pointed pregeometry and the no-proper-pair conclusion".
- note: interpretation, not a repair (Dec 8): "present any system ... transporting it over X using categoricity": a tiled datum at `µ` (tiles and buffers from Proposition 11.6(4)) presents an object `P` of `G_L` at `µ` (Proposition 11.6); `G_L` categoricity gives a vertex-bijective arrow `X → P`, so `X` itself (with its own pieces) is presented by the same tiled datum; Proposition 11.6(3), which holds for any chosen old pieces (4420 "The preceding arrow assertion allows any old pieces to extend"), gives the rich extension of `X`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- At sufficiently large levels where `G_L` is categorical, every system has a rich extension. -/
theorem infra_11_10_tbc_rich (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → ℵ₀ ≤ μ → GLCategoricalAt D n L μ →
      RichExtensionsAt D n L μ := by
  obtain ⟨T, μ0, hcl, -⟩ := proposition_11_6 K D hD hD0 hls0 hL
  refine ⟨μ0, fun μ hμ h0 hcat X PX hX => ?_⟩
  obtain ⟨hpres, -, hrich, hstrips⟩ := hcl μ hμ h0
  -- A tiled datum at `µ`: every tile and buffer a dense endpoint-free order of size `µ`.
  obtain ⟨Tl, inst, hd, hmin, hmax, hcard, -⟩ := hstrips
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (ActiveLabel L)
  let σ : ActiveLabel L ↪ ℕ := ⟨f, hf⟩
  let d : TiledOrders T.J₀ σ := ⟨fun _ => Tl, fun _ => Tl, fun _ => inst, fun _ => inst⟩
  have hdμ : d.IsAt μ := ⟨fun _ => ⟨hd, hmin, hmax, hcard⟩, fun _ => ⟨hd, hmin, hmax, hcard⟩⟩
  -- "present any system": the presentation `P` is an object of `G_L` at `µ`.
  obtain ⟨P, PP, hP, -, ⟨pP⟩⟩ := hpres σ d hdμ
  -- "transporting it over X using categoricity": a vertex-bijective arrow `X → P`.
  obtain ⟨φ, hφ⟩ := hcat X P PX PP hX hP
  let e : ∀ s, (X.vertex s).carrier ≃[K.τ] (P.vertex s).carrier := fun s =>
    { Equiv.ofBijective (φ.onVertex s) (hφ s) with
      map_fun' := fun g x => (φ.onVertex s).map_fun g x
      map_rel' := fun r x => (φ.onVertex s).map_rel r x }
  let pX : TiledPresentation T d PX :=
    { iso := fun s => (pP.iso s).comp (e s)
      comm := by
        intro s t h x
        have hc := DFunLike.congr_fun (φ.comm h) x
        simp only [Language.Embedding.comp_apply] at hc
        change pP.iso t (φ.onVertex t (X.le h x)) = T.E.map (d.incl h) (pP.iso s (φ.onVertex s x))
        rw [hc, pP.comm]
      pointed := by
        intro s a
        have hc := DFunLike.congr_fun (φ.pointed s) a
        simp only [Language.Embedding.comp_apply] at hc
        change pP.iso s (φ.onVertex s (PX.copy s a)) = _
        rw [hc, pP.pointed] }
  -- Proposition 11.6(3) for the presentation `X` (any old pieces).
  obtain ⟨d', -, Y, PY, -, g, -, hY, hg, hgr, -⟩ := hrich σ d hdμ X PX pX
  exact ⟨Y, PY, g, hY, hg, hgr⟩

end
end AEC
end

/-! ### From infra_11_10_zero_card -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes
- source: source/openai-tex/build/sections/11-geometric-systems.tex:9-11
- step: on zero axes a pointed system uniform at a level above the threshold of Corollary 10.10
  has its vertex of size the level.
- excerpt: aec.tex 4316 "All model sizes exceed the threshold of Corollary 10.10. ... At an
  eligible uniform level µ, all vertices have size µ."; 4146 "for every pointed model M with
  ‖M‖ > λ, |P(M)| = rk(P(M)) = ‖M‖".
- reading: the single piece is a basis of the point set of the root (Definition 11.1, zero axes),
  of size `µ`, so the rank clause of Corollary 10.10 gives `‖X_∅‖ = µ`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_10_zero_card (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))} (μ : Cardinal.{u}), lam < μ →
        ∀ (Y : GeometricSystem K n L) (PY : Y.IsPointed D), Y.UniformAt μ → n = 0 →
          ∀ t, Model.card (Y.vertex t) = μ := by
  classical
  obtain ⟨lam, hlam0, -, -, hrank⟩ := corollary_10_10 K D hD hD0 hls0
  refine ⟨lam, hlam0, ?_⟩
  intro n L μ hlamμ Y PY hY hn t
  subst hn
  have hsub : ∀ s t : Finset (Fin 0), s = t := fun s t => Subsingleton.elim s t
  obtain rfl : t = Finset.univ := hsub _ _
  have hL0 : (Finset.univ : Finset (Fin 0)) ∈ L := by
    rw [hsub Finset.univ ∅]
    exact Y.admissible.empty_mem
  have hle : ∀ (h : (Finset.univ : Finset (Fin 0)) ⊆ Finset.univ)
      (z : (Y.vertex Finset.univ).carrier), Y.le h z = z := by
    intro h z
    rw [show Y.le h = Language.Embedding.refl K.τ _ from Y.le_refl _]
    rfl
  let M : PointedModel K D :=
    ⟨Y.vertex Finset.univ, PY.copy Finset.univ, PY.copy_strong _, PY.copy_delta _⟩
  have hpc : #(Y.piece Finset.univ hL0) = μ := (Y.piece_card _ hL0).trans (hY.2 _ hL0)
  have hge : μ ≤ Model.card M.M := hpc ▸ Cardinal.mk_set_le _
  have hind : ∀ F : Set M.M.carrier, F.Finite → F ⊆ Y.piece Finset.univ hL0 →
      pointIndep D M.M M.copy F := by
    intro F hF hFs
    refine PY.piece_indep F hF fun y hy => ⟨Finset.univ, hL0, y, hFs hy, hle _ y⟩
  have hlow : {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ Finset.univ, ∃ z, z ∈ Y.piece s hs ∧
      Y.le hst z = y} = Y.piece Finset.univ hL0 := by
    ext y
    constructor
    · rintro ⟨s, hs, hst, z, hz, rfl⟩
      obtain rfl : s = Finset.univ := hsub _ _
      rw [hle]
      exact hz
    · intro hy
      exact ⟨Finset.univ, hL0, subset_refl _, y, hy, hle _ y⟩
  have hspan : {x | InPointSet D M.M M.copy x} =
      PointClosureOf (pointIndep D M.M M.copy) (Y.piece Finset.univ hL0) := by
    have h := Y.span Finset.univ
    rw [PY.inP_eq, hlow] at h
    have hI : Y.indep Finset.univ = pointIndep D M.M M.copy :=
      funext fun S => propext (PY.indep_eq _ S)
    rw [hI] at h
    exact h
  have := hrank M (Y.inK _) (lt_of_lt_of_le hlamμ hge) _ hind hspan
  exact this.symm.trans hpc

end
end AEC
end

/-! ### From infra_11_10_zk_fresh_indep -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes, step 2 (fresh is free)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:53
- step: Types in the pointed scheme over a whole pointed base are the underlying K-types
- excerpt: Proof. At zero axes this is the base-change calculation of Proposition 10.7.
- reading: on zero axes a jointly fresh tuple is a list of distinct new basis elements of the
  root over `P(X_∅)`: its entries are points and, appended to any independent list from the
  image of `X_∅`, stay independent (the hypotheses of Proposition 10.7's base change, in the form
  of `infra_10_7_same_type`). INTERPRETATION (Dec 8), not a repair of the English proof.
- proof: the pieces of `Y_∅` are a basis partition (Definition 11.1, aec.tex 4332 "The basis
  partition witnesses the definition"), so the image of `X`'s piece together with the
  complementary piece is independent in the point matroid of `Y_∅` (Theorem 10.5, aec.tex 4026);
  `P(X_∅)` is spanned by `X`'s piece and strong embeddings over `M₀` carry closures into closures
  (aec.tex 4031), so the image of an independent list from `X_∅` lies in the closure of that
  image; skew transfer then keeps it independent together with the fresh entries. Products are
  permutation invariant (aec.tex 4012), so the order of the list does not matter. The standing
  hypothesis `lsNumber K ≤ λ₀` of Claim 11.10 (`claim_11_10`, `infra_11_10_zero_ktype`) is passed in;
  it is the hypothesis of Theorem 10.5's pregeometry. INTERPRETATION, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

private noncomputable def zkfPull {α β : Type u} (g : α → β) :
    (l : List β) → (∀ a ∈ l, ∃ c, g c = a) → List α
  | [], _ => []
  | a :: as, h =>
    Classical.choose (h a (List.mem_cons.mpr (Or.inl rfl))) ::
      zkfPull g as (fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem zkfPull_map {α β : Type u} (g : α → β) (l : List β)
    (h : ∀ a ∈ l, ∃ c, g c = a) : (zkfPull g l h).map g = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [zkfPull, ih, Classical.choose_spec (h a (List.mem_cons.mpr (Or.inl rfl)))]

/-- Finite independence is a property of the finite set (aec.tex 4012 "Products are permutation
invariant, so independence is a property of the finite set"): any duplicate-free list with the
same entries as an independent list is independent. -/
theorem zkf_finiteIndependent_of_mem {K : AbstractElementaryClass.{u}} (D : MinimalTypeData K)
    (hD : D.ProductAxioms) {M : Model K.τ} {incl : Language.Embedding K.τ D.M0.carrier M.carrier}
    {zs xs : List M.carrier} (hzs : FiniteIndependent D M incl zs) (hxs : xs.Nodup)
    (hmem : ∀ z, z ∈ zs ↔ z ∈ xs) : FiniteIndependent D M incl xs := by
  classical
  refine ⟨hxs, fun a ha => hzs.inP a ((hmem a).2 ha), ?_⟩
  intro N f g ys hN hf hg hcard hgf hys
  have hcov : ∀ a ∈ zs, ∃ c, g c = a := by
    intro a ha
    have : a ∈ ys.map g := hys ▸ (hmem a).1 ha
    obtain ⟨c, -, hc⟩ := List.mem_map.1 this
    exact ⟨c, hc⟩
  set ws := zkfPull (⇑g) zs hcov
  have hws : ws.map g = zs := zkfPull_map (⇑g) zs hcov
  have hP := hzs.product N f g ws hN hf hg hcard hgf hws
  refine hD.perm N f ws ys ?_ hP
  have hndW : ws.Nodup := List.Nodup.of_map g (hws ▸ hzs.nodup)
  have hndY : ys.Nodup := List.Nodup.of_map g (hys ▸ hxs)
  refine (List.perm_ext_iff_of_nodup hndW hndY).mpr fun a => ?_
  constructor
  · intro ha
    have h1 : g a ∈ xs := (hmem _).1 (hws ▸ List.mem_map_of_mem ha)
    rw [← hys] at h1
    obtain ⟨c, hc, hca⟩ := List.mem_map.1 h1
    exact g.injective hca ▸ hc
  · intro ha
    have h1 : g a ∈ zs := (hmem _).2 (hys ▸ List.mem_map_of_mem ha)
    rw [← hws] at h1
    obtain ⟨c, hc, hca⟩ := List.mem_map.1 h1
    exact g.injective hca ▸ hc

/-- A pointed vertex contains a copy of `M₀`, so it has at least `λ₀` elements. -/
theorem zkf_card_le {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {Z : GeometricSystem K n L} (PZ : Z.IsPointed D)
    (t : Finset (Fin n)) : D.lam0 ≤ Model.card (Z.vertex t) := by
  rw [← D.card_eq]
  exact Cardinal.mk_le_of_injective (PZ.copy t).injective

/-- On zero axes, finite subsets of the root piece are independent in the root (Definition 11.1:
the pieces form a basis partition of the top; aec.tex 4012, independence is reflected along the
inclusion of the root into the top). -/
theorem zkf_piece_indep (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
    {L : Set (Finset (Fin 0))} {Z : GeometricSystem K 0 L} (PZ : Z.IsPointed D)
    (hL : (∅ : Finset (Fin 0)) ∈ L) (G : Set (Z.vertex ∅).carrier) (hG : G ⊆ Z.piece ∅ hL)
    (hGf : G.Finite) : pointIndep D (Z.vertex ∅) (PZ.copy ∅) G := by
  rw [infra_pm_indep_map K D hD (Z.vertex ∅) (PZ.copy ∅) (Z.inK ∅) (PZ.copy_strong ∅)
    (zkf_card_le PZ ∅) hls0 (Z.vertex Finset.univ) (PZ.copy Finset.univ)
    (Z.le (Finset.subset_univ ∅)) (Z.inK _) (PZ.copy_strong _) (Z.le_strong _)
    (PZ.copy_comm _) G]
  refine PZ.piece_indep _ (hGf.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨∅, hL, z, hG hz, rfl⟩

theorem infra_11_10_zk_fresh_indep (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {L : Set (Finset (Fin 0))}
    (X Y : GeometricSystem K 0 L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (f : GeometricArrow K X Y) (hf : f.IsPointed PX PY)
    (k : ℕ) (labs : Fin k → Finset (Fin 0)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, (Y.vertex (labs i)).carrier) (hfr : JointlyFreshIndexed f labs hlabs b) :
    (∀ x ∈ List.ofFn (fun i => Y.le (fun z _ => z.elim0 : labs i ⊆ ∅) (b i)),
        InPointSet D (Y.vertex ∅) (PY.copy ∅) x) ∧
      ∀ F : List (X.vertex ∅).carrier, FiniteIndependent D (X.vertex ∅) (PX.copy ∅) F →
        FiniteIndependent D (Y.vertex ∅) (PY.copy ∅)
          (F.map (f.onVertex ∅) ++ List.ofFn (fun i => Y.le (fun z _ => z.elim0 : labs i ⊆ ∅) (b i))) := by
  classical
  have hsub0 : ∀ s : Finset (Fin 0), s = ∅ := fun s => Subsingleton.elim _ _
  have hlabs0 : labs = fun _ => ∅ := funext fun i => hsub0 _
  subst hlabs0
  have hleY : ∀ (h : (∅ : Finset (Fin 0)) ⊆ ∅) (z : (Y.vertex ∅).carrier), Y.le h z = z := by
    intro h z
    rw [show Y.le h = Language.Embedding.refl K.τ _ from Y.le_refl _]
    rfl
  have hleX : ∀ (h : (∅ : Finset (Fin 0)) ⊆ ∅) (z : (X.vertex ∅).carrier), X.le h z = z := by
    intro h z
    rw [show X.le h = Language.Embedding.refl K.τ _ from X.le_refl _]
    rfl
  simp only [hleY]
  have hL : (∅ : Finset (Fin 0)) ∈ L := Y.admissible.empty_mem
  -- the point matroid of the root `Y_∅` (Theorem 10.5)
  set Mt := pointMatroid K D hD (Y.vertex ∅) (PY.copy ∅) (Y.inK ∅) (PY.copy_strong ∅)
    (zkf_card_le PY ∅) hls0 with hMt
  have hMind : ∀ S : Set (Y.vertex ∅).carrier, pointIndep D (Y.vertex ∅) (PY.copy ∅) S →
      Mt.Indep S := by
    intro S hS
    have hsubS := fun {A : Set (Y.vertex ∅).carrier} (hA : A ⊆ S) =>
      infra_10_5_indep_subset K D hD (Y.vertex ∅) (PY.copy ∅) (Y.inK ∅) (PY.copy_strong ∅)
        (zkf_card_le PY ∅) hls0 hA hS
    exact ⟨fun x hx => (pointIndep_singleton_iff D hD _ _ (Y.inK ∅) x).1
      (hsubS (Set.singleton_subset_iff.2 hx)), fun J hJ _ => hsubS hJ⟩
  -- the root piece of `Y` is independent
  have hPY : Mt.Indep (Y.piece ∅ hL) :=
    ⟨fun x hx => (pointIndep_singleton_iff D hD _ _ (Y.inK ∅) x).1
      (zkf_piece_indep K D hD hls0 PY hL {x} (Set.singleton_subset_iff.2 hx)
        (Set.finite_singleton x)),
     fun J hJ hJf => zkf_piece_indep K D hD hls0 PY hL J hJ hJf⟩
  obtain ⟨⟨extra, hdisj, hunion, hbmem⟩, hinj⟩ := hfr
  have hb : ∀ i, b i ∈ extra ∅ hL := hbmem
  set Bs := f.onVertex ∅ '' X.piece ∅ hL with hBs
  have hJsub : Set.range b ⊆ extra ∅ hL := Set.range_subset_iff.2 hb
  have hBsY : Bs ⊆ Y.piece ∅ hL := by
    rw [← hunion ∅ hL]; exact Set.subset_union_left
  have hBJ : Mt.Indep (Bs ∪ Set.range b) := hPY.subset (by
    rw [← hunion ∅ hL]; exact Set.union_subset_union_right _ hJsub)
  have hdBJ : Disjoint Bs (Set.range b) := (hdisj ∅ hL).mono_right hJsub
  refine ⟨fun x hx => ?_, fun F hF => ?_⟩
  · -- the fresh entries are points
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    have : b i ∈ Mt.E := hBJ.subset_ground (Or.inr ⟨i, rfl⟩)
    exact this
  -- the image of `F` lies in the closure of the image of `X`'s piece
  have hlow : X.lower ∅ ⊆ X.piece ∅ hL := by
    rintro x ⟨s, hs, hst, y, hy, rfl⟩
    obtain rfl := hsub0 s
    rw [hleX]; exact hy
  have hXpts : X.piece ∅ hL ⊆ {x | InPointSet D (X.vertex ∅) (PX.copy ∅) x} := fun x hx =>
    (pointIndep_singleton_iff D hD _ _ (X.inK ∅) x).1
      (zkf_piece_indep K D hD hls0 PX hL {x} (Set.singleton_subset_iff.2 hx)
        (Set.finite_singleton x))
  have hXcl : X.inP ∅ = pointClosure D (X.vertex ∅) (PX.copy ∅) (X.lower ∅) := by
    rw [X.span_lower]
    have : X.indep ∅ = pointIndep D (X.vertex ∅) (PX.copy ∅) :=
      funext fun S => propext (PX.indep_eq ∅ S)
    rw [this, pointClosureOf_pointIndep D hD _ _ (X.inK ∅)]
  have hfimg : f.onVertex ∅ '' X.lower ∅ ⊆ {x | InPointSet D (Y.vertex ∅) (PY.copy ∅) x} :=
    fun x hx => hPY.subset_ground (hBsY (Set.image_mono hlow hx))
  set Is : Set (Y.vertex ∅).carrier := {x | x ∈ F.map (f.onVertex ∅)} with hIs
  have hIcl : Is ⊆ Mt.closure Bs := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have haP : a ∈ X.inP ∅ := by
      rw [PX.inP_eq]; exact hF.inP a ha
    rw [hXcl] at haP
    have h1 := infra_pm_closure_map K D hD (X.vertex ∅) (PX.copy ∅) (X.inK ∅) (PX.copy_strong ∅)
      (zkf_card_le PX ∅) hls0 (Y.vertex ∅) (PY.copy ∅) (f.onVertex ∅) (Y.inK ∅)
      (PY.copy_strong ∅) (f.onVertex_strong ∅) (hf ∅) (hlow.trans hXpts) haP
    rw [← infra_pm_closure K D hD (Y.vertex ∅) (PY.copy ∅) (Y.inK ∅) (PY.copy_strong ∅)
      (zkf_card_le PY ∅) hls0 hfimg] at h1
    exact Mt.closure_subset_closure (Set.image_mono hlow) h1
  have hIind : Mt.Indep Is := by
    apply hMind
    have h0 : pointIndep D (X.vertex ∅) (PX.copy ∅) {a | a ∈ F} := ⟨F, hF, fun z => Iff.rfl⟩
    have h1 := (infra_pm_indep_map K D hD (X.vertex ∅) (PX.copy ∅) (X.inK ∅) (PX.copy_strong ∅)
      (zkf_card_le PX ∅) hls0 (Y.vertex ∅) (PY.copy ∅) (f.onVertex ∅) (Y.inK ∅)
      (PY.copy_strong ∅) (f.onVertex_strong ∅) (hf ∅) _).1 h0
    have he : f.onVertex ∅ '' {a | a ∈ F} = Is := by
      ext x; simp [hIs, List.mem_map]
    rwa [he] at h1
  -- skew transfer (matroid calculus)
  obtain ⟨hIJ, hdIJ⟩ := infra_pm_skew Mt hIind hIcl hBJ hdBJ
  have hfinIJ : (Is ∪ Set.range b).Finite :=
    (List.finite_toSet _).union (Set.finite_range b)
  obtain ⟨zs, hzs, hmz⟩ := hIJ.2 _ subset_rfl hfinIJ
  have hbinj : Function.Injective b := fun i j h =>
    hinj (congrArg (fun x => (⟨∅, x⟩ : Σ t : Finset (Fin 0), (Y.vertex t).carrier)) h)
  refine zkf_finiteIndependent_of_mem D hD hzs ?_ ?_
  · rw [List.nodup_append]
    refine ⟨hF.nodup.map (f.onVertex ∅).injective, List.nodup_ofFn.2 hbinj, ?_⟩
    intro a ha c hc hac
    subst hac
    exact Set.disjoint_left.1 hdIJ (show a ∈ Is from ha) (List.mem_ofFn.1 hc)
  · intro z
    rw [← hmz z, List.mem_append, List.mem_ofFn]
    rfl

end
end AEC
end

/-! ### From infra_11_10_zk_glue -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes, gluing the two amalgams
- source: source/openai-tex/build/sections/11-geometric-systems.tex:601-603
- step: an amalgam or type identification over that base already fixes the point
- excerpt: Types in the pointed scheme over a whole pointed base are the underlying K-types: an amalgam or type identification over that base already fixes the point.
- reading: the two roots are each amalgamated with the known product `N₀`; cutting both
  amalgams down to size `μ` and amalgamating over `N₀` at the closed level `μ` (no amalgamation
  is assumed elsewhere, aec.tex 457) gives one K-amalgam of the roots identifying both images.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_10_zk_glue (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (μ : Cardinal.{u}) (hμ : LamClosedLevel K μ) (hls : lsNumber K ≤ μ)
    (N₀ Y0 Y1 N0' N1' : Model K.τ)
    (h0 : Language.Embedding K.τ Y0.carrier N0'.carrier)
    (k0 : Language.Embedding K.τ N₀.carrier N0'.carrier)
    (h1 : Language.Embedding K.τ Y1.carrier N1'.carrier)
    (k1 : Language.Embedding K.τ N₀.carrier N1'.carrier) :
    K.Mem N₀ → K.Mem Y0 → K.Mem Y1 → K.Mem N0' → K.Mem N1' →
    K.Strong h0 → K.Strong k0 → K.Strong h1 → K.Strong k1 →
    Model.card N₀ = μ → Model.card Y0 = μ → Model.card Y1 = μ →
    ∃ (N : Model K.τ) (m0 : Language.Embedding K.τ Y0.carrier N.carrier)
      (m1 : Language.Embedding K.τ Y1.carrier N.carrier)
      (c : Language.Embedding K.τ N₀.carrier N.carrier),
      K.Mem N ∧ K.Strong m0 ∧ K.Strong m1 ∧
      (∀ y z, h0 y = k0 z → m0 y = c z) ∧ (∀ y z, h1 y = k1 z → m1 y = c z) := by
  intro hN₀ hY0 hY1 hN0' hN1' hh0 hk0 hh1 hk1 hc₀ hcY0 hcY1
  have hμ0 : ℵ₀ ≤ μ := hμ.1.le
  have hull : ∀ (Y N' : Model K.τ) (h : Language.Embedding K.τ Y.carrier N'.carrier)
      (k : Language.Embedding K.τ N₀.carrier N'.carrier), K.Mem N' → K.Strong h → K.Strong k →
      Model.card Y = μ →
      ∃ (S : Model K.τ) (s : Language.Embedding K.τ S.carrier N'.carrier)
        (h' : Language.Embedding K.τ Y.carrier S.carrier)
        (k' : Language.Embedding K.τ N₀.carrier S.carrier),
        K.Mem S ∧ K.Strong h' ∧ K.Strong k' ∧ Model.card S = μ ∧
        (∀ y, s (h' y) = h y) ∧ (∀ z, s (k' z) = k z) ∧ Function.Injective s := by
    intro Y N' h k hN' hh hk hcY
    have hle : μ ≤ Model.card N' := by
      rw [← hcY]; exact Cardinal.mk_le_of_injective h.injective
    have hA : #(Set.range h ∪ Set.range k : Set N'.carrier) ≤ μ := by
      refine (Cardinal.mk_union_le _ _).trans ?_
      have h1 : #(Set.range h) ≤ μ := hcY ▸ Cardinal.mk_range_le
      have h2 : #(Set.range k) ≤ μ := hc₀ ▸ Cardinal.mk_range_le
      calc #(Set.range h) + #(Set.range k) ≤ μ + μ := add_le_add h1 h2
        _ = μ := Cardinal.add_eq_self hμ0
    obtain ⟨S, s, hS, hs, hcS, hsA⟩ := exists_strong_hull_exact_card K μ hls hμ0 N' hN' hle _ hA
    have ih : ∀ y, ∃ x, s x = h y := fun y => hsA _ (Or.inl ⟨y, rfl⟩)
    have ik : ∀ z, ∃ x, s x = k z := fun z => hsA _ (Or.inr ⟨z, rfl⟩)
    exact ⟨S, s, factorEmbedding h s ih, factorEmbedding k s ik, hS,
      strongFactorEmbedding h s hh hs ih, strongFactorEmbedding k s hk hs ik, hcS,
      fun y => congrArg (fun e => e y) (factorEmbedding_comp h s ih),
      fun z => congrArg (fun e => e z) (factorEmbedding_comp k s ik), s.injective⟩
  obtain ⟨S0, s0, h0', k0', hS0, hh0', hk0', hcS0, hs0h, hs0k, hs0i⟩ :=
    hull Y0 N0' h0 k0 hN0' hh0 hk0 hcY0
  obtain ⟨S1, s1, h1', k1', hS1, hh1', hk1', hcS1, hs1h, hs1k, hs1i⟩ :=
    hull Y1 N1' h1 k1 hN1' hh1 hk1 hcY1
  obtain ⟨P, g0, g1, hP, hg0, hg1, -, hcomm⟩ := ClosedLevel.amalgamation hμ.closedLevel N₀ S0 S1
    k0' k1' hN₀ hS0 hS1 hk0' hk1' hc₀ hcS0 hcS1
  refine ⟨P, g0.comp h0', g1.comp h1', g0.comp k0', hP, K.strong_trans _ _ hh0' hg0,
    K.strong_trans _ _ hh1' hg1, fun y z hyz => ?_, fun y z hyz => ?_⟩
  · have : h0' y = k0' z := hs0i (by rw [hs0h, hs0k, hyz])
    simp only [Language.Embedding.comp_apply, this]
  · have : h1' y = k1' z := hs1i (by rw [hs1h, hs1k, hyz])
    simp only [Language.Embedding.comp_apply, this, hcomm]

end
end AEC
end

/-! ### From infra_11_10_tb_succ -/
section
/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:623-626
- step: the successor step: pass the level η by the child for b η.
- excerpt: aec.tex 4494 "Transport the two witness extensions along this isomorphism to form the children of V. Their marked tuples are fresh over V, and their diagrams with f have the two specified different values."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Successor step (aec.tex 4494): every stage has an arrow to a stage that has passed `η`. -/
theorem infra_11_10_tb_succ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β → Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool} [CategoricalInUnboundedlyMany K]
    (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) (hβ : #β < μ) (a : TbStage w f b) (η : J) :
    ∃ (a' : TbStage w f b) (kg : GeometricArrow K (Gb.G a.V) (Gb.G a'.V)),
      TbLe a a' kg ∧ η ∈ a'.done := by
  -- aec.tex 4494: the children of the node are the transported witness extensions; the
  -- branch goes to the child c = b η.
  classical
  by_cases hη : η ∈ a.done
  · exact ⟨a, GeometricArrow.idArrow _, infra_11_10_tb_le_refl a, hη⟩
  have hμinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hlen : #(ULift.{u} (Fin k) ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hμinf ((by simp : #(ULift.{u} (Fin k)) < ℵ₀).trans_le hμinf) hβ
  obtain ⟨V', sk, kg, extra', m', hsk, hkp, hkf, hpe', hm', hinj', hdg⟩ :=
    infra_11_10_tb_transport hD hls0 w f hβ a.sf a.hsf (b η)
  obtain ⟨gc, hgc⟩ := GeometricArrow.exists_comp K (Gb.G X) (Gb.G a.V) (Gb.G V') a.g kg
  have hgcp : gc.IsPointed (Gb.P X) (Gb.P V') := by
    intro t
    rw [hgc, Language.Embedding.comp_assoc, a.hg t, hkp t]
  obtain ⟨hst, hdis⟩ := infra_11_10_tb_fresh_stack a.g kg gc (fun t => (hgc t).symm) a.extra
    extra' a.hextra hpe'
  have hcast2 : ∀ {a0 b0 c0 : Finset (Fin n)} (H1 : a0 = b0) (H2 : b0 = c0)
      (y : ((Gb.G X).vertex a0).carrier),
      castCarrier (Y := Gb.G V') H2 (kg.onVertex b0 (castCarrier (Y := Gb.G a.V) H1
        (a.g.onVertex a0 y))) = castCarrier (H1.trans H2) (gc.onVertex a0 y) := by
    intro a0 b0 c0 H1 H2 y
    subst H1; subst H2
    rw [hgc]
    rfl
  have hface' : SchemeFacesAgree gc (SystemArrow.comp a.sf sk) (Gb.F X) (Gb.F V') := by
    intro v
    obtain ⟨h1, e1⟩ := a.hface v
    obtain ⟨h2, e2⟩ := hkf v
    refine ⟨h1.trans h2, fun x => ?_⟩
    show (Gb.F V').carrier v (sk.onVertex v (a.sf.onVertex v x)) = _
    rw [e2, e1]
    exact hcast2 h1 h2 _
  have sig : ∀ {s t : Finset (Fin n)} (x : ((Gb.G a.V).vertex s).carrier)
      (y : ((Gb.G a.V).vertex t).carrier),
      (⟨s, kg.onVertex s x⟩ : Σ r, ((Gb.G V').vertex r).carrier) = ⟨t, kg.onVertex t y⟩ →
      (⟨s, x⟩ : Σ r, ((Gb.G a.V).vertex r).carrier) = ⟨t, y⟩ := by
    intro s t x y h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    rw [(kg.onVertex s).injective (eq_of_heq h2)]
  have key : ∀ {s t : Finset (Fin n)} (hst : s = t) (x : ((Gb.G V').vertex s).carrier)
      (y : ((Gb.G V').vertex t).carrier) (hs : s ∈ L) (ht : t ∈ L),
      x ∈ extra' s hs → y ∈ kg.onVertex t '' a.extra t ht → HEq x y → False := by
    intro s t hst x y hs ht hx hy hxy
    subst hst
    have hxy' := eq_of_heq hxy
    subst hxy'
    exact Set.disjoint_left.1 (hdis s ht) hy hx
  let mm : ∀ p : J × ULift.{u} (Fin k), ((Gb.G V').vertex (labs p.2.down)).carrier :=
    fun p => if p.1 = η then m' p.2 else kg.onVertex _ (a.m p)
  refine ⟨{
      V := V'
      sf := SystemArrow.comp a.sf sk
      hsf := W.comp _ _ a.hsf hsk
      g := gc
      hg := hgcp
      hface := hface'
      extra := fun s hs => kg.onVertex s '' a.extra s hs ∪ extra' s hs
      hextra := hst
      done := insert η a.done
      m := mm
      hm_extra := ?_
      hm_inj := ?_
      hdiag := ?_ }, kg,
    ⟨sk, hsk, hkp, hkf, fun t => (hgc t).symm, rfl, Set.subset_insert _ _, ?_,
      fun s hs => Set.subset_union_left⟩, Set.mem_insert _ _⟩
  · rintro ⟨ι, i⟩ hp
    show (if ι = η then m' i else kg.onVertex _ (a.m (ι, i))) ∈
      kg.onVertex _ '' a.extra (labs i.down) (hlabs i.down) ∪ extra' (labs i.down) (hlabs i.down)
    by_cases h : ι = η
    · rw [ite_eq_left h]; exact Or.inr (hm' i)
    · rw [ite_eq_right h]
      exact Or.inl ⟨_, a.hm_extra (ι, i) ((Set.mem_insert_iff.1 hp).resolve_left h), rfl⟩
  · rintro ⟨ι, i⟩ ⟨κ, j⟩ hp hq hpq
    have hpq' : (⟨labs i.down, (if ι = η then m' i else kg.onVertex _ (a.m (ι, i)))⟩ :
        Σ t : Finset (Fin n), ((Gb.G V').vertex t).carrier) =
        ⟨labs j.down, (if κ = η then m' j else kg.onVertex _ (a.m (κ, j)))⟩ := hpq
    by_cases h1 : ι = η <;> by_cases h2 : κ = η
    · rw [ite_eq_left h1, ite_eq_left h2] at hpq'
      rw [h1, h2, hinj' hpq']
    · rw [ite_eq_left h1, ite_eq_right h2] at hpq'
      obtain ⟨hl, hv⟩ := Sigma.mk.inj_iff.mp hpq'
      exact (key hl _ _ (hlabs i.down) (hlabs j.down) (hm' i)
        ⟨_, a.hm_extra (κ, j) ((Set.mem_insert_iff.1 hq).resolve_left h2), rfl⟩ hv).elim
    · rw [ite_eq_right h1, ite_eq_left h2] at hpq'
      obtain ⟨hl, hv⟩ := Sigma.mk.inj_iff.mp hpq'
      exact (key hl.symm _ _ (hlabs j.down) (hlabs i.down) (hm' j)
        ⟨_, a.hm_extra (ι, i) ((Set.mem_insert_iff.1 hp).resolve_left h1), rfl⟩ hv.symm).elim
    · rw [ite_eq_right h1, ite_eq_right h2] at hpq'
      exact a.hm_inj (ι, i) (κ, j) ((Set.mem_insert_iff.1 hp).resolve_left h1)
        ((Set.mem_insert_iff.1 hq).resolve_left h2) (sig _ _ hpq')
  · intro ι hι c hc
    by_cases h : ι = η
    · have hm : (fun i => mm (ι, i)) = m' := by
        funext i
        show (if ι = η then m' i else kg.onVertex _ (a.m (ι, i))) = m' i
        rw [ite_eq_left h]
      have hc' : b η = c := by rw [← h]; exact hc
      show TbDiag w f c V' (SystemArrow.comp a.sf sk) (fun i => mm (ι, i))
      rw [hm, ← hc']
      exact hdg
    · have hι' := (Set.mem_insert_iff.1 hι).resolve_left h
      have hm : (fun i => mm (ι, i)) = fun i => kg.onVertex _ (a.m (ι, i)) := by
        funext i
        show (if ι = η then m' i else kg.onVertex _ (a.m (ι, i))) = _
        rw [ite_eq_right h]
      show TbDiag w f c V' (SystemArrow.comp a.sf sk) (fun i => mm (ι, i))
      rw [hm]
      have hd := a.hdiag ι hι' c hc
      have hpres := W.diagram_preserved a.V V' sk hsk
        (Sum.elim (fun i : ULift.{u} (Fin k) => (Gb.F a.V).toOccurrence
          (⟨labs i.down, hlabs i.down, a.m (ι, i)⟩ : Coordinate (Gb.G a.V)))
          (fun j => a.sf.mapOcc (f j))) hlen hlen
      have heq : (fun t => (⟨(Sum.elim (fun i : ULift.{u} (Fin k) => (Gb.F a.V).toOccurrence
          (⟨labs i.down, hlabs i.down, a.m (ι, i)⟩ : Coordinate (Gb.G a.V)))
          (fun j => a.sf.mapOcc (f j)) t).1, sk.onVertex _ (Sum.elim
          (fun i : ULift.{u} (Fin k) => (Gb.F a.V).toOccurrence
          (⟨labs i.down, hlabs i.down, a.m (ι, i)⟩ : Coordinate (Gb.G a.V)))
          (fun j => a.sf.mapOcc (f j)) t).2⟩ : Occurrence K S (W.asSystem hμ V'))) =
          Sum.elim (fun i : ULift.{u} (Fin k) => (Gb.F V').toOccurrence
            (⟨labs i.down, hlabs i.down, kg.onVertex _ (a.m (ι, i))⟩ : Coordinate (Gb.G V')))
            (fun j => (SystemArrow.comp a.sf sk).mapOcc (f j)) := by
        funext t
        rcases t with i | j
        · exact infra_11_11_occ_map (Gb.F a.V) (Gb.F V') sk (fun t => kg.onVertex t) hkf
            ⟨labs i.down, hlabs i.down, a.m (ι, i)⟩
        · rfl
      rw [heq] at hpres
      exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hpres) hd
  · intro p hp
    have hne : p.1 ≠ η := fun h => hη (h ▸ hp)
    show kg.onVertex _ (a.m p) = (if p.1 = η then m' p.2 else kg.onVertex _ (a.m p))
    rw [ite_eq_right hne]

end
end AEC
end

/-! ### From infra_11_10_zero_ktype -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes
- source: source/openai-tex/build/sections/11-geometric-systems.tex:599-600
- step: At zero axes this is the base-change calculation of Proposition 10.7.
- excerpt: Proof. At zero axes this is the base-change calculation of Proposition 10.7. Types in the pointed scheme over a whole pointed base are the underlying K-types: an amalgam or type identification over that base already fixes the point. All objects at the level have full P-rank by Corollary 10.10.
- reading: on zero axes a jointly fresh tuple is a list of distinct new basis elements of the
  root over `P(X_∅)`; it is independent over the whole pointed base `X_∅`, so by Proposition 10.7
  (at its sufficiently closed levels) it is a product of copies of `p^{X_∅}`; products over the
  base have one K-type. This stub states the K-type conclusion: a K-amalgam of the two roots over
  `X_∅` identifying the tuples.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal



end
end AEC
end

/-! ### From infra_11_10_tb_branch -/
section
/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:620-643
- step: the whole branch: transfinite recursion over the levels, from the root through successor and limit steps.
- excerpt: aec.tex 4494 "Build a tree of extensions of X at level µ. ... At limit nodes take unions along the branch."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
  {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
  {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
  {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs}
  {β : Type u} {f : β → Occurrence K S (W.asSystem hμ X)} {J : Type u} {b : J → Bool}

/-- An arrow between stages of a branch, tagged with its end stages; none is the identity
(bookkeeping for the recursion of infra_11_10_tb_branch, aec.tex 4494). -/
abbrev TbTagged (w : TbWitness Gb hμ X labs hlabs) (f : β → Occurrence K S (W.asSystem hμ X))
    (b : J → Bool) : Type _ :=
  Option (Σ p : TbStage w f b × TbStage w f b, GeometricArrow K (Gb.G p.1.V) (Gb.G p.2.V))

open Classical in
/-- Composition of tagged arrows (meaningful on composable pairs). -/
noncomputable def TbTagged.comp : TbTagged w f b → TbTagged w f b → TbTagged w f b
  | none, y => y
  | some x, none => some x
  | some ⟨(a, a'), g1⟩, some ⟨(c, c'), g2⟩ =>
    if h : a' = c then some ⟨(a, c'), g1.compArrow
      (cast (congrArg (fun z : TbStage w f b => GeometricArrow K (Gb.G z.V) (Gb.G c'.V)) h.symm)
        g2)⟩
    else none

/-- A tagged arrow is an arrow of the branch from s to t. -/
def TbTagged.Arr (s t : TbStage w f b) : TbTagged w f b → Prop
  | none => s = t
  | some ⟨(a, a'), g⟩ => a = s ∧ a' = t ∧ TbLe a a' g

/-- The geometric arrow of a tagged arrow from s to t. -/
noncomputable def TbTagged.toArr (s t : TbStage w f b) :
    (m : TbTagged w f b) → TbTagged.Arr s t m → GeometricArrow K (Gb.G s.V) (Gb.G t.V)
  | none, h => cast (congrArg (fun z : TbStage w f b => GeometricArrow K (Gb.G s.V) (Gb.G z.V)) h)
      (GeometricArrow.idArrow _)
  | some ⟨(a, a'), g⟩, h => cast (by rw [h.1, h.2.1]) g


/-- The branch `b` (aec.tex 4494): a stage that has passed every level, for a well-ordered set
of fewer than `μ` levels. -/
theorem infra_11_10_tb_branch {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β → Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool} [CategoricalInUnboundedlyMany K]
    (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) (hβ : #β < μ)
    [LinearOrder J] [WellFoundedLT J] (hJ : #J < μ) :
    ∃ a : TbStage w f b, a.done = Set.univ := by
  -- aec.tex 4494: "Build a tree of extensions of X at level µ. ... At limit nodes take unions
  -- along the branch." A coherent chain over WithTop J by well-founded recursion
  -- (infra_11_10_tb_engine): the root is tb_base, a successor passes the level by tb_succ, a
  -- limit is the union tb_limit.
  classical
  have hμinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hGAext : ∀ {A B : W.Object μ hμ} (x y : GeometricArrow K (Gb.G A) (Gb.G B)),
      (∀ t, x.onVertex t = y.onVertex t) → x = y := by
    intro A B x y h
    obtain ⟨o1, _, _, _, _⟩ := x
    obtain ⟨o2, _, _, _, _⟩ := y
    have : o1 = o2 := funext h
    subst this
    rfl
  have hcassoc : ∀ {A B C E : W.Object μ hμ} (x : GeometricArrow K (Gb.G A) (Gb.G B))
      (y : GeometricArrow K (Gb.G B) (Gb.G C)) (z : GeometricArrow K (Gb.G C) (Gb.G E)),
      (x.compArrow y).compArrow z = x.compArrow (y.compArrow z) := by
    intro A B C E x y z
    apply hGAext
    intro t
    simp only [GeometricArrow.compArrow_onVertex]
    rfl
  have hcompE : ∀ (s t u : TbStage w f b) (g1 : GeometricArrow K (Gb.G s.V) (Gb.G t.V))
      (g2 : GeometricArrow K (Gb.G t.V) (Gb.G u.V)),
      TbTagged.comp (some ⟨(s, t), g1⟩) (some ⟨(t, u), g2⟩) = some ⟨(s, u), g1.compArrow g2⟩ := by
    intro s t u g1 g2
    simp [TbTagged.comp]
  have hle1 : ∀ s t (m : TbTagged w f b) (h : TbTagged.Arr s t m),
      TbLe s t (TbTagged.toArr s t m h) := by
    intro s t m h
    rcases m with _ | ⟨⟨a, a'⟩, g⟩
    · obtain rfl : s = t := h
      exact infra_11_10_tb_le_refl s
    · obtain ⟨rfl, rfl, hg⟩ := h
      exact hg
  have htoCongr : ∀ s t (m m' : TbTagged w f b) (e : m = m') (h : TbTagged.Arr s t m),
      TbTagged.toArr s t m h = TbTagged.toArr s t m' (e ▸ h) := by
    intro s t m m' e h
    subst e
    rfl
  have hcomp : ∀ (s t u : TbStage w f b) (fm gm : TbTagged w f b) (hf : TbTagged.Arr s t fm)
      (hg : TbTagged.Arr t u gm) (hfg : TbTagged.Arr s u (TbTagged.comp fm gm)) tt x,
      (TbTagged.toArr s u _ hfg).onVertex tt x =
        (TbTagged.toArr t u gm hg).onVertex tt ((TbTagged.toArr s t fm hf).onVertex tt x) := by
    intro s t u fm gm hf hg hfg tt x
    rcases fm with _ | ⟨⟨a, a'⟩, g1⟩ <;> rcases gm with _ | ⟨⟨c, c'⟩, g2⟩
    · obtain rfl : s = t := hf
      obtain rfl : s = u := hg
      rfl
    · obtain rfl : s = t := hf
      obtain ⟨rfl, rfl, -⟩ := hg
      rfl
    · obtain ⟨rfl, rfl, -⟩ := hf
      obtain rfl : _ = u := hg
      rfl
    · obtain ⟨rfl, rfl, -⟩ := hf
      obtain ⟨rfl, rfl, -⟩ := hg
      rw [htoCongr _ _ _ _ (hcompE _ _ _ g1 g2) hfg]
      show (g1.compArrow g2).onVertex tt x = g2.onVertex tt (g1.onVertex tt x)
      rw [GeometricArrow.compArrow_onVertex]
      rfl
  have hArrComp : ∀ {s t u : TbStage w f b} {fm gm : TbTagged w f b}, TbTagged.Arr s t fm →
      TbTagged.Arr t u gm → TbTagged.Arr s u (TbTagged.comp fm gm) := by
    intro s t u fm gm hf hg
    rcases fm with _ | ⟨⟨a, a'⟩, g1⟩ <;> rcases gm with _ | ⟨⟨c, c'⟩, g2⟩
    · obtain rfl : s = t := hf
      exact hg
    · obtain rfl : s = t := hf
      exact hg
    · obtain ⟨rfl, rfl, h1⟩ := hf
      obtain rfl : _ = u := hg
      exact ⟨rfl, rfl, h1⟩
    · obtain ⟨rfl, rfl, h1⟩ := hf
      obtain ⟨rfl, rfl, h2⟩ := hg
      rw [hcompE]
      exact ⟨rfl, rfl, infra_11_10_tb_le_trans h1 h2⟩
  have hidr : ∀ fm : TbTagged w f b, TbTagged.comp fm none = fm := by
    intro fm
    rcases fm with _ | ⟨⟨a, a'⟩, g1⟩ <;> rfl
  have hassoc : ∀ {s t u v : TbStage w f b} {fm gm hm : TbTagged w f b}, TbTagged.Arr s t fm →
      TbTagged.Arr t u gm → TbTagged.Arr u v hm →
      TbTagged.comp (TbTagged.comp fm gm) hm = TbTagged.comp fm (TbTagged.comp gm hm) := by
    intro s t u v fm gm hm hf hg hh
    rcases fm with _ | ⟨⟨a, a'⟩, g1⟩ <;> rcases gm with _ | ⟨⟨c, c'⟩, g2⟩ <;>
      rcases hm with _ | ⟨⟨d, d'⟩, g3⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rw [hidr, hidr]
    · obtain ⟨rfl, rfl, -⟩ := hf
      obtain ⟨rfl, rfl, -⟩ := hg
      obtain ⟨rfl, rfl, -⟩ := hh
      rw [hcompE, hcompE, hcompE, hcompE, hcassoc]
  have hcompSome : ∀ (s t u : TbStage w f b) (fm : TbTagged w f b) (hf : TbTagged.Arr s t fm)
      (G1 : GeometricArrow K (Gb.G t.V) (Gb.G u.V)) (G0 : GeometricArrow K (Gb.G s.V) (Gb.G u.V)),
      (∀ tt x, G1.onVertex tt ((TbTagged.toArr s t fm hf).onVertex tt x) = G0.onVertex tt x) →
      TbTagged.comp fm (some ⟨(t, u), G1⟩ : TbTagged w f b) =
        (some ⟨(s, u), G0⟩ : TbTagged w f b) := by
    intro s t u fm hf G1 G0
    rcases fm with _ | ⟨⟨a, a'⟩, g1⟩
    · obtain rfl : s = t := hf
      intro H
      show (some ⟨(s, u), G1⟩ : TbTagged w f b) = some ⟨(s, u), G0⟩
      rw [hGAext G1 G0 (fun tt => by ext x; exact H tt x)]
    · obtain ⟨rfl, rfl, -⟩ := hf
      intro H
      rw [hcompE, hGAext (g1.compArrow G1) G0 (fun tt => by
        ext x; rw [GeometricArrow.compArrow_onVertex]; exact H tt x)]
  have hdone : ∀ s t (m : TbTagged w f b), TbTagged.Arr s t m → s.done ⊆ t.done := by
    intro s t m h
    obtain ⟨_, _, _, _, _, _, h6, _⟩ := hle1 s t m h
    exact h6
  have hIio : ∀ k : WithTop J, #(Set.Iio k) < μ := by
    intro k
    refine (mk_set_le _).trans_lt ?_
    show #(Option J) < μ
    rw [mk_option]
    exact add_lt_of_lt hμinf hJ (one_lt_aleph0.trans_le hμinf)
  have hsucc : ∀ (s : TbStage w f b) (η : J), ∃ (a' : TbStage w f b)
      (kg : GeometricArrow K (Gb.G s.V) (Gb.G a'.V)), TbLe s a' kg ∧ η ∈ a'.done :=
    fun s η => infra_11_10_tb_succ hD hls0 hβ s η
  have hbase := infra_11_10_tb_base w f b hls0
  let s0 : TbStage w f b := hbase.choose
  let sop : WithTop J → TbStage w f b → TbStage w f b × TbTagged w f b := fun β s =>
    if h : β = ⊤ then (s, none) else ((hsucc s (β.untop h)).choose,
      some ⟨(s, (hsucc s (β.untop h)).choose), (hsucc s (β.untop h)).choose_spec.choose⟩)
  let lop : (k : WithTop J) → (Set.Iio k → TbStage w f b) →
      (Set.Iio k → Set.Iio k → TbTagged w f b) → TbStage w f b × (Set.Iio k → TbTagged w f b) :=
    fun k cf mf => if h : ∃ (a : TbStage w f b) (Gs : Set.Iio k → TbTagged w f b),
        (∀ j, TbTagged.Arr (cf j) a (Gs j)) ∧
          ∀ i j, i ≤ j → TbTagged.comp (mf i j) (Gs j) = Gs i
      then (h.choose, h.choose_spec.choose) else (s0, fun _ => none)
  have hsop : ∀ β s, TbTagged.Arr s (sop β s).1 (sop β s).2 := by
    intro β s
    by_cases h : β = ⊤
    · rw [show sop β s = (s, none) from dite_eq_left h]
      exact (rfl : s = s)
    · rw [show sop β s = ((hsucc s (β.untop h)).choose,
          some ⟨(s, (hsucc s (β.untop h)).choose), (hsucc s (β.untop h)).choose_spec.choose⟩)
          from dite_eq_right h]
      exact ⟨rfl, rfl, (hsucc s (β.untop h)).choose_spec.choose_spec.1⟩
  have hlop : ∀ (k : WithTop J), ¬ IsMin k → (¬ ∃ β, β ⋖ k) →
      ∀ (cf : Set.Iio k → TbStage w f b) (mf : Set.Iio k → Set.Iio k → TbTagged w f b),
      (∀ i j, i ≤ j → TbTagged.Arr (cf i) (cf j) (mf i j)) → (∀ i, mf i i = none) →
      (∀ i j l, i ≤ j → j ≤ l → mf i l = TbTagged.comp (mf i j) (mf j l)) →
      (∀ j, TbTagged.Arr (cf j) (lop k cf mf).1 ((lop k cf mf).2 j)) ∧
      (∀ i j, i ≤ j → TbTagged.comp (mf i j) ((lop k cf mf).2 j) = (lop k cf mf).2 i) := by
    intro k hmin hs cf mf hA' hid hC'
    obtain ⟨j0, hj0⟩ := not_isMin_iff.1 hmin
    haveI : Nonempty (Set.Iio k) := ⟨⟨j0, hj0⟩⟩
    have hQ : ∃ (a : TbStage w f b) (Gs : Set.Iio k → TbTagged w f b),
        (∀ j, TbTagged.Arr (cf j) a (Gs j)) ∧
          ∀ i j, i ≤ j → TbTagged.comp (mf i j) (Gs j) = Gs i := by
      obtain ⟨a, G, hleG, hcohG⟩ := infra_11_10_tb_limit hD hls0 hβ (hIio k) cf
        (fun i j h => TbTagged.toArr _ _ (mf i j) (hA' i j h)) (fun i j h => hle1 _ _ _ _)
        (fun i j l hij hjl t => by
          ext x
          rw [htoCongr _ _ _ _ (hC' i j l hij hjl) (hA' i l (hij.trans hjl))]
          exact hcomp _ _ _ _ _ (hA' i j hij) (hA' j l hjl) _ t x)
      exact ⟨a, fun j => some ⟨(cf j, a), G j⟩, fun j => ⟨rfl, rfl, hleG j⟩,
        fun i j hij => hcompSome _ _ _ _ (hA' i j hij) (G j) (G i)
          (fun tt x => DFunLike.congr_fun (hcohG i j hij tt) x)⟩
    rw [show lop k cf mf = (hQ.choose, hQ.choose_spec.choose) from dite_eq_left hQ]
    exact hQ.choose_spec.choose_spec
  obtain ⟨hA, -, -⟩ := infra_11_10_tb_engine (ι := WithTop J) s0 none TbTagged.comp sop lop
    TbTagged.Arr (fun s => (rfl : s = s)) hArrComp hidr hassoc hsop hlop
  have key : ∀ k : WithTop J, ∀ η : J, (η : WithTop J) < k →
      η ∈ (infra_78_engineObj s0 none TbTagged.comp sop lop k).done := by
    intro k
    induction k using WellFoundedLT.induction with
    | _ k IH =>
    intro η hη
    by_cases hc : ∃ j, (η : WithTop J) < j ∧ j < k
    · obtain ⟨j, h1, h2⟩ := hc
      exact hdone _ _ _ (hA j k h2.le) (IH j h2 η h1)
    · have hcov : (η : WithTop J) ⋖ k := ⟨hη, fun j h1 h2 => hc ⟨j, h1, h2⟩⟩
      obtain ⟨hck, -⟩ := infra_78_engine_succ_eq s0 none TbTagged.comp sop lop hcov
      rw [hck]
      have hne : (η : WithTop J) ≠ ⊤ := WithTop.coe_ne_top
      rw [show sop (η : WithTop J) (infra_78_engineObj s0 none TbTagged.comp sop lop η) =
          ((hsucc _ ((η : WithTop J).untop hne)).choose,
            some ⟨(_, (hsucc _ ((η : WithTop J).untop hne)).choose),
              (hsucc _ ((η : WithTop J).untop hne)).choose_spec.choose⟩) from dite_eq_right hne]
      have := (hsucc (infra_78_engineObj s0 none TbTagged.comp sop lop η)
        ((η : WithTop J).untop hne)).choose_spec.choose_spec.2
      rwa [WithTop.untop_coe] at this
  exact ⟨infra_78_engineObj s0 none TbTagged.comp sop lop ⊤,
    Set.eq_univ_of_forall fun η => key ⊤ η (WithTop.coe_lt_top η)⟩

end
end AEC
end

/-! ### From infra_11_10_zero -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:598-604
- step: At zero axes this is the base-change calculation of Proposition 10.7.
- excerpt: Proof. At zero axes this is the base-change calculation of Proposition 10.7. Types in the pointed scheme over a whole pointed base are the underlying K-types: an amalgam or type identification over that base already fixes the point. All objects at the level have full P-rank by Corollary 10.10.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Zero axes. The levels are the sufficiently closed levels of Proposition 10.7 (aec.tex 4074),
which contain strong limits cofinally; `D` is the minimal data of Proposition 10.2 (λ₀
sufficiently closed, `LS(K) ≤ λ₀`), as the base change of 10.7 requires. -/
theorem infra_11_10_zero (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass {μ : Cardinal.{u} | μ.IsStrongLimit} T ∧
      ∀ μ ∈ T, GLCategoricalAt D n L μ →
        n = 0 → FreshUniqueness K D (n := n) (L := L) μ := by
  have infra_11_10_zero_ktype (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
      {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
      ∃ T : Set Cardinal.{u}, EligibleSubclass {μ : Cardinal.{u} | μ.IsStrongLimit} T ∧
        (∀ μ ∈ T, D.lam0 < μ) ∧
        ∀ μ ∈ T, n = 0 →
        ∀ (X Y0 Y1 : GeometricSystem K n L) (PX : X.IsPointed D) (P0 : Y0.IsPointed D)
          (P1 : Y1.IsPointed D),
          X.UniformAt μ → Y0.UniformAt μ → Y1.UniformAt μ →
          ∀ (f0 : GeometricArrow K X Y0) (f1 : GeometricArrow K X Y1),
            f0.IsPointed PX P0 → f1.IsPointed PX P1 →
            ∀ (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
              (b0 : ∀ i, (Y0.vertex (labs i)).carrier)
              (b1 : ∀ i, (Y1.vertex (labs i)).carrier),
              JointlyFreshIndexed f0 labs hlabs b0 →
              JointlyFreshIndexed f1 labs hlabs b1 →
              ∃ (N : Model K.τ) (h0 : ∀ t, Language.Embedding K.τ (Y0.vertex t).carrier N.carrier)
                (h1 : ∀ t, Language.Embedding K.τ (Y1.vertex t).carrier N.carrier),
                K.Mem N ∧ (∀ t, K.Strong (h0 t)) ∧ (∀ t, K.Strong (h1 t)) ∧
                (∀ t, (h0 t).comp (f0.onVertex t) = (h1 t).comp (f1.onVertex t)) ∧
                ∀ i, h0 (labs i) (b0 i) = h1 (labs i) (b1 i) := by
    classical
    obtain ⟨lam3, hl03, hrc⟩ := infra_11_10_zero_card K D hD hD0 hls0
    let T := eligibleTail {μ | LamClosedLevel K μ} (Order.succ lam3)
    have hT := (lamClosedLevel_eligible K).tail (Order.succ lam3)
    refine ⟨T, ⟨fun μ hμ => hμ.1.mem_eligible.1.working.strongLimit, hT.2⟩, ?_, ?_⟩
    · rintro μ ⟨-, hμ⟩
      exact hl03.trans (Order.succ_le_iff.mp hμ)
    rintro μ ⟨hμ, hΛμ⟩ rfl X Y0 Y1 PX P0 P1 hX hY0 hY1 f0 f1 hf0 hf1 k labs hlabs b0 b1 hfr0 hfr1
    have hl3 : lam3 < μ := Order.succ_le_iff.mp hΛμ
    have hlμ : D.lam0 < μ := hl03.trans hl3
    have hcX := hrc μ hl3 X PX hX rfl ∅
    have hc0 := hrc μ hl3 Y0 P0 hY0 rfl ∅
    have hc1 := hrc μ hl3 Y1 P1 hY1 rfl ∅
    let B0 : PointedModel K D := ⟨X.vertex ∅, PX.copy ∅, PX.copy_strong ∅, PX.copy_delta ∅⟩
    obtain ⟨N₀, g₀, ys, hN₀, hg₀, hN₀c, hlen, hyr, hyp⟩ :=
      infra_10_7_known_product_at K D hD hD0 μ hμ hlμ k B0 (X.inK ∅) hcX
    have hsub : ∀ t : Finset (Fin 0), t ⊆ ∅ := fun t z _ => z.elim0
    have side : ∀ (Y : GeometricSystem K 0 L) (PY : Y.IsPointed D) (f : GeometricArrow K X Y),
        f.IsPointed PX PY → Model.card (Y.vertex ∅) = μ →
        ∀ b : ∀ i, (Y.vertex (labs i)).carrier, JointlyFreshIndexed f labs hlabs b →
        ∃ (N' : Model K.τ) (h : Language.Embedding K.τ (Y.vertex ∅).carrier N'.carrier)
          (h₀ : Language.Embedding K.τ N₀.carrier N'.carrier),
          K.Mem N' ∧ K.Strong h ∧ K.Strong h₀ ∧
          (∀ x, h (f.onVertex ∅ x) = h₀ (g₀ x)) ∧
          ∀ i : Fin k, h (Y.le (hsub (labs i)) (b i)) =
            h₀ (ys.get ⟨i, i.isLt.trans_eq hlen.symm⟩) := by
      intro Y PY f hf hcY b hfr
      obtain ⟨hpts, hind⟩ := infra_11_10_zk_fresh_indep K D hD hls0 X Y PX PY f hf k labs hlabs b hfr
      have hgc : (f.onVertex ∅).comp B0.copy = PY.copy ∅ := hf ∅
      let xs := List.ofFn (fun i => Y.le (hsub (labs i)) (b i))
      obtain ⟨N', h, h₀, hN', hh, hh₀, hcomm, hmap⟩ :=
        infra_10_7_same_type_at K D hD hD0 hls0 μ hμ.closedLevel hlμ B0 (Y.vertex ∅)
          (f.onVertex ∅) hcX (X.inK ∅) (Y.inK ∅) (f.onVertex_strong ∅)
          (hcY.trans hcX.symm) xs (by rw [hgc]; exact hpts)
          (fun F hF => by rw [hgc]; exact hind F hF)
          N₀ g₀ ys hN₀ hg₀ (hN₀c.trans hcX.symm) (by simp [xs, hlen]) hyr hyp
      refine ⟨N', h, h₀, hN', hh, hh₀, hcomm, fun i => ?_⟩
      have h2 := congrArg (fun l => l[(i : ℕ)]?) hmap
      have hi : (i : ℕ) < ys.length := i.isLt.trans_eq hlen.symm
      simp only [xs, List.getElem?_map, List.getElem?_ofFn, List.getElem?_eq_getElem hi] at h2
      simpa [List.get_eq_getElem, eq_comm] using h2
    obtain ⟨N0', h0, h00, hN0', hh0, hh00, hx0, hb0⟩ := side Y0 P0 f0 hf0 hc0 b0 hfr0
    obtain ⟨N1', h1, h01, hN1', hh1, hh01, hx1, hb1⟩ := side Y1 P1 f1 hf1 hc1 b1 hfr1
    obtain ⟨N, m0, m1, c, hN, hm0, hm1, hg0, hg1⟩ := infra_11_10_zk_glue K μ hμ
      (hls0.trans hlμ.le) N₀ (Y0.vertex ∅) (Y1.vertex ∅) N0' N1' h0 h00 h1 h01 hN₀
      (Y0.inK ∅) (Y1.inK ∅) hN0' hN1' hh0 hh00 hh1 hh01 hN₀c hc0 hc1
    refine ⟨N, fun t => m0.comp (Y0.le (hsub t)), fun t => m1.comp (Y1.le (hsub t)), hN,
      fun t => K.strong_trans _ _ (Y0.le_strong _) hm0,
      fun t => K.strong_trans _ _ (Y1.le_strong _) hm1, fun t => ?_, fun i => ?_⟩
    · ext x
      have e0 := congrArg (fun e => e x) (f0.comm (hsub t))
      have e1 := congrArg (fun e => e x) (f1.comm (hsub t))
      simp only [Language.Embedding.comp_apply] at e0 e1 ⊢
      rw [← e0, ← e1, hg0 _ _ (hx0 _), hg1 _ _ (hx1 _)]
    · simp only [Language.Embedding.comp_apply]
      rw [hg0 _ _ (hb0 i), hg1 _ _ (hb1 i)]
  obtain ⟨T, hT, hTlam, hk⟩ := infra_11_10_zero_ktype K D hD hD0 hls0 hL
  -- aec.tex 4316 "All model sizes exceed the threshold of Corollary 10.10"
  obtain ⟨lam, hlam0, hsize⟩ := infra_11_10_zero_card K D hD hD0 hls0
  refine ⟨eligibleTail T (Order.succ lam), hT.tail _, fun μ hμ' hcat hn => ?_⟩
  obtain ⟨hμ, hlamμ'⟩ := hμ'
  have hlamμ : lam < μ := Order.succ_le_iff.mp hlamμ'
  intro X Y0 Y1 PX P0 P1 hX hY0 hY1 f0 f1 hf0 hf1 k labs hlabs b0 b1 hfr0 hfr1
  obtain ⟨N, h0, h1, hN, hh0, hh1, hcomm, hb⟩ :=
    hk μ hμ hn X Y0 Y1 PX P0 P1 hX hY0 hY1 f0 f1 hf0 hf1 k labs hlabs b0 b1 hfr0 hfr1
  -- every vertex carries a piece of size `μ > λ₀` (uniform level; zero axes: one vertex)
  have hcard : ∀ (Y : GeometricSystem K n L), Y.UniformAt μ →
      ∀ t, D.lam0 ≤ Model.card (Y.vertex t) := by
    intro Y hY t
    subst hn
    obtain rfl : t = ∅ := Subsingleton.elim _ _
    have hpc := Y.piece_card ∅ hL.empty_mem
    rw [hY.2 ∅ hL.empty_mem] at hpc
    exact (hTlam μ hμ).le.trans (hpc ▸ Cardinal.mk_set_le _)
  -- the K-amalgam is cut down to the level (aec.tex 4316, 4486)
  obtain ⟨N', h0', h1', hN', hh0', hh1', hcomm', hb', hcN'⟩ :=
    infra_11_10_zero_shrink K X Y0 Y1 f0 f1 labs b0 b1 (hls0.trans (hTlam μ hμ).le)
      (fun t => (hsize μ hlamμ Y0 P0 hY0 hn t).le) (fun t => (hsize μ hlamμ Y1 P1 hY1 hn t).le)
      N h0 h1 hN hh0 hh1 hcomm hb
  exact infra_11_10_zero_lift K D hD hls0 hL hn X Y0 Y1 PX P0 P1 f0 f1 hf0 hf1
    (hcard Y0 hY0) (hcard Y1 hY1) hY0 labs b0 b1 N' h0' h1' hN' hh0' hh1' hcomm' hb' hcN'
end
end AEC
end

/-! ### From infra_11_10_tb_build -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:620-643
- step: the tree of extensions of X at level µ and its rich leaves.
- excerpt: aec.tex 4494 "Build a tree of extensions of X at level µ. At a node V, the arrow from X preserves the diagram of f. Bounded-tuple homogeneity therefore supplies an isomorphism X ≃ V fixing f. Transport the two witness extensions along this isomorphism to form the children of V. Their marked tuples are fresh over V, and their diagrams with f have the two specified different values. At limit nodes take unions along the branch. Extend chosen basis pieces at every step. Hence along every branch all marked coordinates, at their respective labels, lie in complementary pieces over the initial X. The total size along a branch is µ, so all unions are allowed. Notice that the return isomorphism fixing f uses diagram homogeneity, not categoricity alone."; 4496 "At every leaf make a further rich extension by Proposition 11.6, so that the root has complementary rank µ over the original X_∅."
- note: INTERPRETATION (Dec 14): the conclusion is per branch `b : treeLevels sc → Bool`, with no coherence between branches, so the proof builds, for each `b` separately, a chain of length ε along `b` (one branch of the paper's tree) and reads its leaf; the shared prefixes of the tree are not used, and the statement is unchanged. The proof is the assembly of `infra_11_10_tb_branch` (stages `infra_11_10_tb_stage`) and `infra_11_10_tb_leaf_rich`. Earlier note, interpretation, not a repair (Dec 8): a branch is a choice `b : treeLevels sc → Bool` of child at every level; its leaf `V b` comes with the composite arrow from `X` (scheme `sfV b`, geometric `gV b`). The marked tuple of level `η` is `mV b (η, ·)`; together with the image of `f` it has the diagram of `(b^{b η}, f)` (preserved along the arrows from the child at level `η` to the leaf).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Tree of extensions and its rich leaves (aec.tex 4494-4496). -/
theorem infra_11_10_tb_build (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (hn : n ≠ 0) (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hSL : μ.IsStrongLimit) (hext : ClassifyExtend D n L μ)
    (hamal0 : ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ)
    (hrich : RichExtensionsAt D n L μ)
    (X Y0 Y1 : W.Object μ hμ)
    (sf0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y0))
    (hf0 : W.permitted (X := X) (Y := Y0) sf0)
    (sf1 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y1))
    (hf1 : W.permitted (X := X) (Y := Y1) sf1)
    (g0 : GeometricArrow K (Gb.G X) (Gb.G Y0)) (g1 : GeometricArrow K (Gb.G X) (Gb.G Y1))
    (hp0 : g0.IsPointed (Gb.P X) (Gb.P Y0)) (hp1 : g1.IsPointed (Gb.P X) (Gb.P Y1))
    (hface0 : SchemeFacesAgree g0 sf0 (Gb.F X) (Gb.F Y0))
    (hface1 : SchemeFacesAgree g1 sf1 (Gb.F X) (Gb.F Y1))
    {k : ℕ} (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b0 : ∀ i, ((Gb.G Y0).vertex (labs i)).carrier)
    (b1 : ∀ i, ((Gb.G Y1).vertex (labs i)).carrier)
    (hfr0 : JointlyFreshIndexed g0 labs hlabs b0)
    (hfr1 : JointlyFreshIndexed g1 labs hlabs b1)
    {β : Type u} (f : β → Occurrence K S (W.asSystem hμ X))
    (sc : TreeScale μ) (hβ : #β ≤ sc.σ) :
    ∃ (V : (treeLevels sc → Bool) → W.Object μ hμ)
      (sfV : ∀ b, SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ (V b)))
      (gV : ∀ b, GeometricArrow K (Gb.G X) (Gb.G (V b)))
      (mV : ∀ b (p : treeLevels sc × ULift.{u} (Fin k)),
        ((Gb.G (V b)).vertex (labs p.2.down)).carrier),
      ∀ b, W.permitted (X := X) (Y := V b) (sfV b) ∧ (gV b).IsPointed (Gb.P X) (Gb.P (V b)) ∧
        (gV b).RootRich μ ∧
        JointlyFreshIndexed (gV b) (fun p : treeLevels sc × ULift.{u} (Fin k) => labs p.2.down)
          (fun p => hlabs p.2.down) (mV b) ∧
        ∀ η, (b η = false → W.DiagramEq (X := V b) (Y := Y0)
            (Sum.elim (fun i => (Gb.F (V b)).toOccurrence
              (⟨labs i.down, hlabs i.down, mV b (η, i)⟩ : Coordinate (Gb.G (V b))))
              (fun j => (sfV b).mapOcc (f j)))
            (typeJoint (p := asTuple sf0 hf0 (freshOcc Gb Y0 labs hlabs b0)) f)) ∧
          (b η = true → W.DiagramEq (X := V b) (Y := Y1)
            (Sum.elim (fun i => (Gb.F (V b)).toOccurrence
              (⟨labs i.down, hlabs i.down, mV b (η, i)⟩ : Coordinate (Gb.G (V b))))
              (fun j => (sfV b).mapOcc (f j)))
            (typeJoint (p := asTuple sf1 hf1 (freshOcc Gb Y1 labs hlabs b1)) f)) := by
  -- Assembly (aec.tex 4494-4496). INTERPRETATION (Dec 14): the conclusion is per branch `b`, with
  -- no coherence between branches, so each branch is built on its own (`infra_11_10_tb_branch`)
  -- and its end is made rich (`infra_11_10_tb_leaf_rich`). The levels `treeLevels sc` are
  -- well-ordered by an equivalence with `(#(treeLevels sc)).ord.ToType`; there are `ε ≤ χ < μ` of them.
  classical
  have hσχ : sc.σ ≤ sc.χ := (cantor _).le.trans
    ((power_le_power_right (((by simp) : (2 : Cardinal.{u}) ≤ ℵ₀).trans sc.chi_inf)).trans_eq
      sc.chi_pow)
  have hβμ : #β < μ := (hβ.trans hσχ).trans_lt sc.chi_lt
  have hJ : #(treeLevels sc) < μ := by
    rw [Cardinal.mk_out]
    exact sc.eps_le.trans_lt sc.chi_lt
  let w : TbWitness Gb hμ X labs hlabs :=
    { Y := fun c => match c with | false => Y0 | true => Y1
      sf := fun c => match c with | false => sf0 | true => sf1
      hf := fun c => match c with | false => hf0 | true => hf1
      g := fun c => match c with | false => g0 | true => g1
      hp := fun c => match c with | false => hp0 | true => hp1
      hface := fun c => match c with | false => hface0 | true => hface1
      m := fun c => match c with | false => b0 | true => b1
      hfr := fun c => match c with | false => hfr0 | true => hfr1 }
  obtain ⟨e⟩ : Nonempty (treeLevels sc ≃ (#(treeLevels sc)).ord.ToType) :=
    Cardinal.eq.1 (Cardinal.mk_ord_toType _).symm
  have hJ' : #((#(treeLevels sc)).ord.ToType) < μ := by rw [Cardinal.mk_ord_toType]; exact hJ
  have hleaf : ∀ b : treeLevels sc → Bool, ∃ (V : W.Object μ hμ)
      (sfV : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V))
      (gV : GeometricArrow K (Gb.G X) (Gb.G V))
      (mV : ∀ p : (#(treeLevels sc)).ord.ToType × ULift.{u} (Fin k),
        ((Gb.G V).vertex (labs p.2.down)).carrier),
      W.permitted (X := X) (Y := V) sfV ∧ gV.IsPointed (Gb.P X) (Gb.P V) ∧ gV.RootRich μ ∧
      JointlyFreshIndexed gV (fun p : (#(treeLevels sc)).ord.ToType × ULift.{u} (Fin k) =>
        labs p.2.down) (fun p => hlabs p.2.down) mV ∧
      ∀ η c, b (e.symm η) = c → TbDiag w f c V sfV (fun i => mV (η, i)) := by
    intro b
    obtain ⟨a, ha⟩ := infra_11_10_tb_branch (w := w) (f := f) (b := fun j => b (e.symm j))
      hD hls0 hβμ hJ'
    exact infra_11_10_tb_leaf_rich hD hls0 hrich hβμ a ha
  choose V sfV gV mV hV using hleaf
  refine ⟨V, sfV, gV, fun b p => mV b (e p.1, p.2), fun b => ⟨(hV b).1, (hV b).2.1, (hV b).2.2.1,
    ?_, fun η => ⟨fun h => (hV b).2.2.2.2 (e η) false (by simpa using h),
      fun h => (hV b).2.2.2.2 (e η) true (by simpa using h)⟩⟩⟩
  -- reindex the fresh list along `e`
  obtain ⟨⟨extra, h1, h2, h3⟩, hinj⟩ := (hV b).2.2.2.1
  refine ⟨⟨extra, h1, h2, fun p => h3 (e p.1, p.2)⟩, fun p q hpq => ?_⟩
  have := hinj (a₁ := (e p.1, p.2)) (a₂ := (e q.1, q.2)) hpq
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
  exact Prod.ext this.1 this.2

end
end AEC
end

/-! ### From infra_11_10_tree_leaves -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:620-659
- step: the tree of extensions, its rich leaves, and the leaf isomorphisms onto a common system U with reserved tuples c_η.
- excerpt: aec.tex 4494 "Build a tree of extensions of X at level µ. At a node V, the arrow from X preserves the diagram of f. Bounded-tuple homogeneity therefore supplies an isomorphism X ≃ V fixing f. Transport the two witness extensions along this isomorphism to form the children of V. Their marked tuples are fresh over V, and their diagrams with f have the two specified different values. At limit nodes take unions along the branch. Extend chosen basis pieces at every step."; 4498 "There is a common system U with the same property ... For each level η < ϵ reserve in U a finite tuple c_η of coordinates with the same labels as the marked tuple at that level. Choose all of these coordinates from complementary pieces over X. Their total number is at most χ."; 4500 "The first assertion for the present shape extends these maps and the root isomorphism to an isomorphism W ≃ U."; 4502 "Let f_W be the image of f in U."
- note: interpretation, not a repair (Dec 8): the conclusion records what the leaf isomorphism W ≃ U gives on diagrams: at every level η the reserved tuple `c η` together with the image `fB b` of `f` has the diagram of `(b^i, f)` for the child `i = b η` taken at η ("their diagrams with f have the two specified different values", preserved along arrows and isomorphisms).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The tree of extensions and its leaves read in the common system `U` (aec.tex 4494-4502). For
each branch `b` (a choice of child at every level) and level `η`, the reserved tuple `c η` with the
image `fB b` of `f` has the diagram of `(b^{b η}, f)`. -/
theorem infra_11_10_tree_leaves (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (hn : n ≠ 0) (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hSL : μ.IsStrongLimit) (hext : ClassifyExtend D n L μ)
    (hamal0 : ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ)
    (hrich : RichExtensionsAt D n L μ)
    (X Y0 Y1 : W.Object μ hμ)
    (sf0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y0))
    (hf0 : W.permitted (X := X) (Y := Y0) sf0)
    (sf1 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y1))
    (hf1 : W.permitted (X := X) (Y := Y1) sf1)
    (g0 : GeometricArrow K (Gb.G X) (Gb.G Y0)) (g1 : GeometricArrow K (Gb.G X) (Gb.G Y1))
    (hp0 : g0.IsPointed (Gb.P X) (Gb.P Y0)) (hp1 : g1.IsPointed (Gb.P X) (Gb.P Y1))
    (hface0 : SchemeFacesAgree g0 sf0 (Gb.F X) (Gb.F Y0))
    (hface1 : SchemeFacesAgree g1 sf1 (Gb.F X) (Gb.F Y1))
    {k : ℕ} (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b0 : ∀ i, ((Gb.G Y0).vertex (labs i)).carrier)
    (b1 : ∀ i, ((Gb.G Y1).vertex (labs i)).carrier)
    (hfr0 : JointlyFreshIndexed g0 labs hlabs b0)
    (hfr1 : JointlyFreshIndexed g1 labs hlabs b1)
    {β : Type u} (f : β → Occurrence K S (W.asSystem hμ X))
    (sc : TreeScale μ) (hβ : #β ≤ sc.σ) :
    ∃ (U : W.Object μ hμ) (c : treeLevels sc → ULift.{u} (Fin k) → Occurrence K S (W.asSystem hμ U))
      (fB : (treeLevels sc → Bool) → β → Occurrence K S (W.asSystem hμ U)),
      ∀ (b : treeLevels sc → Bool) (η : treeLevels sc),
        (b η = false → W.DiagramEq (X := U) (Y := Y0) (Sum.elim (c η) (fB b))
          (typeJoint (p := asTuple sf0 hf0 (freshOcc Gb Y0 labs hlabs b0)) f)) ∧
        (b η = true → W.DiagramEq (X := U) (Y := Y1) (Sum.elim (c η) (fB b))
          (typeJoint (p := asTuple sf1 hf1 (freshOcc Gb Y1 labs hlabs b1)) f)) := by
  classical
  have hμinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hk : #(ULift.{u} (Fin k)) ≤ ℵ₀ := by simp
  have hσχ : sc.σ ≤ sc.χ := (cantor _).le.trans
    ((power_le_power_right (((by simp) : (2 : Cardinal.{u}) ≤ ℵ₀).trans sc.chi_inf)).trans_eq sc.chi_pow)
  have hι : #(treeLevels sc × ULift.{u} (Fin k)) < μ := by
    rw [mk_prod, lift_id, lift_id, Cardinal.mk_out]
    exact (mul_le_of_le sc.chi_inf sc.eps_le (hk.trans sc.chi_inf)).trans_lt sc.chi_lt
  have hlen : #(ULift.{u} (Fin k) ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hμinf ((hk.trans sc.chi_inf).trans_lt sc.chi_lt)
      ((hβ.trans hσχ).trans_lt sc.chi_lt)
  obtain ⟨V, sfV, gV, mV, hV⟩ := infra_11_10_tb_build K W hpack D hD hls0 hL hn Gb hμ hSL hext hamal0
    hrich
    X Y0 Y1 sf0 hf0 sf1 hf1 g0 g1 hp0 hp1 hface0 hface1 labs hlabs b0 b1 hfr0 hfr1 f sc hβ
  obtain ⟨U, gU, hpU, hrU, mU, hfU⟩ := infra_11_10_tb_common K W hpack D hD hL hn Gb hμ hSL hext
    hamal0 hrich X hι (fun p : treeLevels sc × ULift.{u} (Fin k) => labs p.2.down)
    (fun p => hlabs p.2.down)
  have hφ := fun b => infra_11_10_tb_leaf_iso K W hpack D hD hls0 hL hn Gb hμ hSL hext hamal0 X (V b) U
    (gV b) gU (hV b).2.1 hpU (hV b).2.2.1 hrU hι (fun p : treeLevels sc × ULift.{u} (Fin k) => labs p.2.down) (fun p => hlabs p.2.down)
    (mV b) mU (hV b).2.2.2.1 hfU
  choose φ hφp hφm using hφ
  refine ⟨U, fun η i => (Gb.F U).toOccurrence
      (⟨labs i.down, hlabs i.down, mU (η, i)⟩ : Coordinate (Gb.G U)),
    fun b j => (φ b).mapOcc ((sfV b).mapOcc (f j)), fun b η => ?_⟩
  have hpres := W.diagram_preserved (V b) U (φ b) (hφp b)
    (Sum.elim (fun i => (Gb.F (V b)).toOccurrence
      (⟨labs i.down, hlabs i.down, mV b (η, i)⟩ : Coordinate (Gb.G (V b))))
      (fun j => (sfV b).mapOcc (f j))) hlen hlen
  have heq : (fun t => (⟨(Sum.elim (fun i => (Gb.F (V b)).toOccurrence
      (⟨labs i.down, hlabs i.down, mV b (η, i)⟩ : Coordinate (Gb.G (V b))))
      (fun j => (sfV b).mapOcc (f j)) t).1, (φ b).onVertex _ (Sum.elim (fun i => (Gb.F (V b)).toOccurrence
      (⟨labs i.down, hlabs i.down, mV b (η, i)⟩ : Coordinate (Gb.G (V b))))
      (fun j => (sfV b).mapOcc (f j)) t).2⟩ : Occurrence K S (W.asSystem hμ U))) =
      Sum.elim (fun i => (Gb.F U).toOccurrence
        (⟨labs i.down, hlabs i.down, mU (η, i)⟩ : Coordinate (Gb.G U)))
        (fun j => (φ b).mapOcc ((sfV b).mapOcc (f j))) := by
    funext t
    rcases t with i | j
    · exact hφm b (η, i)
    · rfl
  rw [heq] at hpres
  exact ⟨fun h => W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hpres) (((hV b).2.2.2.2 η).1 h),
    fun h => W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hpres) (((hV b).2.2.2.2 η).2 h)⟩

end
end AEC
end

/-! ### From infra_11_10_tree -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:620-632
- step: Build a tree of extensions of X at level µ.
- excerpt: Build a tree of extensions of X at level µ. At a node V, the arrow from X preserves the diagram of f. Bounded-tuple homogeneity therefore supplies an isomorphism X ≃ V fixing f. Transport the two witness extensions along this isomorphism to form the children of V. Their marked tuples are fresh over V, and their diagrams with f have the two specified different values.
- note: restated Dec 8 (interpretation, not a repair): the tree lives in the working scheme `G_L` (`GLSchemeBase`); the separated images are compared by the scheme's `D`-diagrams over the reserved coordinates (4502); the first assertion of Theorem 11.9 for the present shape is a hypothesis (4500 "The first assertion for the present shape extends these maps"; 4553 "a fixed shape L whose first assertion has now been established").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The tree of extensions (aec.tex 4494–4502): from two fresh tuples whose diagrams with a
bounded `f` differ, a common object `U` of `G_L`, at most `χ` reserved coordinates, and `2^ε`
images of `f` in `U` with pairwise different diagrams over them. -/
theorem infra_11_10_tree (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (hn : n ≠ 0) (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hSL : μ.IsStrongLimit) (hext : ClassifyExtend D n L μ)
    (hamal0 : ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ)
    (hrich : RichExtensionsAt D n L μ)
    (X Y0 Y1 : W.Object μ hμ)
    (sf0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y0))
    (hf0 : W.permitted (X := X) (Y := Y0) sf0)
    (sf1 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y1))
    (hf1 : W.permitted (X := X) (Y := Y1) sf1)
    (g0 : GeometricArrow K (Gb.G X) (Gb.G Y0)) (g1 : GeometricArrow K (Gb.G X) (Gb.G Y1))
    (hp0 : g0.IsPointed (Gb.P X) (Gb.P Y0)) (hp1 : g1.IsPointed (Gb.P X) (Gb.P Y1))
    (hface0 : SchemeFacesAgree g0 sf0 (Gb.F X) (Gb.F Y0))
    (hface1 : SchemeFacesAgree g1 sf1 (Gb.F X) (Gb.F Y1))
    {k : ℕ} (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b0 : ∀ i, ((Gb.G Y0).vertex (labs i)).carrier)
    (b1 : ∀ i, ((Gb.G Y1).vertex (labs i)).carrier)
    (hfr0 : JointlyFreshIndexed g0 labs hlabs b0)
    (hfr1 : JointlyFreshIndexed g1 labs hlabs b1)
    {β : Type u} (f : β → Occurrence K S (W.asSystem hμ X))
    (hdiff : ¬ W.DiagramEq (X := Y0) (Y := Y1)
      (typeJoint (p := asTuple sf0 hf0 (freshOcc Gb Y0 labs hlabs b0)) f)
      (typeJoint (p := asTuple sf1 hf1 (freshOcc Gb Y1 labs hlabs b1)) f))
    (sc : TreeScale μ) (hβ : #β ≤ sc.σ) :
    ∃ F : OrbitFamily W hμ sc β,
      #F.Branch = (2 : Cardinal.{u}) ^ sc.ε ∧
      ∀ b1 b2, b1 ≠ b2 →
        ¬ W.DiagramEq (X := F.U) (Y := F.U) (Sum.elim (F.image b1) F.param)
          (Sum.elim (F.image b2) F.param) := by
  classical
  obtain ⟨U, c, fB, hleaf⟩ := infra_11_10_tree_leaves K W hpack D hD hls0 hL hn Gb hμ hSL hext hamal0
    hrich X Y0 Y1
    sf0 hf0 sf1 hf1 g0 g1 hp0 hp1 hface0 hface1 labs hlabs b0 b1 hfr0 hfr1 f sc hβ
  let F : OrbitFamily W hμ sc β :=
    { U := U
      ρ := treeLevels sc × ULift.{u} (Fin k)
      param := fun p => c p.1 p.2
      paramCard := by
        rw [mk_prod, lift_id, lift_id, Cardinal.mk_out]
        exact mul_le_of_le sc.chi_inf sc.eps_le
          ((by simp : #(ULift.{u} (Fin k)) ≤ ℵ₀).trans sc.chi_inf)
      Branch := treeLevels sc → Bool
      image := fB }
  refine ⟨F, ?_, fun e1 e2 hne hDE => ?_⟩
  · show #(treeLevels sc → Bool) = 2 ^ sc.ε
    rw [← Cardinal.mk_out sc.ε]
    simp
  · obtain ⟨η, hη⟩ := Function.ne_iff.mp hne
    let ρ : ULift.{u} (Fin k) ⊕ β → β ⊕ (treeLevels sc × ULift.{u} (Fin k)) :=
      Sum.elim (fun i => Sum.inr (η, i)) Sum.inl
    have hρ : Function.Injective ρ := by
      rintro (i | j) (i' | j') h <;> simp [ρ] at h ⊢ <;> exact h
    have hsub := W.diagramEq_precomp F.U F.U _ _ ρ hρ hDE
    have h12 : W.DiagramEq (X := U) (Y := U) (Sum.elim (c η) (fB e1)) (Sum.elim (c η) (fB e2)) := by
      convert hsub using 1 <;> funext t <;> rcases t with i | j <;> rfl
    cases h1 : e1 η <;> cases h2 : e2 η
    · exact hη (h1.trans h2.symm)
    · exact hdiff (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ ((hleaf e1 η).1 h1))
        (W.diagram_trans _ _ _ _ _ _ h12 ((hleaf e2 η).2 h2)))
    · exact hdiff (W.diagram_symm _ _ _ _ (W.diagram_trans _ _ _ _ _ _
        (W.diagram_symm _ _ _ _ ((hleaf e1 η).2 h1))
        (W.diagram_trans _ _ _ _ _ _ h12 ((hleaf e2 η).1 h2))))
    · exact hη (h1.trans h2.symm)

end
end AEC
end

/-! ### From infra_11_10_remaining -/
section
/-!
# Hole tip `infra_11_10_remaining`

Claim 11.10, assembled. Zero axes is `infra_11_10_zero`. At a positive number of axes the claim
is proved in the working scheme `G_L` of Proposition 11.7 (`GLSchemeBase`, aec.tex 4482 "Refine
the levels using Proposition 11.7"): different types are separated by a bounded tuple `f`
(`infra_11_10_separating`, Theorem 6.6 in `G_L`). A tree of extensions then puts `2^ε` images of
`f` into different diagrams over at most `χ` reserved parameters (`infra_11_10_tree`). Lemma 6.1
for the scheme allows only `χ` diagrams (`infra_11_10_orbit_bound`), a contradiction
(`orbitFamily_overflow`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_10_assemble`.

**Restated Dec 8 (interpretation, not a repair).** The positive-axis case is stated for the
scheme `G_L` of Proposition 11.7 (`GLSchemeBase`: `GLSchemeData` without Claim 11.10 itself),
at the levels of an eligible subclass of its levels (aec.tex 4466 "at all sufficiently closed
uniform levels µ"), with the first assertion of Theorem 11.9 for the present shape as hypothesis
(4553 "a fixed shape L whose first assertion has now been established"; 4500 "The first assertion
for the present shape extends these maps"). Zero axes are the base change of Proposition 10.7 at
its levels. -/
theorem infra_11_10_remaining (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    (∃ T : Set Cardinal.{u}, EligibleSubclass {μ : Cardinal.{u} | μ.IsStrongLimit} T ∧
      ∀ μ ∈ T, GLCategoricalAt D n L μ → n = 0 → FreshUniqueness K D (n := n) (L := L) μ) ∧
    ∀ (S : SystemShape.{u}) (W : WorkingScheme K S), IsWorkingPackage W →
      (∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) →
      ∀ Gb : GLSchemeBase W D n L, n ≠ 0 →
      ∃ T : Set Cardinal.{u}, EligibleSubclass W.eligible T ∧
        ∀ μ ∈ T, GLCategoricalAt D n L μ → ClassifyExtend D n L μ →
          ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ →
          FreshUniqueness K D (n := n) (L := L) μ := by
  refine ⟨infra_11_10_zero K D hD hD0 hls0 hL, fun S W hpack hT5 Gb hn => ?_⟩
  classical
  obtain ⟨Pd⟩ := hpack.presentations.exists_data
  obtain ⟨T1, hT1, hsep⟩ := infra_11_10_separating K W hpack D hD hL hT5 Gb
  obtain ⟨μ0, hμ0⟩ := infra_11_10_tbc_rich K D hD hD0 hls0 hL
  have hT2 := hT1.tail (max (max (Order.succ ℵ₀) (Order.succ #(Σ v, Pd.fs.Lab v))) μ0)
  refine ⟨_, (infra_11_10_strong_part hT2).trans hT2, ?_⟩
  rintro μ ⟨⟨hμT1, hμlo'⟩, hSL⟩ hcat hext hamal0
  have hμlo := (le_max_left _ _).trans hμlo'
  have hμ : μ ∈ W.eligible := hT1.1 hμT1
  have hμω : ℵ₀ < μ := Order.succ_le_iff.mp ((le_max_left _ _).trans hμlo)
  have hlabμ : #(Σ v, Pd.fs.Lab v) < μ := Order.succ_le_iff.mp ((le_max_right _ _).trans hμlo)
  obtain ⟨τ0, hτ0, hsepμ⟩ := hsep μ hμT1 hμ
  intro X Y0 Y1 PX P0 P1 hX hY0 hY1 f0X f1X hf0X hf1X k labs hlabs b0X b1X hfr0X hfr1X
  by_contra hsameX
  -- the systems are isomorphic to faces of objects of `G_L` (aec.tex 4332; 4428 "every object at an
  -- input level is isomorphic to its presentation"), the arrows are scheme arrows (4338)
  obtain ⟨Xw, φX, hφXp, hφXb, hφXo⟩ := Gb.realize μ hμ X PX hX
  obtain ⟨Y0w, φ0, hφ0p, hφ0b, hφ0o⟩ := Gb.realize μ hμ Y0 P0 hY0
  obtain ⟨Y1w, φ1, hφ1p, hφ1b, hφ1o⟩ := Gb.realize μ hμ Y1 P1 hY1
  obtain ⟨f0, hc0⟩ := f0X.exists_conj φX hφXb hφXo φ0
  obtain ⟨f1, hc1⟩ := f1X.exists_conj φX hφXb hφXo φ1
  have hf0 := GeometricArrow.isPointed_conj hf0X hφXp hφ0p hc0
  have hf1 := GeometricArrow.isPointed_conj hf1X hφXp hφ1p hc1
  let b0 : ∀ i, ((Gb.G Y0w).vertex (labs i)).carrier := fun i => φ0.onVertex (labs i) (b0X i)
  let b1 : ∀ i, ((Gb.G Y1w).vertex (labs i)).carrier := fun i => φ1.onVertex (labs i) (b1X i)
  have hfr0 : JointlyFreshIndexed f0 labs hlabs b0 :=
    GeometricArrow.jointlyFreshIndexed_conj hφXo hφ0o hc0 hfr0X
  have hfr1 : JointlyFreshIndexed f1 labs hlabs b1 :=
    GeometricArrow.jointlyFreshIndexed_conj hφXo hφ1o hc1 hfr1X
  have hsame : ¬ SamePointedGeometricType D μ (Gb.P Y0w) (Gb.P Y1w) f0 f1 labs b0 b1 :=
    fun h => hsameX (GeometricArrow.samePointedGeometricType_of_conj hφ0p hφ0b hφ0o hφ1p hφ1b
      hφ1o hc0 hc1 h)
  obtain ⟨sf0, hag0⟩ := Gb.arrow_exists μ μ hμ hμ Xw Y0w (f0.toPointedSystemMap hf0)
  obtain ⟨sf1, hag1⟩ := Gb.arrow_exists μ μ hμ hμ Xw Y1w (f1.toPointedSystemMap hf1)
  have hpf0 := (Gb.permitted_iff μ μ hμ hμ Xw Y0w sf0).2 ⟨_, hag0⟩
  have hpf1 := (Gb.permitted_iff μ μ hμ hμ Xw Y1w sf1).2 ⟨_, hag1⟩
  -- bounded testing (aec.tex 4488)
  obtain ⟨β, g, hβ, hdiff⟩ :=
    hsepμ Xw Y0w Y1w sf0 hpf0 sf1 hpf1 f0 f1 hf0 hf1 hag0 hag1 k labs hlabs b0 b1 hsame
  -- the scale of the tree (aec.tex 4490)
  have hσμ : max #β ℵ₀ < μ := max_lt (hβ.trans_lt hτ0) hμω
  obtain ⟨sc, hscσ, hscχ⟩ :=
    exists_treeScale_of_strongLimit hSL (max #β ℵ₀) (le_max_right _ _) hσμ
      (#(Σ v, Pd.fs.Lab v) + max #β ℵ₀) (add_lt_of_lt hμω.le hlabμ hσμ)
  have hβσ : #β ≤ sc.σ := by rw [hscσ]; exact le_max_left _ _
  have hlab : #(Σ v, Pd.fs.Lab v) + sc.σ < sc.χ := by rw [hscσ]; exact hscχ
  -- the tree (aec.tex 4494-4502) against the orbit bound of Lemma 6.1 (4502)
  obtain ⟨F, hcard, hsepF⟩ :=
    infra_11_10_tree K W hpack D hD hls0 hL hn Gb hμ hSL hext hamal0
      (hμ0 μ ((le_max_right _ _).trans hμlo') (W.eligible_infinite μ hμ) hcat) Xw Y0w Y1w sf0 hpf0 sf1 hpf1 f0 f1
      hf0 hf1 hag0 hag1 labs hlabs b0 b1 hfr0 hfr1 g hdiff sc hβσ
  exact orbitFamily_overflow F hcard hsepF (infra_11_10_orbit_bound W Pd hμ hlab hβσ F)

end
end AEC
end
