module

public import AEC.Section11.Claim1111

@[expose] public section
/-! ### From infra_11_11_type_bridge -/
section
/-!
- result: Claim 11.11 (Free lifts preserve freshness), inside Theorem 11.9's proof
- step: a type identification of pointed geometric systems over the base is a Galois-type
  identification in the scheme `G_L`.
- excerpt: aec.tex 4486 "Types in the pointed scheme over a whole pointed base are the underlying
  K-types: an amalgam or type identification over that base already fixes the point." The arrows
  of `G_L` are the pointed geometric arrows (Proposition 11.7, 4426 "with its actual system
  isomorphisms and its arrows from Definition 11.1").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Two transports along vertex-label equalities, through two composable vertex maps. -/
theorem infra_11_11_bridge_cast {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {Gx Gy0 Gy1 Gz : GeometricSystem K n L}
    (g0 : ∀ t, (Gx.vertex t).carrier → (Gy0.vertex t).carrier)
    (g1 : ∀ t, (Gx.vertex t).carrier → (Gy1.vertex t).carrier)
    (h0 : ∀ t, (Gy0.vertex t).carrier → (Gz.vertex t).carrier)
    (h1 : ∀ t, (Gy1.vertex t).carrier → (Gz.vertex t).carrier)
    (hc : ∀ t y, h0 t (g0 t y) = h1 t (g1 t y)) {a b0 b1 c : Finset (Fin n)}
    (e0 : a = b0) (e0' : b0 = c) (e1 : a = b1) (e1' : b1 = c) (y : (Gx.vertex a).carrier) :
    castCarrier e0' (h0 b0 (castCarrier e0 (g0 a y))) =
      castCarrier e1' (h1 b1 (castCarrier e1 (g1 a y))) := by
  subst e0 e0' e1
  exact hc a y

/-- A scheme arrow agreeing with a vertex map `φ` of the faces carries the scheme occurrence of a
coordinate to the scheme occurrence of its image. -/
theorem infra_11_11_occ_map {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {Y : W.Object μ hμ} {Z : W.Object ν hν} {n : ℕ} {L : Set (Finset (Fin n))}
    {GY GZ : GeometricSystem K n L} (FY : SchemeFace W hμ Y GY) (FZ : SchemeFace W hν Z GZ)
    (sf : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hν Z))
    (φ : ∀ t, (GY.vertex t).carrier → (GZ.vertex t).carrier)
    (hag : ∀ v, ∃ h : FY.vertex v = FZ.vertex v, ∀ x,
      FZ.carrier v (sf.onVertex v x) = castCarrier h (φ (FY.vertex v) (FY.carrier v x)))
    (c : Coordinate GY) :
    (⟨(FY.toOccurrence c).1, sf.onVertex (FY.toOccurrence c).1 (FY.toOccurrence c).2⟩ :
      Occurrence K S (W.asSystem hν Z)) = FZ.toOccurrence ⟨c.label, c.active, φ c.label c.val⟩ := by
  obtain ⟨l, hl, val⟩ := c
  obtain ⟨w, rfl⟩ : ∃ w, FY.vertex w = l := ⟨FY.vertex.symm l, FY.vertex.apply_symm_apply l⟩
  obtain ⟨h, hx⟩ := hag w
  have e1 : FY.vertex.symm (FY.vertex w) = w := FY.vertex.symm_apply_apply w
  have e2 : FZ.vertex.symm (FY.vertex w) = w := by rw [h]; exact FZ.vertex.symm_apply_apply w
  have key : ∀ (w1 w2 : S.Vertex) (p1 : FY.vertex w = FY.vertex w1)
      (p2 : FY.vertex w = FZ.vertex w2), w1 = w → w2 = w →
      HEq (sf.onVertex w1 ((FY.carrier w1).symm (castCarrier p1 val)))
        ((FZ.carrier w2).symm (castCarrier p2 (φ (FY.vertex w) val))) := by
    intro w1 w2 p1 p2 h1 h2
    subst h1 h2
    apply heq_of_eq
    apply (FZ.carrier _).injective
    rw [Equiv.apply_symm_apply, hx, Equiv.apply_symm_apply]
    rfl
  exact Sigma.ext (e1.trans e2.symm) (key _ _ _ _ e1 e2)

/-- Claim 11.10's pointed type identification, read in the scheme `G_L`. -/
theorem infra_11_11_type_bridge (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalInUnboundedlyMany K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalTypeData K} (Gd : GLSchemeData W D n L)
    (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (X Y0 Y1 : W.Object μ hμ)
    (sf0 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y0))
    (hf0 : W.permitted (X := X) (Y := Y0) sf0)
    (sf1 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y1))
    (hf1 : W.permitted (X := X) (Y := Y1) sf1)
    (g0 : GeometricArrow K (Gd.G X) (Gd.G Y0)) (g1 : GeometricArrow K (Gd.G X) (Gd.G Y1))
    (hp0 : g0.IsPointed (Gd.P X) (Gd.P Y0)) (hp1 : g1.IsPointed (Gd.P X) (Gd.P Y1))
    (hface0 : SchemeFacesAgree g0 sf0 (Gd.F X) (Gd.F Y0))
    (hface1 : SchemeFacesAgree g1 sf1 (Gd.F X) (Gd.F Y1))
    (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b0 : ∀ i, ((Gd.G Y0).vertex (labs i)).carrier)
    (b1 : ∀ i, ((Gd.G Y1).vertex (labs i)).carrier)
    (h : SamePointedGeometricType D μ (Gd.P Y0) (Gd.P Y1) g0 g1 labs b0 b1)
    {ι : Type u} (ix : ι → Fin k) :
    SameGaloisType
      (asTuple sf0 hf0 (fun j : ι =>
        (Gd.F Y0).toOccurrence (⟨labs (ix j), hlabs (ix j), b0 (ix j)⟩ : Coordinate (Gd.G Y0))))
      (asTuple sf1 hf1 (fun j : ι =>
        (Gd.F Y1).toOccurrence (⟨labs (ix j), hlabs (ix j), b1 (ix j)⟩ : Coordinate (Gd.G Y1))))
      (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨Z, PZ, hZu, h0Z, h1Z, hcommZ, hbZ⟩ := h
  -- the common system is isomorphic to the face of an object of `G_L` (aec.tex 4332; 4428 "every
  -- object at an input level is isomorphic to its presentation"), its maps are scheme arrows (4338)
  obtain ⟨Zw, φ, hφp, hφb, hφo⟩ := Gd.realize μ hμ Z PZ hZu
  obtain ⟨h0, hh0⟩ := PointedSystemMap.exists_comp_iso h0Z φ hφp hφb hφo
  obtain ⟨h1, hh1⟩ := PointedSystemMap.exists_comp_iso h1Z φ hφp hφb hφo
  have hcomm : ∀ t, (h0.onVertex t).comp (g0.onVertex t) = (h1.onVertex t).comp (g1.onVertex t) := by
    intro t
    rw [hh0, hh1, Language.Embedding.comp_assoc, Language.Embedding.comp_assoc, hcommZ t]
  have hb : ∀ i, h0.onVertex (labs i) (b0 i) = h1.onVertex (labs i) (b1 i) := by
    intro i
    rw [hh0, hh1, Language.Embedding.comp_apply, Language.Embedding.comp_apply, hbZ i]
  obtain ⟨sf0', hag0⟩ := Gd.arrow_exists μ μ hμ hμ Y0 Zw h0
  obtain ⟨sf1', hag1⟩ := Gd.arrow_exists μ μ hμ hμ Y1 Zw h1
  refine ⟨μ, hμ, Zw, sf0', sf1', (Gd.permitted_iff μ μ hμ hμ Y0 Zw sf0').2 ⟨h0, hag0⟩,
    (Gd.permitted_iff μ μ hμ hμ Y1 Zw sf1').2 ⟨h1, hag1⟩, fun v => ?_, fun j => ?_⟩
  · ext x
    apply ((Gd.F Zw).carrier v).injective
    obtain ⟨e0', hx0'⟩ := hag0 v
    obtain ⟨e1', hx1'⟩ := hag1 v
    obtain ⟨e0, hx0⟩ := hface0 v
    obtain ⟨e1, hx1⟩ := hface1 v
    show (Gd.F Zw).carrier v (sf0'.onVertex v (sf0.onVertex v x)) =
      (Gd.F Zw).carrier v (sf1'.onVertex v (sf1.onVertex v x))
    rw [hx0', hx1', hx0, hx1]
    exact infra_11_11_bridge_cast (fun t => g0.onVertex t) (fun t => g1.onVertex t)
      (fun t => h0.onVertex t) (fun t => h1.onVertex t)
      (fun t y => DFunLike.congr_fun (hcomm t) y) e0 e0' e1 e1' _
  · refine (infra_11_11_occ_map (Gd.F Y0) (Gd.F Zw) sf0' (fun t => h0.onVertex t) hag0 _).trans
      (Eq.trans ?_ (infra_11_11_occ_map (Gd.F Y1) (Gd.F Zw) sf1' (fun t => h1.onVertex t)
        hag1 _).symm)
    exact congrArg (fun y => (Gd.F Zw).toOccurrence
      (⟨labs (ix j), hlabs (ix j), y⟩ : Coordinate (Gd.G Zw))) (hb (ix j))

end
end AEC
end

/-! ### From infra_11_11_fresh_one -/
section
/-!
- result: Claim 11.11 (Free lifts preserve freshness), inside Theorem 11.9's proof
- step: the fresh singleton type at an active label is unique (Claim 11.10 for one coordinate).
- excerpt: aec.tex 4504 "For each active s, let p_{s^X} denote the unique fresh singleton type
  given by the claim"; 4506 "Bounded jointly fresh lists have a unique whole type specified by
  their labels". Proof: Claim 11.10 (`GLSchemeData.fresh`) for the one-coordinate tuple, read in
  `G_L` by `infra_11_11_type_bridge`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Two fresh singletons over `X` with the same active label have the same type over `X`. -/
theorem infra_11_11_fresh_one (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalInUnboundedlyMany K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalTypeData K} (Gd : GLSchemeData W D n L)
    (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (X Y0 Y1 : W.Object μ hμ)
    (sf0 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y0))
    (hf0 : W.permitted (X := X) (Y := Y0) sf0)
    (sf1 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y1))
    (hf1 : W.permitted (X := X) (Y := Y1) sf1)
    (g0 : GeometricArrow K (Gd.G X) (Gd.G Y0)) (g1 : GeometricArrow K (Gd.G X) (Gd.G Y1))
    (s : Finset (Fin n)) (hs : s ∈ L)
    (a0 : ((Gd.G Y0).vertex s).carrier) (a1 : ((Gd.G Y1).vertex s).carrier)
    (hp0 : g0.IsPointed (Gd.P X) (Gd.P Y0)) (hp1 : g1.IsPointed (Gd.P X) (Gd.P Y1))
    (hface0 : SchemeFacesAgree g0 sf0 (Gd.F X) (Gd.F Y0))
    (hface1 : SchemeFacesAgree g1 sf1 (Gd.F X) (Gd.F Y1))
    (hfr0 : JointlyFreshIndexed g0 (fun _ : PUnit.{u+1} => s) (fun _ => hs) (fun _ => a0))
    (hfr1 : JointlyFreshIndexed g1 (fun _ : PUnit.{u+1} => s) (fun _ => hs) (fun _ => a1)) :
    SameGaloisType
      (asTuple sf0 hf0 (fun _ : PUnit.{u+1} =>
        (Gd.F Y0).toOccurrence (⟨s, hs, a0⟩ : Coordinate (Gd.G Y0))))
      (asTuple sf1 hf1 (fun _ : PUnit.{u+1} =>
        (Gd.F Y1).toOccurrence (⟨s, hs, a1⟩ : Coordinate (Gd.G Y1))))
      (Equiv.refl _) (Equiv.refl _) := by
  have hinj : Function.Injective (fun _ : Fin 1 => PUnit.unit.{u+1}) :=
    fun a b _ => Subsingleton.elim a b
  have h := Gd.fresh μ hμ (Gd.G X) (Gd.G Y0) (Gd.G Y1) (Gd.P X) (Gd.P Y0) (Gd.P Y1)
    (Gd.uniform μ hμ X) (Gd.uniform μ hμ Y0) (Gd.uniform μ hμ Y1) g0 g1 hp0 hp1 1
    (fun _ => s) (fun _ => hs) (fun _ => a0) (fun _ => a1)
    (hfr0.comp (fun _ : Fin 1 => PUnit.unit) hinj) (hfr1.comp (fun _ : Fin 1 => PUnit.unit) hinj)
  exact infra_11_11_type_bridge K S W Gd μ hμ X Y0 Y1 sf0 hf0 sf1 hf1 g0 g1 hp0 hp1
    hface0 hface1 1 (fun _ => s) (fun _ => hs) (fun _ => a0) (fun _ => a1) h
    (fun _ : PUnit.{u+1} => 0)

end
end AEC
end

/-! ### From infra_11_11_pp_prod_extend -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:730-731
- step: Realize a finite product successively by free lifts: one more factor of the tied product.
- excerpt: aec.tex 4462 "Realize a finite product successively by free lifts along a chain of extensions."; Proposition 6.12 (aec.tex 2733) "realize p in an extension B ≥ A and then realize q^B in a further extension. The joint type of (x, y) over A, denoted p ⊗ q".
- note: route: `IsFiniteProductTied (k+1)` unfolds with `left` the old tuple of `c` over `X` (host `Y'`, by `hprev`), `IsProductTied` with `x := left` (SameGaloisType.refl) and `y` the lifted coordinate (`hlift`); the joint `x.join y` and the new tuple of `Fin.lastCases d (geo'' ∘ c)` have the same host `Y''` and the same values (`infra_11_11_occ_map` for the old coordinates), so they have one type by the identity arrows. Indices are matched by `finSumFinEquiv`-style equivalences through simp lemmas.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_pp_prod_extend (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalInUnboundedlyMany K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalTypeData K} (Gd : GLSchemeData W D n L)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X Y Y' Y'' : W.Object μ hμ)
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf)
    (sf' : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y'))
    (hsf' : W.permitted (X := X) (Y := Y') sf')
    (g : SystemArrow K S (W.asSystem _ Y') (W.asSystem _ Y''))
    (hg : W.permitted (X := Y') (Y := Y'') g)
    (geo'' : GeometricArrow K (Gd.G Y') (Gd.G Y''))
    (hface'' : SchemeFacesAgree geo'' g (Gd.F Y') (Gd.F Y''))
    (k : ℕ) (labs : Fin (k + 1) → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, ((Gd.G Y).vertex (labs i)).carrier)
    (c : ∀ i : Fin k, ((Gd.G Y').vertex (labs i.castSucc)).carrier)
    (d : ((Gd.G Y'').vertex (labs (Fin.last k))).carrier)
    (hprev : General.IsFiniteProductTied k
      (fun i => (freshList sf hsf (Gd.F Y) (fun j : ULift.{u} (Fin k) => (fun i => labs (Fin.castSucc i)) j.down)
          (fun j => (fun i => hlabs (Fin.castSucc i)) j.down) (fun j => (fun i => b (Fin.castSucc i)) j.down)).one (ULift.up i))
      ((freshList sf' hsf' (Gd.F Y') (fun j : ULift.{u} (Fin k) => (fun i => labs (Fin.castSucc i)) j.down)
          (fun j => (fun i => hlabs (Fin.castSucc i)) j.down) (fun j => c j.down)).subConcat k ULift.up)
      (Equiv.refl _))
    (hlift : General.IsTiedFree sf'
      (asTuple sf hsf (fun _ : PUnit.{u+1} => (Gd.F Y).toOccurrence (⟨labs (Fin.last k), hlabs (Fin.last k), b (Fin.last k)⟩ : Coordinate (Gd.G Y))))
      (asTuple g hg (fun _ : PUnit.{u+1} => (Gd.F Y'').toOccurrence (⟨labs (Fin.last k), hlabs (Fin.last k), d⟩ : Coordinate (Gd.G Y''))))
      (Equiv.refl _)) :
    General.IsFiniteProductTied (k + 1)
      (fun i => (freshList sf hsf (Gd.F Y) (fun j : ULift.{u} (Fin (k + 1)) => labs j.down)
          (fun j => hlabs j.down) (fun j => b j.down)).one (ULift.up i))
      ((freshList (SystemArrow.comp sf' g) (W.comp sf' g hsf' hg) (Gd.F Y'') (fun j : ULift.{u} (Fin (k + 1)) => labs j.down)
          (fun j => hlabs j.down) (fun j => (Fin.lastCases (motive := fun i => ((Gd.G Y'').vertex (labs i)).carrier) d (fun i => geo''.onVertex (labs (Fin.castSucc i)) (c i))) j.down)).subConcat (k + 1) ULift.up)
      (Equiv.refl _) := by
  let e : (Σ _ : Fin k, PUnit.{u+1}) ⊕ PUnit.{u+1} ≃ (Σ _ : Fin (k + 1), PUnit.{u+1}) :=
    { toFun := Sum.elim (fun p => ⟨p.1.castSucc, PUnit.unit⟩) (fun _ => ⟨Fin.last k, PUnit.unit⟩)
      invFun := fun p => Fin.lastCases (motive := fun _ => (Σ _ : Fin k, PUnit.{u+1}) ⊕ PUnit.{u+1})
        (Sum.inr PUnit.unit) (fun j => Sum.inl ⟨j, PUnit.unit⟩) p.1
      left_inv := by rintro (⟨j, ⟨⟩⟩ | ⟨⟩) <;> simp
      right_inv := by
        rintro ⟨j, ⟨⟩⟩
        induction j using Fin.lastCases <;> simp }
  have hperm : W.permitted (X := Y'') (Y := Y'') (SystemArrow.refl (W.asSystem hμ Y'')) :=
    W.structural_iso Y'' Y'' (SystemArrow.refl _) (W.isStructIso_refl Y'')
  let tc := (freshList sf' hsf' (Gd.F Y') (fun j : ULift.{u} (Fin k) => labs j.down.castSucc)
      (fun j => hlabs j.down.castSucc) (fun j => c j.down)).subConcat k ULift.up
  refine ⟨tc, Equiv.refl _, hprev, e, ?_, ?_, ?_⟩
  rotate_left
  · intro i k'
    cases k'
    rfl
  · intro k'
    cases k'
    rfl
  refine ⟨tc, Equiv.refl _, SameGaloisType.refl tc, ?_⟩
  refine ⟨asTuple g hg (fun _ : PUnit.{u+1} => (Gd.F Y'').toOccurrence (⟨labs (Fin.last k), hlabs (Fin.last k), d⟩ : Coordinate (Gd.G Y''))), Equiv.refl _, hlift, ?_⟩
  refine ⟨μ, hμ, Y'', SystemArrow.refl _, SystemArrow.refl _, hperm, hperm, fun v => rfl, ?_⟩
  rintro (⟨j, ⟨⟩⟩ | ⟨⟩)
  · change ((Gd.F Y'').toOccurrence (⟨labs j.castSucc, hlabs j.castSucc,
        Fin.lastCases (motive := fun i => ((Gd.G Y'').vertex (labs i)).carrier) d
        (fun i => geo''.onVertex (labs (Fin.castSucc i)) (c i)) (Fin.castSucc j)⟩ : Coordinate (Gd.G Y'')) : Occurrence K S (W.asSystem hμ Y'')) =
      ⟨((Gd.F Y').toOccurrence (⟨labs j.castSucc, hlabs j.castSucc, c j⟩ : Coordinate (Gd.G Y'))).1,
        g.onVertex _ ((Gd.F Y').toOccurrence
          (⟨labs j.castSucc, hlabs j.castSucc, c j⟩ : Coordinate (Gd.G Y'))).2⟩
    rw [Fin.lastCases_castSucc]
    exact (infra_11_11_occ_map (Gd.F Y') (Gd.F Y'') g (fun t => geo''.onVertex t) hface''
      (⟨labs j.castSucc, hlabs j.castSucc, c j⟩ : Coordinate (Gd.G Y'))).symm
  · change ((Gd.F Y'').toOccurrence (⟨labs (Fin.last k), hlabs (Fin.last k),
        Fin.lastCases (motive := fun i => ((Gd.G Y'').vertex (labs i)).carrier) d
        (fun i => geo''.onVertex (labs (Fin.castSucc i)) (c i)) (Fin.last k)⟩ : Coordinate (Gd.G Y'')) : Occurrence K S (W.asSystem hμ Y'')) =
      (Gd.F Y'').toOccurrence (⟨labs (Fin.last k), hlabs (Fin.last k), d⟩ : Coordinate (Gd.G Y''))
    rw [Fin.lastCases_last]

end
end AEC
end

/-! ### From infra_11_11_pp_transfer -/
section
/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:734-736
- step: Claim 11.10 then says that every jointly fresh finite tuple has this product type.
- excerpt: aec.tex 4462 "Claim 11.10 then says that every jointly fresh finite tuple has this product type." Two jointly fresh k-tuples with the same labels have the same type over X: Claim 11.10 (`GLSchemeData.fresh`) read in `G_L` by `infra_11_11_type_bridge` (the k-coordinate version of `infra_11_11_fresh_one`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_pp_transfer (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalInUnboundedlyMany K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalTypeData K} (Gd : GLSchemeData W D n L)
    (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (X Y0 Y1 : W.Object μ hμ)
    (sf0 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y0))
    (hf0 : W.permitted (X := X) (Y := Y0) sf0)
    (sf1 : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y1))
    (hf1 : W.permitted (X := X) (Y := Y1) sf1)
    (g0 : GeometricArrow K (Gd.G X) (Gd.G Y0)) (g1 : GeometricArrow K (Gd.G X) (Gd.G Y1))
    (hp0 : g0.IsPointed (Gd.P X) (Gd.P Y0)) (hp1 : g1.IsPointed (Gd.P X) (Gd.P Y1))
    (hface0 : SchemeFacesAgree g0 sf0 (Gd.F X) (Gd.F Y0))
    (hface1 : SchemeFacesAgree g1 sf1 (Gd.F X) (Gd.F Y1))
    (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b0 : ∀ i, ((Gd.G Y0).vertex (labs i)).carrier)
    (b1 : ∀ i, ((Gd.G Y1).vertex (labs i)).carrier)
    (hfr0 : JointlyFreshIndexed g0 labs hlabs b0)
    (hfr1 : JointlyFreshIndexed g1 labs hlabs b1) :
    SameGaloisType ((freshList sf0 hf0 (Gd.F Y0) (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b0 j.down)).subConcat k ULift.up)
      ((freshList sf1 hf1 (Gd.F Y1) (fun j : ULift.{u} (Fin k) => labs j.down)
          (fun j => hlabs j.down) (fun j => b1 j.down)).subConcat k ULift.up)
      (Equiv.refl _) (Equiv.refl _) := by
  have h := Gd.fresh μ hμ (Gd.G X) (Gd.G Y0) (Gd.G Y1) (Gd.P X) (Gd.P Y0) (Gd.P Y1)
    (Gd.uniform μ hμ X) (Gd.uniform μ hμ Y0) (Gd.uniform μ hμ Y1) g0 g1 hp0 hp1 k
    labs hlabs b0 b1 hfr0 hfr1
  exact infra_11_11_type_bridge K S W Gd μ hμ X Y0 Y1 sf0 hf0 sf1 hf1 g0 g1 hp0 hp1
    hface0 hface1 k labs hlabs b0 b1 h (fun p : (Σ _ : Fin k, PUnit.{u+1}) => p.1)

end
end AEC
end
