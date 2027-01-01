module

public import Mathlib.SetTheory.Cardinal.Arithmetic
public import AEC.Section11.Claim1110Pos
public import AEC.Section6.general_lemma_6_1_scheme
public import AEC.Section5.EligibleSubclass
public import AEC.Section11.Theorem119
public import AEC.Section11.GLComplementaryRank
public import AEC.Section11.GLRichExtension
public import AEC.Section7.ChainEngine
public import AEC.Section11.Claim1110
public import AEC.Section11.PointBasis
public import AEC.Section10.Infra_10_7_s0
public import AEC.Section4.ClosedLevels
public import AEC.Section11.Infra_11_5_a
public import AEC.Section7.Infra_79s_s0_b

@[expose] public section
/-! ### From infra_11_10_li_match -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:654-669
- step: extend a prescribed match of fewer than µ coordinates to a bijection of sets of size µ.
- excerpt: aec.tex 4500 "Both full root complements have size µ, and the prescribed match uses fewer than µ coordinates. Extend that match to a bijection of root complements. ... At nonroot labels extend the prescribed matches of marked coordinates to bijections of the full pieces, whose sizes are µ."
- note: pre-decomposition of `infra_11_10_tb_leaf_iso` (Dec 8).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

/-- A match `a i ↦ b i` of fewer than `µ` points extends to a bijection `A ≃ B` of sets of size
`µ` (aec.tex 4500). -/
theorem infra_11_10_li_match {α β : Type u} {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (A : Set α)
    (B : Set β) (hA : #A = μ) (hB : #B = μ) {ι : Type u} (hι : #ι < μ) (a : ι → α) (b : ι → β)
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B) (hai : Function.Injective a)
    (hbi : Function.Injective b) :
    ∃ e : A ≃ B, ∀ i, (e ⟨a i, ha i⟩ : β) = b i := by
  classical
  -- the matched points of `A` and of `B`, each in bijection with `ι`
  let pA : A → Prop := fun x => ∃ i, a i = x.1
  let pB : B → Prop := fun y => ∃ i, b i = y.1
  let eA : ι ≃ {x : A // pA x} := Equiv.ofBijective (fun i => ⟨⟨a i, ha i⟩, i, rfl⟩)
    ⟨fun i j h => hai (congrArg (fun x : {x : A // pA x} => x.1.1) h),
      fun ⟨x, i, hi⟩ => ⟨i, Subtype.ext (Subtype.ext hi)⟩⟩
  let eB : ι ≃ {y : B // pB y} := Equiv.ofBijective (fun i => ⟨⟨b i, hb i⟩, i, rfl⟩)
    ⟨fun i j h => hbi (congrArg (fun y : {y : B // pB y} => y.1.1) h),
      fun ⟨y, i, hi⟩ => ⟨i, Subtype.ext (Subtype.ext hi)⟩⟩
  -- "Both full ... have size µ, and the prescribed match uses fewer than µ coordinates": the
  -- unmatched remainders both have size µ.
  have hAinf : Infinite A := Cardinal.infinite_iff.mpr (hA ▸ hμ)
  have hBinf : Infinite B := Cardinal.infinite_iff.mpr (hB ▸ hμ)
  have hcA : #{x : A // ¬ pA x} = μ := by
    have h := Cardinal.mk_compl_of_infinite {x : A | pA x}
      (by rw [hA]; exact (Cardinal.mk_congr eA.symm).trans_lt hι)
    exact h.trans hA
  have hcB : #{y : B // ¬ pB y} = μ := by
    have h := Cardinal.mk_compl_of_infinite {y : B | pB y}
      (by rw [hB]; exact (Cardinal.mk_congr eB.symm).trans_lt hι)
    exact h.trans hB
  obtain ⟨eC⟩ : Nonempty ({x : A // ¬ pA x} ≃ {y : B // ¬ pB y}) :=
    Cardinal.eq.mp (hcA.trans hcB.symm)
  refine ⟨(Equiv.sumCompl pA).symm.trans
    ((Equiv.sumCongr (eA.symm.trans eB) eC).trans (Equiv.sumCompl pB)), fun i => ?_⟩
  have hp : pA ⟨a i, ha i⟩ := ⟨i, rfl⟩
  simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hp, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.sumCompl_apply_inl]
  have : eA.symm ⟨⟨a i, ha i⟩, hp⟩ = i := eA.symm_apply_eq.mpr rfl
  rw [this]
  rfl

end
end AEC
end

/-! ### From infra_11_10_orbit_bound -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:661-669
- step: The parameter-orbit bound of Lemma 6.1, applied to the working scheme, is χ at these arities, a contradiction.
- excerpt: aec.tex 4502 "The parameter-orbit bound of Lemma 6.1, applied to the working scheme, is χ at these arities, a contradiction."; 4490 "Choose a cardinal χ < µ large enough for the orbit bound at arity |f|, for the finite tuple lengths, and for the template labels, with χ^{|f|+ℵ₀} = χ".
- note: restated Dec 8 (interpretation, not a repair): orbits are `D`-diagrams of the working scheme `G_L` over the reserved parameters, at an eligible level of the scheme; `χ` exceeds the template labels plus the arity (Lemma 6.1's `χ > b + σ`). It is Lemma 6.1 for the scheme (`general_lemma_6_1_scheme`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Lemma 6.1 in `G_L`: over at most `χ` reserved parameters the images of `f` in `U` have at
most `χ` diagrams. `Pd` is the scheme's presentation (Definition 5.2(2)); its labels are the
"template labels" of aec.tex 4490. -/
theorem infra_11_10_orbit_bound {S : SystemShape.{u}} {K : AbstractElementaryClass.{u}}
    (W : WorkingScheme K S) (Pd : TermPresentationData W) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) {sc : TreeScale μ}
    (hlab : #(Σ v, Pd.fs.Lab v) + sc.σ < sc.χ) {ι : Type u} (hι : #ι ≤ sc.σ)
    (F : OrbitFamily W hμ sc ι) :
    ∃ reps : Set (ι → Occurrence K S (W.asSystem hμ F.U)), #reps ≤ sc.χ ∧
      ∀ xs, ∃ ys ∈ reps, W.DiagramEq (X := F.U) (Y := F.U) (Sum.elim xs F.param)
        (Sum.elim ys F.param) :=
  general_lemma_6_1_scheme W Pd sc.σ sc.χ _ sc.sigma_inf sc.chi_pow hlab le_rfl μ hμ sc.chi_lt
    F.U hι F.paramCard F.param

end
end AEC
end

/-! ### From infra_11_10_sep_bridge -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:606-610
- step: a same-level amalgam in the working scheme `G_L` identifying the fresh tuples is a common type in `G_L` (the converse reading of "different types" in the bounded-testing step).
- excerpt: aec.tex 4488 "suppose two finite jointly fresh tuples b^0, b^1 have different types over X. Bounded testing gives a bounded tuple f from X such that D(f, b^0) ≠ D(f, b^1)."; 4338 Definition 11.1 (arrows of `G_L`); 4426 Proposition 11.7 "with its actual system isomorphisms and its arrows from Definition 11.1".
- note: interpretation, not a repair (Dec 8): permitted arrows of the scheme are the arrows of Definition 11.1 (`GLSchemeBase.permitted_iff`); objects of the scheme at `μ` are uniform at `μ` (`GLSchemeBase.uniform`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- A cast of the vertex index is invisible in the total space of coordinates. -/
theorem sepb_sigma_cast {n : ℕ} {L : Set (Finset (Fin n))} {Y : GeometricSystem K n L}
    {a b : Finset (Fin n)} (p : a = b) (z : (Y.vertex a).carrier) :
    (⟨b, castCarrier p z⟩ : Σ s, (Y.vertex s).carrier) = ⟨a, z⟩ := by
  subst p
  rfl

/-- A vertexwise map commutes with a cast of the vertex index, in the total space. -/
theorem sepb_sigma_cast_map {n : ℕ} {L : Set (Finset (Fin n))} {Y Z : GeometricSystem K n L}
    (φ : ∀ t, (Y.vertex t).carrier → (Z.vertex t).carrier)
    {a b : Finset (Fin n)} (p : a = b) (z : (Y.vertex a).carrier) :
    (⟨b, φ b (castCarrier p z)⟩ : Σ s, (Z.vertex s).carrier) = ⟨a, φ a z⟩ := by
  subst p
  rfl

/-- Reading a scheme arrow through faces that agree with a vertexwise map `φ`. -/
theorem sepb_read {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {hν : ν ∈ W.eligible} {Y : W.Object μ hμ} {Z : W.Object ν hν} {n : ℕ}
    {L : Set (Finset (Fin n))} {Gy Gz : GeometricSystem K n L}
    (FY : SchemeFace W hμ Y Gy) (FZ : SchemeFace W hν Z Gz)
    (sf : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hν Z))
    (φ : ∀ t, (Gy.vertex t).carrier → (Gz.vertex t).carrier)
    (hag : ∀ v, ∃ h : FY.vertex v = FZ.vertex v, ∀ x,
      FZ.carrier v (sf.onVertex v x) = castCarrier h (φ (FY.vertex v) (FY.carrier v x)))
    (w : S.Vertex) (y : ((W.asSystem hμ Y).obj w).carrier) :
    (⟨FZ.vertex w, FZ.carrier w (sf.onVertex w y)⟩ : Σ s, (Gz.vertex s).carrier) =
      ⟨FY.vertex w, φ _ (FY.carrier w y)⟩ := by
  obtain ⟨h, E⟩ := hag w
  rw [E]
  exact sepb_sigma_cast h _

/-- An amalgam at level `μ` in the working scheme `G_L` of two scheme arrows `X → Y0`, `X → Y1`
(read through their faces as the geometric arrows `g0`, `g1`) which identifies the two fresh
tuples is a common pointed geometric type at `μ` (`SamePointedGeometricType`). -/
theorem infra_11_10_sep_bridge {W : WorkingScheme K S} {D : MinimalTypeData K} {n : ℕ}
    {L : Set (Finset (Fin n))} (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} (X Y0 Y1 top : W.Object μ hμ)
    (sf0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y0))
    (sf1 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y1))
    (g0 : GeometricArrow K (Gb.G X) (Gb.G Y0)) (g1 : GeometricArrow K (Gb.G X) (Gb.G Y1))
    (hag0 : SchemeFacesAgree g0 sf0 (Gb.F X) (Gb.F Y0))
    (hag1 : SchemeFacesAgree g1 sf1 (Gb.F X) (Gb.F Y1))
    (t0 : SystemArrow K S (W.asSystem hμ Y0) (W.asSystem hμ top))
    (t1 : SystemArrow K S (W.asSystem hμ Y1) (W.asSystem hμ top))
    (ht0 : W.permitted (X := Y0) (Y := top) t0) (ht1 : W.permitted (X := Y1) (Y := top) t1)
    (hcomm : ∀ v, (t0.onVertex v).comp (sf0.onVertex v) = (t1.onVertex v).comp (sf1.onVertex v))
    {k : ℕ} (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b0 : ∀ i, ((Gb.G Y0).vertex (labs i)).carrier)
    (b1 : ∀ i, ((Gb.G Y1).vertex (labs i)).carrier)
    (hid : ∀ i, t0.mapOcc (freshOcc Gb Y0 labs hlabs b0 i) =
      t1.mapOcc (freshOcc Gb Y1 labs hlabs b1 i)) :
    SamePointedGeometricType D μ (Gb.P Y0) (Gb.P Y1) g0 g1 labs b0 b1 := by
  classical
  obtain ⟨h0, hh0⟩ := (Gb.permitted_iff μ μ hμ hμ Y0 top t0).1 ht0
  obtain ⟨h1, hh1⟩ := (Gb.permitted_iff μ μ hμ hμ Y1 top t1).1 ht1
  let readTop : Occurrence K S (W.asSystem hμ top) → Σ s, ((Gb.G top).vertex s).carrier :=
    fun o => ⟨(Gb.F top).vertex o.1, (Gb.F top).carrier o.1 o.2⟩
  refine ⟨Gb.G top, Gb.P top, Gb.uniform μ hμ top, h0, h1, fun t => ?_, fun i => ?_⟩
  · ext x
    obtain ⟨w, rfl⟩ := (Gb.F X).vertex.surjective t
    obtain ⟨x', rfl⟩ := ((Gb.F X).carrier w).surjective x
    have side : ∀ {Y : W.Object μ hμ}
        (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (g : GeometricArrow K (Gb.G X) (Gb.G Y)) (hag : SchemeFacesAgree g sf (Gb.F X) (Gb.F Y))
        (tt : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ top))
        (hh : PointedSystemMap (Gb.P Y) (Gb.P top))
        (hht : SchemeFacesAgreeP hh tt (Gb.F Y) (Gb.F top)),
        readTop (tt.mapOcc (sf.mapOcc ⟨w, x'⟩)) =
          ⟨(Gb.F X).vertex w, hh.onVertex _ (g.onVertex _ ((Gb.F X).carrier w x'))⟩ := by
      intro Y sf g hag tt hh hht
      refine (sepb_read (Gb.F Y) (Gb.F top) tt (fun t => hh.onVertex t) hht w
        (sf.onVertex w x')).trans ?_
      obtain ⟨h, E⟩ := hag w
      rw [E]
      exact sepb_sigma_cast_map (fun t => hh.onVertex t) h _
    have e := ((side sf0 g0 hag0 t0 h0 hh0).symm.trans
      (congrArg readTop (?_ : t0.mapOcc (sf0.mapOcc ⟨w, x'⟩) =
        t1.mapOcc (sf1.mapOcc ⟨w, x'⟩)))).trans (side sf1 g1 hag1 t1 h1 hh1)
    · exact eq_of_heq (Sigma.mk.inj e).2
    · show (⟨w, (t0.onVertex w).comp (sf0.onVertex w) x'⟩ : Occurrence K S _) =
        ⟨w, (t1.onVertex w).comp (sf1.onVertex w) x'⟩
      rw [hcomm w]
  · have fresh : ∀ {Y : W.Object μ hμ} (b : ∀ i, ((Gb.G Y).vertex (labs i)).carrier)
        (tt : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ top))
        (hh : PointedSystemMap (Gb.P Y) (Gb.P top))
        (hht : SchemeFacesAgreeP hh tt (Gb.F Y) (Gb.F top)),
        readTop (tt.mapOcc (freshOcc Gb Y labs hlabs b ⟨i⟩)) = ⟨labs i, hh.onVertex _ (b i)⟩ := by
      intro Y b tt hh hht
      refine (sepb_read (Gb.F Y) (Gb.F top) tt (fun t => hh.onVertex t) hht
        ((Gb.F Y).vertex.symm (labs i))
        (((Gb.F Y).carrier ((Gb.F Y).vertex.symm (labs i))).symm
          (castCarrier ((Gb.F Y).vertex.apply_symm_apply (labs i)).symm (b i)))).trans ?_
      rw [Equiv.apply_symm_apply ((Gb.F Y).carrier _)]
      exact sepb_sigma_cast_map (fun t => hh.onVertex t) _ _
    have e := ((fresh b0 t0 h0 hh0).symm.trans (congrArg readTop (hid ⟨i⟩))).trans
      (fresh b1 t1 h1 hh1)
    exact eq_of_heq (Sigma.mk.inj e).2

end
end AEC
end

/-! ### From infra_11_10_strong_part -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- step: the strong-limit levels of an eligible subclass form an eligible subclass of it.
- excerpt: aec.tex 4466 "at all sufficiently closed uniform levels µ"; 4490 "2^ϵ ≤ 2^χ < µ"; 2130 Convention 5.3 "closed under suprema of strictly increasing countable sequences".
- note: the tree needs `2^χ < µ` for `χ < µ`, i.e. a strong limit level; a countable supremum of a sequence climbing past `2^{μ_n}` is a strong limit, so the strong limits of an eligible subclass are cofinal in it.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

open FirstOrder Cardinal

/-- The strong limits of an eligible subclass are an eligible subclass of it. -/
theorem infra_11_10_strong_part {E T : Set Cardinal.{u}} (h : EligibleSubclass E T) :
    EligibleSubclass T {μ | μ ∈ T ∧ μ.IsStrongLimit} := by
  classical
  obtain ⟨-, hunb, hsup⟩ := h
  have hle : ∀ (f : ℕ → Cardinal.{u}) n, f n ≤ sSup (Set.range f) := fun f n =>
    le_csSup bddAbove_of_small (Set.mem_range_self n)
  refine ⟨fun μ hμ => hμ.1, fun κ => ?_, ⟨fun f hf hs => ?_⟩⟩
  · -- climb past `2^{μ_n}` at each step; the supremum is a strong limit in `T`
    let g : ℕ → Cardinal.{u} := fun n => Nat.rec (Classical.choose (hunb κ))
      (fun _ c => Classical.choose (hunb (Order.succ ((2 : Cardinal.{u}) ^ c)))) n
    have hgT : ∀ n, g n ∈ T := by
      intro n
      cases n with
      | zero => exact (Classical.choose_spec (hunb κ)).2
      | succ n => exact (Classical.choose_spec (hunb (Order.succ ((2 : Cardinal.{u}) ^ g n)))).2
    have hstep : ∀ n, (2 : Cardinal.{u}) ^ g n < g (n + 1) := fun n =>
      (Order.lt_succ _).trans_le
        (Classical.choose_spec (hunb (Order.succ ((2 : Cardinal.{u}) ^ g n)))).1
    have hmono : StrictMono g :=
      strictMono_nat_of_lt_succ fun n => (cantor _).trans (hstep n)
    refine ⟨sSup (Set.range g), (Classical.choose_spec (hunb κ)).1.trans (hle g 0),
      hsup.sup g hgT hmono, ⟨fun h0 => ?_, fun x hx => ?_⟩⟩
    · have := (hstep 0).trans_le (hle g 1)
      rw [h0] at this
      exact absurd this (by simp)
    · obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (lt_csSup_iff bddAbove_of_small (Set.range_nonempty g)).1 hx
      exact ((power_le_power_left two_ne_zero hn.le).trans_lt (hstep n)).trans_le (hle g (n + 1))
  · refine ⟨hsup.sup f (fun n => (hf n).1) hs, ⟨fun h0 => ?_, fun x hx => ?_⟩⟩
    · exact (hf 0).2.ne_zero (le_antisymm ((hle f 0).trans h0.le) bot_le)
    · obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (lt_csSup_iff bddAbove_of_small (Set.range_nonempty f)).1 hx
      exact ((hf n).2.isStrongPrelimit hn).trans_le (hle f n)

end
end AEC
end

/-! ### From infra_11_10_tb_common -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:634-643
- step: the common system U with reserved coordinates.
- excerpt: aec.tex 4498 "There is a common system U with the same property: present any system and make a rich extension, transporting it over X using categoricity. For each level η < ϵ reserve in U a finite tuple c_η of coordinates with the same labels as the marked tuple at that level. Choose all of these coordinates from complementary pieces over X. Their total number is at most χ."
- note: "the same property" is root complementary rank µ over X_∅ (4496, `GeometricArrow.RootRich`); the reserved coordinates are a jointly fresh list (Definition 11.8: "a sublist of the complementary pieces") indexed by any type of size below µ.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Common system (aec.tex 4498): an extension `U` of `X` at `μ`, root-rich over `X_∅`, with a
jointly fresh list of reserved coordinates of any prescribed labels, fewer than `μ` of them. -/
theorem infra_11_10_tb_common (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (D : MinimalTypeData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (hn : n ≠ 0) (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hSL : μ.IsStrongLimit) (hext : ClassifyExtend D n L μ)
    (hamal0 : ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ)
    (hrich : RichExtensionsAt D n L μ)
    (X : W.Object μ hμ) {ι : Type u} (hι : #ι < μ) (lab : ι → Finset (Fin n))
    (hlab : ∀ i, lab i ∈ L) :
    ∃ (U : W.Object μ hμ) (gU : GeometricArrow K (Gb.G X) (Gb.G U)),
      gU.IsPointed (Gb.P X) (Gb.P U) ∧ gU.RootRich μ ∧
      ∃ mU : ∀ i, ((Gb.G U).vertex (lab i)).carrier, JointlyFreshIndexed gU lab hlab mU := by
  classical
  obtain ⟨Y, PY, g0, hY, hgp0, hgr0⟩ := hrich (Gb.G X) (Gb.P X) (Gb.uniform μ hμ X)
  -- the extension is isomorphic to the face of an object (aec.tex 4428 "every object at an input
  -- level is isomorphic to its presentation"); compose the extension with that isomorphism
  obtain ⟨U, φ, hφp, -, honto⟩ := Gb.realize μ hμ Y PY hY
  obtain ⟨g, hg⟩ := GeometricArrow.exists_comp K (Gb.G X) Y (Gb.G U) g0 φ
  have hgp : g.IsPointed (Gb.P X) (Gb.P U) := by
    intro t
    rw [hg, Language.Embedding.comp_assoc, hgp0 t, hφp t]
  have hgr : g.IsRichExtension μ := GeometricArrow.isRichExtension_comp_iso g0 φ g hg honto hgr0
  -- reserve the coordinates in the complementary pieces, which have size `μ` (Definition 11.8)
  have he : ∀ s (hs : s ∈ L), Nonempty ({i // lab i = s} ↪ g.complementaryPiece s hs) :=
    fun s hs => Cardinal.le_def _ _ |>.mp (((mk_subtype_le _).trans hι.le).trans (hgr s hs).ge)
  let e : ∀ s (hs : s ∈ L), {i // lab i = s} ↪ g.complementaryPiece s hs := fun s hs => (he s hs).some
  let mU : ∀ i, ((Gb.G U).vertex (lab i)).carrier := fun i => (e (lab i) (hlab i) ⟨i, rfl⟩).1
  refine ⟨U, g, hgp, hgr.rootRich, mU,
    ⟨fun s hs => g.complementaryPiece s hs, fun s hs => Set.disjoint_sdiff_right,
      fun s hs => Set.union_sdiff_cancel (g.extends_piece s hs),
      fun i => (e (lab i) (hlab i) ⟨i, rfl⟩).2⟩, ?_⟩
  let ψ : (Σ s : {s // s ∈ L}, {i // lab i = s.1}) → Σ t, ((Gb.G U).vertex t).carrier :=
    fun p => ⟨p.1.1, (e p.1.1 p.1.2 p.2).1⟩
  have hψ : Function.Injective ψ := by
    rintro ⟨⟨s, hs⟩, a⟩ ⟨⟨s', hs'⟩, a'⟩ h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    have := (e s hs).injective (Subtype.ext (eq_of_heq h2))
    subst this
    rfl
  intro i j hij
  have := hψ (a₁ := ⟨⟨lab i, hlab i⟩, ⟨i, rfl⟩⟩) (a₂ := ⟨⟨lab j, hlab j⟩, ⟨j, rfl⟩⟩) hij
  exact congrArg (fun p => p.2.1) this

end
end AEC
end

/-! ### From infra_11_10_tb_engine -/
section
/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:620-643
- step: the transfinite recursion along a branch: the coherent-chain engine with associativity required only for composable arrows.
- excerpt: aec.tex 4494 "Build a tree of extensions of X at level µ. ... At limit nodes take unions along the branch."
- note: copy (Dec 14) of `infra_78_coherent_chain_engine` (AEC/Section7/ChainEngine.lean, same recursion `infra_78_engine`, same proof), REPAIR OF STUB DECOMPOSITION for `infra_11_10_tb_branch`. The only change is that associativity `hassoc` is assumed only for composable arrows (`Arr s t f → Arr t u g → Arr u v h → ...`). The stages of a branch are `TbStage` values and the arrows are tagged with their end stages (`Option (Σ ...)`, with `none` the identity), so composition is only meaningful on composable pairs. The original asks for associativity of all maps, which fails off-domain (handoff of Dec 14).
-/


open Classical

namespace AEC

section
variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
variable {S M : Type*}
variable (s0 : S) (idM : M) (compM : M → M → M) (sop : ι → S → S × M)
    (lop : (k : ι) → (Set.Iio k → S) → (Set.Iio k → Set.Iio k → M) → S × (Set.Iio k → M))

/-- **Generic coherent-chain engine.** From a successor operator `sop` and a limit operator
`lop` (each producing valid arrows when fed a valid chain; `lop` only at limit indices), well-founded recursion yields a
total chain of stages with arrows for all `i ≤ k`, satisfying the arrow, identity and
composition laws, and computed by `sop` at successors and by `lop` at limits. Stages and maps
are non-dependent data (`S`, `M`), so no casts are needed. -/
theorem infra_11_10_tb_engine (Arr : S → S → M → Prop)
    (hArrId : ∀ s, Arr s s idM)
    (hArrComp : ∀ {s t u : S} {f g : M}, Arr s t f → Arr t u g → Arr s u (compM f g))
    (hidr : ∀ f, compM f idM = f)
    (hassoc : ∀ {s t u v : S} {f g h : M}, Arr s t f → Arr t u g → Arr u v h →
      compM (compM f g) h = compM f (compM g h))
    (hsop : ∀ β s, Arr s (sop β s).1 (sop β s).2)
    (hlop : ∀ (k : ι), ¬ IsMin k → (¬ ∃ β, β ⋖ k) →
      ∀ (cf : Set.Iio k → S) (mf : Set.Iio k → Set.Iio k → M),
      (∀ i j, i ≤ j → Arr (cf i) (cf j) (mf i j)) → (∀ i, mf i i = idM) →
      (∀ i j l, i ≤ j → j ≤ l → mf i l = compM (mf i j) (mf j l)) →
      (∀ j, Arr (cf j) (lop k cf mf).1 ((lop k cf mf).2 j)) ∧
      (∀ i j, i ≤ j → compM (mf i j) ((lop k cf mf).2 j) = (lop k cf mf).2 i)) :
    (∀ i k, i ≤ k → Arr (infra_78_engineObj s0 idM compM sop lop i)
      (infra_78_engineObj s0 idM compM sop lop k) (infra_78_engineMap s0 idM compM sop lop i k)) ∧
    (∀ k, infra_78_engineMap s0 idM compM sop lop k k = idM) ∧
    (∀ i j k, i ≤ j → j ≤ k → infra_78_engineMap s0 idM compM sop lop i k =
      compM (infra_78_engineMap s0 idM compM sop lop i j)
        (infra_78_engineMap s0 idM compM sop lop j k)) := by
  set c := infra_78_engineObj s0 idM compM sop lop with hc
  set m := infra_78_engineMap s0 idM compM sop lop with hm
  have key : ∀ k, (∀ i, i ≤ k → Arr (c i) (c k) (m i k)) ∧ m k k = idM ∧
      (∀ i j, i ≤ j → j ≤ k → m i k = compM (m i j) (m j k)) := by
    intro k
    induction k using WellFoundedLT.induction with
    | _ k IH =>
    by_cases hs : ∃ β, β ⋖ k
    · obtain ⟨β, hβ⟩ := hs
      obtain ⟨hck, hmk⟩ := infra_78_engine_succ_eq s0 idM compM sop lop hβ
      simp only [← hc, ← hm] at hck hmk
      have hle : ∀ i, i < k → i ≤ β := fun i hi => hβ.le_of_lt hi
      have hkk : m k k = idM := by rw [hmk]; simp
      refine ⟨fun i hi => ?_, hkk, fun i j hij hjk => ?_⟩
      · rcases hi.lt_or_eq with hi | rfl
        · rw [hmk, ite_eq_left hi, hck]
          exact hArrComp ((IH β hβ.lt).1 i (hle i hi)) (hsop _ _)
        · rw [hkk]; exact hArrId _
      · rcases hjk.lt_or_eq with hjk | rfl
        · rw [hmk i, hmk j, ite_eq_left (hij.trans_lt hjk), ite_eq_left hjk,
            (IH β hβ.lt).2.2 i j hij (hle j hjk),
            hassoc ((IH j ((hle j hjk).trans_lt hβ.lt)).1 i hij) ((IH β hβ.lt).1 j (hle j hjk))
              (hsop β (c β))]
        · rw [hkk, hidr]
    by_cases hmin : IsMin k
    · obtain ⟨hck, hmk⟩ := infra_78_engine_min_eq s0 idM compM sop lop hmin
      simp only [← hc, ← hm] at hck hmk
      have hkk : m k k = idM := hmk k
      refine ⟨fun i hi => ?_, hkk, fun i j hij hjk => ?_⟩
      · obtain rfl := le_antisymm hi (hmin hi); rw [hkk]; exact hArrId _
      · obtain rfl := le_antisymm hjk (hmin hjk)
        rw [hkk, hidr]
    obtain ⟨hck, hmk⟩ := infra_78_engine_lim_eq s0 idM compM sop lop hmin hs
    simp only [← hc, ← hm] at hck hmk
    have hkk : m k k = idM := by rw [hmk]; simp
    obtain ⟨hA, hC⟩ := hlop k hmin hs (fun j => c j.1) (fun i j => m i.1 j.1)
      (fun i j hij => (IH j.1 j.2).1 i.1 hij) (fun i => (IH i.1 i.2).2.1)
      (fun i j l hij hjl => (IH l.1 l.2).2.2 i.1 j.1 hij hjl)
    refine ⟨fun i hi => ?_, hkk, fun i j hij hjk => ?_⟩
    · rcases hi.lt_or_eq with hi | rfl
      · rw [hmk, dite_eq_left hi, hck]; exact hA ⟨i, hi⟩
      · rw [hkk]; exact hArrId _
    · rcases hjk.lt_or_eq with hjk | rfl
      · rw [hmk i, hmk j, dite_eq_left (hij.trans_lt hjk), dite_eq_left hjk]
        exact (hC ⟨i, hij.trans_lt hjk⟩ ⟨j, hjk⟩ hij).symm
      · rw [hkk, hidr]
  exact ⟨fun i k hik => (key k).1 i hik, fun k => (key k).2.1,
    fun i j k hij hjk => (key k).2.2 i j hij hjk⟩

end

end AEC
end

/-! ### From infra_11_10_zero_lift -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes
- source: source/openai-tex/build/sections/11-geometric-systems.tex:598-608
- step: Types in the pointed scheme over a whole pointed base are the underlying K-types: an amalgam or type identification over that base already fixes the point.
- reading: on zero axes an arrow of `G_∅` is a pointed strong embedding for which some basis of
  the domain's point set extends to a basis of the codomain's (aec.tex 4338). A K-amalgam of the
  roots over `X_∅` carries the copy of `M₀` (it commutes with `f₀, f₁`, which fix the point), so
  it is a pointed model; with a basis of its point set it is a pointed zero-axis system, and both
  maps are arrows of `G_∅` (Lemma 11.4: independent images extend to bases).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_10_zero_lift (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (hn : n = 0)
    (X Y0 Y1 : GeometricSystem K n L) (PX : X.IsPointed D) (P0 : Y0.IsPointed D)
    (P1 : Y1.IsPointed D) (f0 : GeometricArrow K X Y0) (f1 : GeometricArrow K X Y1)
    (hf0 : f0.IsPointed PX P0) (hf1 : f1.IsPointed PX P1)
    (hc0 : ∀ t, D.lam0 ≤ Model.card (Y0.vertex t)) (hc1 : ∀ t, D.lam0 ≤ Model.card (Y1.vertex t))
    {μ : Cardinal.{u}} (hY0 : Y0.UniformAt μ)
    {k : ℕ} (labs : Fin k → Finset (Fin n))
    (b0 : ∀ i, (Y0.vertex (labs i)).carrier) (b1 : ∀ i, (Y1.vertex (labs i)).carrier)
    (N : Model K.τ) (h0 : ∀ t, Language.Embedding K.τ (Y0.vertex t).carrier N.carrier)
    (h1 : ∀ t, Language.Embedding K.τ (Y1.vertex t).carrier N.carrier)
    (hN : K.Mem N) (hh0 : ∀ t, K.Strong (h0 t)) (hh1 : ∀ t, K.Strong (h1 t))
    (hcomm : ∀ t, (h0 t).comp (f0.onVertex t) = (h1 t).comp (f1.onVertex t))
    (hb : ∀ i, h0 (labs i) (b0 i) = h1 (labs i) (b1 i)) (hcN : Model.card N ≤ μ) :
    SamePointedGeometricType D μ P0 P1 f0 f1 labs b0 b1 := by
  classical
  subst hn
  have hsub : ∀ s t : Finset (Fin 0), s = t := fun s t => Subsingleton.elim s t
  have hL0 : (∅ : Finset (Fin 0)) ∈ L := hL.empty_mem
  let u : Finset (Fin 0) := Finset.univ
  let c : Language.Embedding K.τ D.M0.carrier N.carrier := (h0 u).comp (P0.copy u)
  have hc : K.Strong c := K.strong_trans _ _ (P0.copy_strong u) (hh0 u)
  have hcardN : D.lam0 ≤ Model.card N :=
    (hc0 u).trans (Cardinal.mk_le_of_injective (h0 u).injective)
  have hc1eq : (h1 u).comp (P1.copy u) = c := by
    have e0 := hf0 u
    have e1 := hf1 u
    have e := hcomm u
    show (h1 u).comp (P1.copy u) = (h0 u).comp (P0.copy u)
    rw [← e0, ← e1]
    ext x
    exact DFunLike.congr_fun e.symm (PX.copy u x)
  -- the images of the named pieces are finitely independent in `N`
  have himg : ∀ (Y : GeometricSystem K 0 L) (P : Y.IsPointed D)
      (h : ∀ t, Language.Embedding K.τ (Y.vertex t).carrier N.carrier),
      (∀ t, K.Strong (h t)) → (∀ t, D.lam0 ≤ Model.card (Y.vertex t)) →
      (h u).comp (P.copy u) = c →
      ∀ F : Set N.carrier, F.Finite →
        F ⊆ {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ Y.piece s hs ∧ h s z = y} →
        pointIndep D N c F := by
    intro Y P h hh hcY hcopy F hF hFsub
    let F0 : Set (Y.vertex u).carrier := (h u) ⁻¹' F
    have hF0 : F0.Finite := hF.preimage (h u).injective.injOn
    have hF0sub : F0 ⊆ {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ Y.piece s hs ∧
        Y.le (Finset.subset_univ s) z = y} := by
      intro z hz
      obtain ⟨s, hs, z', hz', hzz⟩ := hFsub hz
      obtain rfl : s = u := hsub s u
      have hz'' : z' = z := (h u).injective hzz
      subst hz''
      refine ⟨_, hs, z', hz', ?_⟩
      rw [show Y.le (Finset.subset_univ _) = Language.Embedding.refl K.τ _ from Y.le_refl _]
      rfl
    obtain ⟨ys, hI, hys⟩ := P.piece_indep F0 hF0 hF0sub
    have hI' := infra_10_7_image K D hD (Y.vertex u) N (P.copy u) (h u) (Y.inK u) hN
      (P.copy_strong u) (hh u) (hcY u) hls0 ys hI
    rw [hcopy] at hI'
    refine ⟨ys.map (h u), hI', fun z => ?_⟩
    constructor
    · intro hz
      obtain ⟨s, hs, z', hz', rfl⟩ := hFsub hz
      obtain rfl : s = u := hsub s u
      exact List.mem_map.mpr ⟨z', (hys z').mp hz, rfl⟩
    · intro hz
      obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
      exact (hys z').mpr hz'
  obtain ⟨Q0, hAQ0, hQ0, hspan0⟩ := exists_point_basis K D hD N c hN hc hcardN hls0
    {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ Y0.piece s hs ∧ h0 s z = y}
    (fun F hF hFs => himg Y0 P0 h0 hh0 hc0 rfl F hF hFs)
  obtain ⟨Q1, hAQ1, hQ1, hspan1⟩ := exists_point_basis K D hD N c hN hc hcardN hls0
    {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ Y1.piece s hs ∧ h1 s z = y}
    (fun F hF hFs => himg Y1 P1 h1 hh1 hc1 hc1eq F hF hFs)
  have hlow : ∀ (Q : Set N.carrier) (t : Finset (Fin 0)),
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ Q ∧
        (Language.Embedding.refl K.τ N.carrier) z = y} = Q := by
    intro Q t
    ext y
    constructor
    · rintro ⟨s, hs, hst, z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨∅, hL0, Finset.empty_subset t, y, hy, rfl⟩
  let Z : GeometricSystem K 0 L := {
    admissible := hL
    level := μ
    vertex := fun _ => N
    inK := fun _ => hN
    le := fun _ => Language.Embedding.refl K.τ N.carrier
    le_strong := fun _ => K.strong_refl N hN
    le_refl := fun _ => rfl
    le_trans := fun _ _ => by ext; rfl
    indep := fun _ => pointIndep D N c
    inP := fun _ => {x | InPointSet D N c x}
    piece := fun _ _ => Q0
    pieceRank := fun _ _ => #Q0
    piece_card := fun _ _ => rfl
    span := fun t => by
      show {x | InPointSet D N c x} = PointClosureOf (pointIndep D N c)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ Q0 ∧
          (Language.Embedding.refl K.τ N.carrier) z = y}
      rw [hlow Q0 t]
      exact hspan0 }
  let PZ : Z.IsPointed D := {
    copy := fun _ => c
    copy_strong := fun _ => hc
    copy_delta := fun _ =>
      D.Delta_strong _ _ _ _ (Y0.inK u) hN (hh0 u) (P0.copy_delta u)
    root_diagram := D.HasDiagram_strong _ _ _ _ (Y0.inK u) hN (hh0 u) (P0.diagram u)
    copy_comm := fun _ => by ext; rfl
    inP_eq := fun _ => rfl
    indep_eq := fun _ _ => Iff.rfl
    piece_disjoint := fun s _ t _ hst => absurd (hsub s t) hst
    piece_indep := fun F hF hFs => hQ0 F hF (by
      intro y hy
      obtain ⟨s, hs, z, hz, rfl⟩ := hFs hy
      exact hz) }
  have wit : ∀ Q : Set N.carrier,
      (∀ F : Set N.carrier, F.Finite → F ⊆ Q → pointIndep D N c F) →
      {x | InPointSet D N c x} = PointClosureOf (pointIndep D N c) Q →
      Z.IsWitnessingPartition (fun _ _ => Q) := by
    intro Q hQ hspan
    refine ⟨fun s _ t _ hst => absurd (hsub s t) hst, fun F hF hFs => hQ F hF ?_, fun t => ?_⟩
    · intro y hy
      obtain ⟨s, hs, z, hz, rfl⟩ := hFs hy
      exact hz
    · show {x | InPointSet D N c x} = PointClosureOf (pointIndep D N c)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ Q ∧
          (Language.Embedding.refl K.τ N.carrier) z = y}
      rw [hlow Q t]
      exact hspan
  let g0 : PointedSystemMap P0 PZ := {
    onVertex := h0
    onVertex_strong := hh0
    comm := by
      intro s t h
      obtain rfl : s = t := hsub s t
      ext x
      show h0 _ (Y0.le h x) = h0 _ x
      rw [show Y0.le h = Language.Embedding.refl K.τ _ from Y0.le_refl _]
      rfl
    pointed := by
      intro t
      obtain rfl : t = u := hsub t u
      rfl
    extends_witness := ⟨Y0.piece, fun _ _ => Q0, P0.piece_witnessing, wit Q0 hQ0 hspan0,
      fun s hs => by
        rintro _ ⟨z, hz, rfl⟩
        exact hAQ0 ⟨s, hs, z, hz, rfl⟩⟩ }
  let g1 : PointedSystemMap P1 PZ := {
    onVertex := h1
    onVertex_strong := hh1
    comm := by
      intro s t h
      obtain rfl : s = t := hsub s t
      ext x
      show h1 _ (Y1.le h x) = h1 _ x
      rw [show Y1.le h = Language.Embedding.refl K.τ _ from Y1.le_refl _]
      rfl
    pointed := by
      intro t
      obtain rfl : t = u := hsub t u
      exact hc1eq
    extends_witness := ⟨Y1.piece, fun _ _ => Q1, P1.piece_witnessing, wit Q1 hQ1 hspan1,
      fun s hs => by
        rintro _ ⟨z, hz, rfl⟩
        exact hAQ1 ⟨s, hs, z, hz, rfl⟩⟩ }
  -- `Z` is uniform at `μ`: its piece contains the image of `Y0`'s piece (rank `μ`) and lies in
  -- `N`, of size at most `μ` (aec.tex 4316 "At an eligible uniform level µ, all vertices have
  -- size µ").
  have hQ0card : #Q0 = μ := by
    refine le_antisymm ((Cardinal.mk_set_le Q0).trans hcN) ?_
    have hpc := Y0.piece_card ∅ hL0
    rw [hY0.2 ∅ hL0] at hpc
    rw [← hpc]
    refine Cardinal.mk_le_of_injective (f := fun z : Y0.piece ∅ hL0 =>
      (⟨h0 ∅ z.1, hAQ0 ⟨∅, hL0, z.1, z.2, rfl⟩⟩ : Q0)) ?_
    intro a b hab
    exact Subtype.ext ((h0 ∅).injective (congrArg Subtype.val hab))
  have hZu : Z.UniformAt μ := ⟨rfl, fun _ _ => hQ0card⟩
  exact ⟨Z, PZ, hZu, g0, g1, hcomm, hb⟩

end
end AEC
end

/-! ### From infra_11_10_zero_shrink -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes
- source: source/openai-tex/build/sections/11-geometric-systems.tex:600-603
- step: the K-amalgam identifying the two tuples is read at the level: a Löwenheim–Skolem hull of
  the two images is a strong submodel of size at most `µ` through which both maps factor.
- excerpt: aec.tex 4486 "Types in the pointed scheme over a whole pointed base are the underlying
  K-types: an amalgam or type identification over that base already fixes the point."; 4316 "At an
  eligible uniform level µ, all vertices have size µ."
- reading (interpretation, not a repair): the type of Claim 11.10 is a type of `G_L` at the level
  `µ` (`SamePointedGeometricType`), so the underlying K-amalgam is cut down to size `µ` by the
  Löwenheim–Skolem axiom and coherence before it is pieced.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_10_zero_shrink (K : AbstractElementaryClass.{u}) {n : ℕ}
    {L : Set (Finset (Fin n))} (X Y0 Y1 : GeometricSystem K n L)
    (f0 : GeometricArrow K X Y0) (f1 : GeometricArrow K X Y1)
    {k : ℕ} (labs : Fin k → Finset (Fin n))
    (b0 : ∀ i, (Y0.vertex (labs i)).carrier) (b1 : ∀ i, (Y1.vertex (labs i)).carrier)
    {μ : Cardinal.{u}} (hls : lsNumber K ≤ μ)
    (hc0 : ∀ t, Model.card (Y0.vertex t) ≤ μ) (hc1 : ∀ t, Model.card (Y1.vertex t) ≤ μ)
    (N : Model K.τ) (h0 : ∀ t, Language.Embedding K.τ (Y0.vertex t).carrier N.carrier)
    (h1 : ∀ t, Language.Embedding K.τ (Y1.vertex t).carrier N.carrier)
    (hN : K.Mem N) (hh0 : ∀ t, K.Strong (h0 t)) (hh1 : ∀ t, K.Strong (h1 t))
    (hcomm : ∀ t, (h0 t).comp (f0.onVertex t) = (h1 t).comp (f1.onVertex t))
    (hb : ∀ i, h0 (labs i) (b0 i) = h1 (labs i) (b1 i)) :
    ∃ (N' : Model K.τ) (h0' : ∀ t, Language.Embedding K.τ (Y0.vertex t).carrier N'.carrier)
      (h1' : ∀ t, Language.Embedding K.τ (Y1.vertex t).carrier N'.carrier),
      K.Mem N' ∧ (∀ t, K.Strong (h0' t)) ∧ (∀ t, K.Strong (h1' t)) ∧
      (∀ t, (h0' t).comp (f0.onVertex t) = (h1' t).comp (f1.onVertex t)) ∧
      (∀ i, h0' (labs i) (b0 i) = h1' (labs i) (b1 i)) ∧ Model.card N' ≤ μ := by
  classical
  have hω : ℵ₀ ≤ μ := (hasLSTBound_lsNumber K).1.trans hls
  let A : Set N.carrier :=
    ⋃ t : ULift.{u} (Finset (Fin n)), (Set.range (h0 t.down) ∪ Set.range (h1 t.down))
  have hA : #A ≤ μ := by
    refine (Cardinal.mk_iUnion_le
      (fun t : ULift.{u} (Finset (Fin n)) =>
        (Set.range (h0 t.down) ∪ Set.range (h1 t.down) : Set N.carrier))).trans ?_
    have hfin : #(ULift.{u} (Finset (Fin n))) ≤ μ := (Cardinal.lt_aleph0_of_finite _).le.trans hω
    have hsup : (⨆ t : ULift.{u} (Finset (Fin n)),
        #(↥(Set.range (h0 t.down) ∪ Set.range (h1 t.down)))) ≤ μ :=
      ciSup_le' fun t => (Cardinal.mk_union_le _ _).trans
        (Cardinal.add_le_of_le hω (Cardinal.mk_range_le.trans (hc0 t.down))
          (Cardinal.mk_range_le.trans (hc1 t.down)))
    exact (mul_le_mul' hfin hsup).trans (Cardinal.mul_eq_self hω).le
  obtain ⟨N', e, hN', he, hAe, hcard⟩ := (hasLSTBound_lsNumber K).2.2 N hN A
  have himg0 : ∀ t (y : (Y0.vertex t).carrier), ∃ z, e z = h0 t y := fun t y =>
    hAe _ (Set.mem_iUnion.2 ⟨ULift.up t, Or.inl ⟨y, rfl⟩⟩)
  have himg1 : ∀ t (y : (Y1.vertex t).carrier), ∃ z, e z = h1 t y := fun t y =>
    hAe _ (Set.mem_iUnion.2 ⟨ULift.up t, Or.inr ⟨y, rfl⟩⟩)
  refine ⟨N', fun t => factorEmbedding (h0 t) e (himg0 t),
    fun t => factorEmbedding (h1 t) e (himg1 t), hN',
    fun t => strong_factorEmbedding (h0 t) e (hh0 t) he (himg0 t),
    fun t => strong_factorEmbedding (h1 t) e (hh1 t) he (himg1 t), fun t => ?_, fun i => ?_,
    hcard.trans (Cardinal.add_le_of_le hω hA hls)⟩
  · ext x
    apply e.injective
    simp only [Language.Embedding.comp_apply, factorEmbedding_apply]
    exact DFunLike.congr_fun (hcomm t) x
  · apply e.injective
    simp only [factorEmbedding_apply]
    exact hb i

end
end AEC
end

/-! ### From infra_11_10_li_root -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:645-654
- step: the root isomorphism W_∅ ≃ U_∅ over X_∅ from the second assertion for zero axes.
- excerpt: aec.tex 4500 "For a leaf W, its root marked coordinates and those in U are independent over P(X_∅). Both full root complements have size µ, and the prescribed match uses fewer than µ coordinates. Extend that match to a bijection of root complements. The already proved second assertion for zero axes gives an isomorphism W_∅ ≃ U_∅ over X_∅ carrying all root marked coordinates correctly."
- note: pre-decomposition of `infra_11_10_tb_leaf_iso` (Dec 8). The zero-axis systems are the restrictions of X, W, U to the empty set of axes (Lemma 11.5, 4364 "Restriction to any subset of axes preserves systems and arrows"); `hamal0` is the second assertion for zero axes (4549-4557). Interpretation, not a repair: the restriction is pointed under the standing Section 11 threshold `lsNumber K ≤ λ₀` (4316 "All model sizes exceed the threshold of Corollary 10.10"; the hypothesis of Lemmas 11.4 and 11.5 and of `claim_11_10`), threaded through `infra_11_10_tb_leaf_iso`, `infra_11_10_tree_leaves`, `infra_11_10_tree` from `infra_11_10_remaining`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Root isomorphism of two root-rich leaves over `X_∅`, carrying the root marked coordinates
(aec.tex 4500). -/
theorem infra_11_10_li_root (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hamal0 : ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ)
    (X V U : W.Object μ hμ) (gV : GeometricArrow K (Gb.G X) (Gb.G V))
    (gU : GeometricArrow K (Gb.G X) (Gb.G U))
    (hpV : gV.IsPointed (Gb.P X) (Gb.P V)) (hpU : gU.IsPointed (Gb.P X) (Gb.P U))
    (hrV : gV.RootRich μ) (hrU : gU.RootRich μ)
    {ι : Type u} (hι : #ι < μ) (lab : ι → Finset (Fin n)) (hlab : ∀ i, lab i ∈ L)
    (mV : ∀ i, ((Gb.G V).vertex (lab i)).carrier) (mU : ∀ i, ((Gb.G U).vertex (lab i)).carrier)
    (hfV : JointlyFreshIndexed gV lab hlab mV) (hfU : JointlyFreshIndexed gU lab hlab mU) :
    ∃ e0 : ((Gb.G V).vertex ∅).carrier ≃[K.τ] ((Gb.G U).vertex ∅).carrier,
      (∀ a, e0 ((Gb.P V).copy ∅ a) = (Gb.P U).copy ∅ a) ∧
      (∀ x, e0 (gV.onVertex ∅ x) = gU.onVertex ∅ x) ∧
      ∀ i (h : lab i = ∅), e0 (castCarrier h (mV i)) = castCarrier h (mU i) := by
  classical
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  -- the restriction to no axes (Lemma 11.5, aec.tex 4364, 4371)
  let ι0 : Fin 0 ↪o Fin n := OrderEmbedding.ofIsEmpty
  have hfam : restrictFamily ι0 L = ({∅} : Set (Finset (Fin 0))) := by
    ext s
    obtain rfl : s = ∅ := Finset.eq_empty_of_isEmpty s
    simp only [restrictFamily, Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
    exact hL.empty_mem
  have hA : Admissible 0 (restrictFamily ι0 L) := hfam ▸ Admissible.nil
  rw [← hfam] at hamal0
  have hcard : ∀ (Y : W.Object μ hμ) t, D.lam0 ≤ Model.card ((Gb.G Y).vertex t) := by
    intro Y t
    rw [← D.card_eq]
    exact Cardinal.mk_le_of_injective ((Gb.P Y).copy t).injective
  let R : W.Object μ hμ → GeometricSystem K 0 (restrictFamily ι0 L) := fun Y =>
    (Gb.G Y).restrictAxes ι0 hA
  let PR : ∀ Y, (R Y).IsPointed D := fun Y => (Gb.P Y).restrictAxes hD hls0 (hcard Y) ι0 hA
  have hUR : ∀ Y, (R Y).UniformAt μ := fun Y =>
    ⟨(Gb.uniform μ hμ Y).1, fun s hs => (Gb.uniform μ hμ Y).2 _ _⟩
  let rg : ∀ {Y Z : W.Object μ hμ}, GeometricArrow K (Gb.G Y) (Gb.G Z) →
      GeometricArrow K (R Y) (R Z) := fun g =>
    { onVertex := fun s => g.onVertex _
      onVertex_strong := fun s => g.onVertex_strong _
      comm := fun h => g.comm _
      extends_piece := fun s hs => g.extends_piece _ hs
      indep_image := fun t S => g.indep_image _ S }
  -- the root complements
  let CV : ∀ s, s ∈ restrictFamily ι0 L → Set ((R V).vertex s).carrier := fun s hs =>
    (R V).piece s hs \ (rg gV).onVertex s '' (R X).piece s hs
  let CU : ∀ s, s ∈ restrictFamily ι0 L → Set ((R U).vertex s).carrier := fun s hs =>
    (R U).piece s hs \ (rg gU).onVertex s '' (R X).piece s hs
  have hext : ∀ {Y : W.Object μ hμ} (g : GeometricArrow K (Gb.G X) (Gb.G Y)),
      IsPieceExtension (rg g) (fun s hs => (R Y).piece s hs \ (rg g).onVertex s '' (R X).piece s hs) := by
    intro Y g s hs
    refine ⟨Set.disjoint_sdiff_right, ?_⟩
    exact Set.union_sdiff_cancel ((rg g).extends_piece s hs)
  -- "Extend that match to a bijection of root complements."
  have mem_cast : ∀ {Y : W.Object μ hμ} (Q : ∀ t, t ∈ L → Set ((Gb.G Y).vertex t).carrier)
      {s t : Finset (Fin n)} (h : s = t) (hs : s ∈ L) (ht : t ∈ L) (x : ((Gb.G Y).vertex s).carrier),
      x ∈ Q s hs → castCarrier h x ∈ Q t ht := by
    intro Y Q s t h; subst h; intro hs ht x hx; exact hx
  have sig_cast : ∀ {Y : W.Object μ hμ} {s t : Finset (Fin n)} (h : s = t)
      (x : ((Gb.G Y).vertex s).carrier),
      (⟨t, castCarrier h x⟩ : Σ r, ((Gb.G Y).vertex r).carrier) = ⟨s, x⟩ := by
    intro Y s t h; subst h; intro x; rfl
  have memC : ∀ {Y : W.Object μ hμ} (g : GeometricArrow K (Gb.G X) (Gb.G Y))
      (m : ∀ i, ((Gb.G Y).vertex (lab i)).carrier), JointlyFreshIndexed g lab hlab m →
      ∀ i, m i ∈ (Gb.G Y).piece (lab i) (hlab i) \ g.onVertex (lab i) '' (Gb.G X).piece (lab i) (hlab i) := by
    intro Y g m hm i
    obtain ⟨⟨extra, hdis, hun, hin⟩, -⟩ := hm
    refine ⟨?_, fun hx => Set.disjoint_left.mp (hdis _ _) hx (hin i)⟩
    rw [← hun]; exact Or.inr (hin i)
  have hcardC : ∀ {Y : W.Object μ hμ} (g : GeometricArrow K (Gb.G X) (Gb.G Y)), g.RootRich μ →
      ∀ s (hs : s ∈ restrictFamily ι0 L),
        #((R Y).piece s hs \ (rg g).onVertex s '' (R X).piece s hs : Set _) = μ := by
    intro Y g hr s hs
    obtain rfl : s = ∅ := Finset.eq_empty_of_isEmpty s
    exact hr
  have hm : ∀ s (hs : s ∈ restrictFamily ι0 L), ∃ e : CV s hs ≃ CU s hs,
      ∀ j : {j // lab j = s.map ι0.toEmbedding},
        (e ⟨castCarrier (Y := Gb.G V) j.2 (mV j.1), mem_cast (Y := V)
          (fun t ht => (Gb.G V).piece t ht \ gV.onVertex t '' (Gb.G X).piece t ht) j.2 _ hs _
          (memC gV mV hfV j.1)⟩ : ((R U).vertex s).carrier) = castCarrier (Y := Gb.G U) j.2 (mU j.1) := by
    intro s hs
    refine infra_11_10_li_match hinf _ _ (hcardC gV hrV s hs) (hcardC gU hrU s hs)
      ((mk_subtype_le _).trans_lt hι) (fun j => castCarrier (Y := Gb.G V) j.2 (mV j.1))
      (fun j => castCarrier (Y := Gb.G U) j.2 (mU j.1)) _ (fun j => mem_cast (Y := U)
          (fun t ht => (Gb.G U).piece t ht \ gU.onVertex t '' (Gb.G X).piece t ht) j.2 _ hs _
          (memC gU mU hfU j.1)) ?_ ?_
    · intro j k hjk
      apply Subtype.ext
      apply hfV.2
      have := congrArg (fun z => (⟨_, z⟩ : Σ r, ((Gb.G V).vertex r).carrier)) hjk
      simpa only [sig_cast] using this
    · intro j k hjk
      apply Subtype.ext
      apply hfU.2
      have := congrArg (fun z => (⟨_, z⟩ : Σ r, ((Gb.G U).vertex r).carrier)) hjk
      simpa only [sig_cast] using this
  choose e he using hm
  -- "The already proved second assertion for zero axes gives an isomorphism W_∅ ≃ U_∅ over X_∅
  -- carrying all root marked coordinates correctly."
  obtain ⟨g, hgp, hbij, hover, hmatch⟩ := hamal0 (R X) (R V) (R U) (PR X) (PR V) (PR U) (hUR X)
    (hUR V) (hUR U) (rg gV) (rg gU) (fun t => hpV _) (fun t => hpU _) CV CU (hext gV) (hext gU) e
  let e0 : ((Gb.G V).vertex ∅).carrier ≃[K.τ] ((Gb.G U).vertex ∅).carrier :=
    { Equiv.ofBijective (g.onVertex ∅) (hbij ∅) with
      map_fun' := fun f x => (g.onVertex ∅).map_fun f x
      map_rel' := fun r x => (g.onVertex ∅).map_rel r x }
  refine ⟨e0, fun a => DFunLike.congr_fun (hgp ∅) a, fun x => hover ∅ x, fun i h => ?_⟩
  have hs : (∅ : Finset (Fin 0)) ∈ restrictFamily ι0 L := hL.empty_mem
  exact (hmatch ∅ hs ⟨castCarrier (Y := Gb.G V) h (mV i), _⟩).trans (he ∅ hs ⟨i, h⟩)

end
end AEC
end

/-! ### From infra_11_10_separating -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:606-610
- step: At a positive number of axes suppose two finite jointly fresh tuples $ b^{0}, b^{1} $ have different types over X.
- excerpt: aec.tex 4488 "At a positive number of axes suppose two finite jointly fresh tuples b^0, b^1 have different types over X. Bounded testing gives a bounded tuple f from X such that D(f, b^0) ≠ D(f, b^1)."
- note: restated Dec 8 (interpretation, not a repair): bounded testing is Theorem 6.6 in the working scheme `G_L` (`GLSchemeBase`), at its sufficiently closed levels; the diagrams are the scheme's `D`-diagrams of `f ⌢ b^i`. Different types are pointed types of `G_L` at the level (`SamePointedGeometricType`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Bounded testing in `G_L` (Theorem 6.6, aec.tex 2643 "an amalgam over A identifying v_0 and
v_1 exists if and only if their diagrams agree on all parameter queries in A of size at most
g(|v_i| + ℵ₀)"). On a class of sufficiently closed levels of the scheme, different types of two
finite tuples over `X` are told apart by a bounded query `f` from `X`. The supply of levels is
Convention 5.3 (aec.tex 2130 "The input eligible class S must contain a fixed definable unbounded
subclass T closed under suprema of strictly increasing countable sequences"; 2802 "We retain the
eligible-subclass hypothesis of Convention 5.3"). Proof: same-level Theorem 6.6
(`infra_79s_testing_level`, beside `infra_79s_id_testing`) gives an amalgam at `μ`, which is a
common type in `G_L` (`infra_11_10_sep_bridge`). -/
theorem infra_11_10_separating (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (D : MinimalTypeData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5)
    (Gb : GLSchemeBase W D n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass W.eligible T ∧
      ∀ μ ∈ T, ∀ hμ : μ ∈ W.eligible, ∃ τ0 : Cardinal.{u}, τ0 < μ ∧
      ∀ (X Y0 Y1 : W.Object μ hμ)
        (sf0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y0))
        (hf0 : W.permitted (X := X) (Y := Y0) sf0)
        (sf1 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y1))
        (hf1 : W.permitted (X := X) (Y := Y1) sf1)
        (g0 : GeometricArrow K (Gb.G X) (Gb.G Y0)) (g1 : GeometricArrow K (Gb.G X) (Gb.G Y1)),
        g0.IsPointed (Gb.P X) (Gb.P Y0) → g1.IsPointed (Gb.P X) (Gb.P Y1) →
        SchemeFacesAgree g0 sf0 (Gb.F X) (Gb.F Y0) →
        SchemeFacesAgree g1 sf1 (Gb.F X) (Gb.F Y1) →
        ∀ (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
          (b0 : ∀ i, ((Gb.G Y0).vertex (labs i)).carrier)
          (b1 : ∀ i, ((Gb.G Y1).vertex (labs i)).carrier),
          ¬ SamePointedGeometricType D μ (Gb.P Y0) (Gb.P Y1) g0 g1 labs b0 b1 →
          ∃ (β : Type u) (f : β → Occurrence K S (W.asSystem hμ X)), #β ≤ τ0 ∧
            ¬ W.DiagramEq (X := Y0) (Y := Y1)
              (typeJoint (p := asTuple sf0 hf0 (freshOcc Gb Y0 labs hlabs b0)) f)
              (typeJoint (p := asTuple sf1 hf1 (freshOcc Gb Y1 labs hlabs b1)) f) := by
  classical
  obtain ⟨T5, hT5⟩ := hT5
  obtain ⟨tail⟩ := infra_72_testing_tail W hpack T5 hT5
  refine ⟨tail.T, tail.subclass.trans hT5, ?_⟩
  intro μ hμT hμ
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  refine ⟨tail.g ℵ₀, (tail.mem hμT).2.2 ℵ₀ le_rfl hμ0, ?_⟩
  intro X Y0 Y1 sf0 hf0 sf1 hf1 g0 g1 hp0 hp1 hag0 hag1 k labs hlabs b0 b1 hne
  by_contra hall
  push Not at hall
  apply hne
  have halign : ∀ {idx ι : Type u} (xs : idx ⊕ ι → Occurrence K S (W.asSystem hμ Y0)),
      alignJoint (Equiv.refl idx) xs = xs := by
    intro idx ι xs
    funext t
    rcases t with i | j <;> rfl
  obtain ⟨top, t0, t1, ht0, ht1, hcomm, hid⟩ := infra_79s_testing_level hpack tail hμT
    (asTuple sf0 hf0 (freshOcc Gb Y0 labs hlabs b0))
    (asTuple sf1 hf1 (freshOcc Gb Y1 labs hlabs b1)) (Equiv.refl _) rfl rfl le_rfl hμ0
    (mk_le_aleph0 (α := ULift.{u} (Fin k)))
    (fun {β} Z hZ => by
      have h := hall β Z hZ
      rw [← halign (typeJoint (p := asTuple sf0 hf0 (freshOcc Gb Y0 labs hlabs b0)) Z)] at h
      exact h)
  exact infra_11_10_sep_bridge Gb X Y0 Y1 top sf0 sf1 g0 g1 hag0 hag1 t0 t1 ht0 ht1 hcomm
    labs hlabs b0 b1 hid

end
end AEC
end
