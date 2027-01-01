module

public import AEC.Section11.Claim1110Pos
public import AEC.Section11.Theorem119
public import AEC.Section11.GLComplementaryRank
public import AEC.Section11.Infra_11_10_s0_a
public import AEC.Section11.Infra_11_11_a_b_a
public import AEC.Section11.Claim1112Bounded
public import AEC.Section11.GLRichExtension

@[expose] public section
/-! ### From infra_11_10_tb_leaf_iso -/
section
/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:645-659
- step: leaf isomorphism W ≃ U carrying the marked coordinates to the reserved ones.
- excerpt: aec.tex 4500 "For a leaf W, its root marked coordinates and those in U are independent over P(X_∅). Both full root complements have size µ, and the prescribed match uses fewer than µ coordinates. Extend that match to a bijection of root complements. The already proved second assertion for zero axes gives an isomorphism W_∅ ≃ U_∅ over X_∅ carrying all root marked coordinates correctly. At nonroot labels extend the prescribed matches of marked coordinates to bijections of the full pieces, whose sizes are µ. The first assertion for the present shape extends these maps and the root isomorphism to an isomorphism W ≃ U. The old nonroot pieces of X need not be fixed in this step."
- note: interpretation, not a repair (Dec 8): "the already proved second assertion for zero axes" is the hypothesis `hamal0` (Theorem 11.9(2) at zero axes, established before the positive-axis stage of the induction, 4549-4557), as `hext` is the first assertion for the shape (4553). The isomorphism is returned as a permitted scheme arrow (`GLSchemeBase.arrow_exists`, `permitted_iff`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Leaf isomorphism (aec.tex 4500). Two root-rich extensions `V`, `U` of `X` at `μ` with
jointly fresh lists `mV`, `mU` of fewer than `μ` coordinates with the same labels: some permitted
scheme arrow `V → U` carries `mV` to `mU`. -/
theorem infra_11_10_tb_leaf_iso (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (hn : n ≠ 0) (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hSL : μ.IsStrongLimit) (hext : ClassifyExtend D n L μ)
    (hamal0 : ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ)
    (X V U : W.Object μ hμ) (gV : GeometricArrow K (Gb.G X) (Gb.G V))
    (gU : GeometricArrow K (Gb.G X) (Gb.G U))
    (hpV : gV.IsPointed (Gb.P X) (Gb.P V)) (hpU : gU.IsPointed (Gb.P X) (Gb.P U))
    (hrV : gV.RootRich μ) (hrU : gU.RootRich μ)
    {ι : Type u} (hι : #ι < μ) (lab : ι → Finset (Fin n)) (hlab : ∀ i, lab i ∈ L)
    (mV : ∀ i, ((Gb.G V).vertex (lab i)).carrier) (mU : ∀ i, ((Gb.G U).vertex (lab i)).carrier)
    (hfV : JointlyFreshIndexed gV lab hlab mV) (hfU : JointlyFreshIndexed gU lab hlab mU) :
    ∃ φ : SystemArrow K S (W.asSystem hμ V) (W.asSystem hμ U), W.permitted (X := V) (Y := U) φ ∧
      ∀ i, φ.mapOcc ((Gb.F V).toOccurrence (⟨lab i, hlab i, mV i⟩ : Coordinate (Gb.G V))) =
        (Gb.F U).toOccurrence (⟨lab i, hlab i, mU i⟩ : Coordinate (Gb.G U)) := by
  classical
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  -- "The already proved second assertion for zero axes gives an isomorphism W_∅ ≃ U_∅ over X_∅
  -- carrying all root marked coordinates correctly."
  obtain ⟨e0, he0c, -, he0m⟩ := infra_11_10_li_root K W hpack D hD hls0 hL Gb hμ hamal0 X V U gV gU
    hpV hpU hrV hrU hι lab hlab mV mU hfV hfU
  have memV : ∀ i, mV i ∈ (Gb.G V).piece (lab i) (hlab i) := by
    intro i; obtain ⟨⟨extra, -, hun, hin⟩, -⟩ := hfV; rw [← hun]; exact Or.inr (hin i)
  have memU : ∀ i, mU i ∈ (Gb.G U).piece (lab i) (hlab i) := by
    intro i; obtain ⟨⟨extra, -, hun, hin⟩, -⟩ := hfU; rw [← hun]; exact Or.inr (hin i)
  have cast_mem : ∀ {Y : GeometricSystem K n L} {s t : Finset (Fin n)} (h : s = t) (hs : s ∈ L)
      (ht : t ∈ L) (x : (Y.vertex s).carrier), x ∈ Y.piece s hs → castCarrier h x ∈ Y.piece t ht := by
    intro Y s t h; subst h; intro hs ht x hx; exact hx
  have sig_cast : ∀ {Y : GeometricSystem K n L} {s t : Finset (Fin n)} (h : s = t)
      (x : (Y.vertex s).carrier),
      (⟨t, castCarrier h x⟩ : Σ r, (Y.vertex r).carrier) = ⟨s, x⟩ := by
    intro Y s t h; subst h; intro x; rfl
  have cast_map : ∀ (φ : ∀ t, ((Gb.G V).vertex t).carrier → ((Gb.G U).vertex t).carrier)
      {s t : Finset (Fin n)} (h : s = t) (x : ((Gb.G V).vertex s).carrier)
      (y : ((Gb.G U).vertex s).carrier), φ t (castCarrier h x) = castCarrier h y → φ s x = y := by
    intro φ s t h; subst h; intro x y hxy; exact hxy
  have card_piece : ∀ (Y : W.Object μ hμ) s (hs : s ∈ L), #((Gb.G Y).piece s hs) = μ :=
    fun Y s hs => ((Gb.G Y).piece_card s hs).trans ((Gb.uniform μ hμ Y).2 s hs)
  -- "At nonroot labels extend the prescribed matches of marked coordinates to bijections of the
  -- full pieces, whose sizes are µ."
  have hm : ∀ s (hs : s ∈ L), ∃ e : (Gb.G V).piece s hs ≃ (Gb.G U).piece s hs,
      ∀ j : {j // lab j = s}, (e ⟨castCarrier j.2 (mV j.1), cast_mem j.2 _ hs _ (memV j.1)⟩ :
        ((Gb.G U).vertex s).carrier) = castCarrier j.2 (mU j.1) := by
    intro s hs
    refine infra_11_10_li_match hinf _ _ (card_piece V s hs) (card_piece U s hs)
      ((mk_subtype_le _).trans_lt hι) (fun j => castCarrier j.2 (mV j.1))
      (fun j => castCarrier j.2 (mU j.1)) (fun j => cast_mem j.2 _ hs _ (memV j.1))
      (fun j => cast_mem j.2 _ hs _ (memU j.1)) ?_ ?_
    · intro j k hjk
      apply Subtype.ext
      apply hfV.2
      have := congrArg (fun z => (⟨s, z⟩ : Σ r, ((Gb.G V).vertex r).carrier)) hjk
      simpa only [sig_cast] using this
    · intro j k hjk
      apply Subtype.ext
      apply hfU.2
      have := congrArg (fun z => (⟨s, z⟩ : Σ r, ((Gb.G U).vertex r).carrier)) hjk
      simpa only [sig_cast] using this
  choose e he using hm
  -- "The first assertion for the present shape extends these maps and the root isomorphism to an
  -- isomorphism W ≃ U."
  obtain ⟨f, -, hroot, hpc⟩ := hext (Gb.G V) (Gb.G U) (Gb.P V) (Gb.P U) (Gb.uniform μ hμ V)
    (Gb.uniform μ hμ U) e0 he0c (fun s hs _ => e s hs)
  obtain ⟨sf, hag⟩ := Gb.arrow_exists μ μ hμ hμ V U f
  refine ⟨sf, (Gb.permitted_iff μ μ hμ hμ V U sf).2 ⟨f, hag⟩, fun i => ?_⟩
  refine (infra_11_11_occ_map (Gb.F V) (Gb.F U) sf (fun t => f.onVertex t) hag
    ⟨lab i, hlab i, mV i⟩).trans ?_
  have key : f.onVertex (lab i) (mV i) = mU i := by
    by_cases h0 : lab i = ∅
    · refine cast_map (fun t => f.onVertex t) h0 _ _ ?_
      have := he0m i h0
      rw [← hroot] at this
      exact this
    · exact (hpc (lab i) (hlab i) h0 ⟨mV i, memV i⟩).trans (he (lab i) (hlab i) ⟨i, rfl⟩)
  simp only [key]

end
end AEC
end

/-! ### From infra_11_10_tb_stage -/
section
/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:620-627
- step: the invariant of one stage of the branch construction (definitions only).
- excerpt: aec.tex 4494 "Build a tree of extensions of X at level µ. At a node V, the arrow from X preserves the diagram of f. ... Transport the two witness extensions along this isomorphism to form the children of V. Their marked tuples are fresh over V, and their diagrams with f have the two specified different values. At limit nodes take unions along the branch. Extend chosen basis pieces at every step."
- note: INTERPRETATION (Dec 14): the conclusion of `infra_11_10_tb_build` is per branch `b`, with no coherence between branches, so the tree is built one branch at a time. A stage is a node `V` on the branch `b` (an extension of `X` with its scheme arrow, pointed geometric arrow and agreeing faces), with complementary pieces `extra` over `X` ("Extend chosen basis pieces at every step"), the levels `done` already passed, their marked tuples `m` (distinct, in the complementary pieces) and, for each passed level `η`, the diagram of its marked tuple with the image of `f` equal to that of the witness `b^{b η}` with `f`. `TbWitness` packages the two witness extensions `Y0`, `Y1` of the statement as a family indexed by `Bool`. `TbLe` is an arrow between two stages of a branch (a permitted scheme arrow and an agreeing pointed geometric arrow over `X`, carrying marks and complementary pieces forward). The shared prefixes of the paper's tree are not used. Definitions only; no statement is changed.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
  {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))}

/-- The two witness extensions of Claim 11.10 (aec.tex 4494 "the two witness extensions"),
indexed by `Bool`: `m c` is a jointly fresh tuple of labels `labs` in `Y c` over `X`. -/
structure TbWitness (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (X : W.Object μ hμ) {k : ℕ} (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L) where
  Y : Bool → W.Object μ hμ
  sf : ∀ c, SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ (Y c))
  hf : ∀ c, W.permitted (X := X) (Y := Y c) (sf c)
  g : ∀ c, GeometricArrow K (Gb.G X) (Gb.G (Y c))
  hp : ∀ c, (g c).IsPointed (Gb.P X) (Gb.P (Y c))
  hface : ∀ c, SchemeFacesAgree (g c) (sf c) (Gb.F X) (Gb.F (Y c))
  m : ∀ c i, ((Gb.G (Y c)).vertex (labs i)).carrier
  hfr : ∀ c, JointlyFreshIndexed (g c) labs hlabs (m c)

/-- The diagram of a marked tuple `m` of an extension `sfV : X → V` together with the image of
`f` equals the diagram of the witness `b^c` with `f` (aec.tex 4494 "their diagrams with f
have the two specified different values"). -/
def TbDiag {Gb : GLSchemeBase W D n L} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X : W.Object μ hμ} {k : ℕ} {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L}
    (w : TbWitness Gb hμ X labs hlabs) {β : Type u} (f : β → Occurrence K S (W.asSystem hμ X))
    (c : Bool) (V : W.Object μ hμ) (sfV : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V))
    (m : ∀ i : ULift.{u} (Fin k), ((Gb.G V).vertex (labs i.down)).carrier) : Prop :=
  W.DiagramEq (X := V) (Y := w.Y c)
    (Sum.elim (fun i => (Gb.F V).toOccurrence
      (⟨labs i.down, hlabs i.down, m i⟩ : Coordinate (Gb.G V)))
      (fun j => sfV.mapOcc (f j)))
    (typeJoint (p := asTuple (w.sf c) (w.hf c) (freshOcc Gb (w.Y c) labs hlabs (w.m c))) f)

/-- A stage of the construction along the branch `b : J → Bool` (aec.tex 4494). -/
structure TbStage {Gb : GLSchemeBase W D n L} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X : W.Object μ hμ} {k : ℕ} {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L}
    (w : TbWitness Gb hμ X labs hlabs) {β : Type u} (f : β → Occurrence K S (W.asSystem hμ X))
    {J : Type u} (b : J → Bool) where
  V : W.Object μ hμ
  sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V)
  hsf : W.permitted (X := X) (Y := V) sf
  g : GeometricArrow K (Gb.G X) (Gb.G V)
  hg : g.IsPointed (Gb.P X) (Gb.P V)
  hface : SchemeFacesAgree g sf (Gb.F X) (Gb.F V)
  extra : ∀ s, s ∈ L → Set ((Gb.G V).vertex s).carrier
  hextra : IsPieceExtension g extra
  done : Set J
  m : ∀ p : J × ULift.{u} (Fin k), ((Gb.G V).vertex (labs p.2.down)).carrier
  hm_extra : ∀ p, p.1 ∈ done → m p ∈ extra (labs p.2.down) (hlabs p.2.down)
  hm_inj : ∀ p q, p.1 ∈ done → q.1 ∈ done →
    (⟨labs p.2.down, m p⟩ : Σ t : Finset (Fin n), ((Gb.G V).vertex t).carrier) =
      ⟨labs q.2.down, m q⟩ → p = q
  hdiag : ∀ η, η ∈ done → ∀ c, b η = c → TbDiag w f c V sf (fun i => m (η, i))

/-- An arrow from the stage `a` to the stage `a'` along the branch, with geometric part `kg`
(aec.tex 4494): a permitted scheme arrow with the same vertex maps, commuting with the arrows
from `X`, carrying the passed levels, their marks and the complementary pieces forward. -/
def TbLe {Gb : GLSchemeBase W D n L} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X : W.Object μ hμ} {k : ℕ} {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L}
    {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β → Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool} (a a' : TbStage w f b)
    (kg : GeometricArrow K (Gb.G a.V) (Gb.G a'.V)) : Prop :=
  ∃ sk : SystemArrow K S (W.asSystem hμ a.V) (W.asSystem hμ a'.V),
    W.permitted (X := a.V) (Y := a'.V) sk ∧ kg.IsPointed (Gb.P a.V) (Gb.P a'.V) ∧
    SchemeFacesAgree kg sk (Gb.F a.V) (Gb.F a'.V) ∧
    (∀ t, (kg.onVertex t).comp (a.g.onVertex t) = a'.g.onVertex t) ∧
    SystemArrow.comp a.sf sk = a'.sf ∧ a.done ⊆ a'.done ∧
    (∀ p, p.1 ∈ a.done → kg.onVertex _ (a.m p) = a'.m p) ∧
    ∀ s (hs : s ∈ L), kg.onVertex s '' a.extra s hs ⊆ a'.extra s hs

end
end AEC
end

/-! ### From infra_11_10_tb_base -/
section
/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:620
- step: the root of the branch: the stage X itself, with no level passed.
- excerpt: aec.tex 4494 "Build a tree of extensions of X at level µ."
- note: REPAIR OF STUB DECOMPOSITION (Dec 14): takes `hls0` (a hypothesis of `infra_11_10_tb_build`), used only to see that the vertices are nonempty for the unused marks of the levels not yet passed. stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The root stage (aec.tex 4494): `X` with the identity arrows and no marked level. -/
theorem infra_11_10_tb_base {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L} (w : TbWitness Gb hμ X labs hlabs) {β : Type u}
    (f : β → Occurrence K S (W.asSystem hμ X)) {J : Type u} (b : J → Bool)
    (hls0 : lsNumber K ≤ D.lam0) :
    ∃ a : TbStage w f b, a.done = ∅ := by
  classical
  have hne : Nonempty D.M0.carrier := by
    refine Cardinal.mk_ne_zero_iff.mp ?_
    have h1 : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
    rw [h1]
    exact (lt_of_lt_of_le Cardinal.aleph0_pos ((hasLSTBound_lsNumber K).1.trans hls0)).ne'
  obtain ⟨x0⟩ := hne
  refine ⟨{ V := X
            sf := SystemArrow.refl (W.asSystem hμ X)
            hsf := W.structural_iso _ _ _ (W.isStructIso_refl _)
            g := GeometricArrow.idArrow (Gb.G X)
            hg := fun t => by ext; rfl
            hface := fun v => ⟨rfl, fun x => rfl⟩
            extra := fun _ _ => ∅
            hextra := fun s hs => ⟨Set.disjoint_empty _, by
              rw [Set.union_empty]
              ext y
              exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩⟩
            done := ∅
            m := fun p => (Gb.P X).copy _ x0
            hm_extra := fun p hp => hp.elim
            hm_inj := fun p q hp => hp.elim
            hdiag := fun η hη => hη.elim }, rfl⟩

end
end AEC
end

/-! ### From infra_11_10_tb_fresh_stack -/
section
/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:627-629
- step: stacking complementary pieces: pieces over X in V and over V in V' give pieces over X in V'.
- excerpt: aec.tex 4494 "Extend chosen basis pieces at every step. Hence along every branch all marked coordinates, at their respective labels, lie in complementary pieces over the initial X."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Complementary pieces stack along a composite (aec.tex 4494): pieces `extra` of `X → V` and
`extra'` of `V → V'` give pieces `kg(extra) ∪ extra'` of `X → V'`, and the two parts are
disjoint. -/
theorem infra_11_10_tb_fresh_stack {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X V V' : GeometricSystem K n L} (g : GeometricArrow K X V)
    (kg : GeometricArrow K V V') (gc : GeometricArrow K X V')
    (hgc : ∀ t, (kg.onVertex t).comp (g.onVertex t) = gc.onVertex t)
    (extra : ∀ s, s ∈ L → Set (V.vertex s).carrier)
    (extra' : ∀ s, s ∈ L → Set (V'.vertex s).carrier)
    (h1 : IsPieceExtension g extra) (h2 : IsPieceExtension kg extra') :
    IsPieceExtension gc (fun s hs => kg.onVertex s '' extra s hs ∪ extra' s hs) ∧
      ∀ s (hs : s ∈ L), Disjoint (kg.onVertex s '' extra s hs) (extra' s hs) := by
  have himg : ∀ s (hs : s ∈ L), gc.onVertex s '' X.piece s hs =
      kg.onVertex s '' (g.onVertex s '' X.piece s hs) := by
    intro s hs
    rw [Set.image_image]
    exact Set.image_congr (fun x _ => (DFunLike.congr_fun (hgc s) x).symm)
  have hdis : ∀ s (hs : s ∈ L), Disjoint (kg.onVertex s '' extra s hs) (extra' s hs) := by
    intro s hs
    refine (h2 s hs).1.mono_left (Set.image_mono ?_)
    rw [← (h1 s hs).2]
    exact Set.subset_union_right
  refine ⟨fun s hs => ⟨?_, ?_⟩, hdis⟩
  · rw [himg s hs]
    refine Disjoint.union_right ?_ ?_
    · exact (Set.disjoint_image_iff (kg.onVertex s).injective).mpr (h1 s hs).1
    · refine (h2 s hs).1.mono_left (Set.image_mono ?_)
      rw [← (h1 s hs).2]
      exact Set.subset_union_left
  · rw [himg s hs, ← Set.union_assoc, ← Set.image_union, (h1 s hs).2, (h2 s hs).2]

end
end AEC
end

/-! ### From infra_11_10_tb_le_refl -/
section
/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:626-627
- step: the identity arrow of a stage.
- excerpt: aec.tex 4494 "At limit nodes take unions along the branch."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The identity of a stage is an arrow of stages. -/
theorem infra_11_10_tb_le_refl {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i, labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β → Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool} (a : TbStage w f b) :
    TbLe a a (GeometricArrow.idArrow (Gb.G a.V)) := by
  refine ⟨SystemArrow.refl (W.asSystem hμ a.V),
    W.structural_iso _ _ _ (W.isStructIso_refl _), fun t => by ext; rfl,
    fun v => ⟨rfl, fun x => rfl⟩, fun t => by ext; rfl, SystemArrow.ext (fun v => rfl),
    subset_rfl, fun p _ => rfl, ?_⟩
  rintro s hs _ ⟨y, hy, rfl⟩
  exact hy

end
end AEC
end
