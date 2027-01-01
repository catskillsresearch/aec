module

public import AEC.Section11.Claim1112Bounded
public import AEC.Section11.Infra_11_5_b
public import AEC.Section11.Claim1110Pos
public import AEC.Section11.Claim1112Chosen
public import AEC.Section10.Infra_10_10_s0
public import AEC.Section10.infra_10_10_remaining
public import AEC.Section11.PointBasis
public import AEC.Section11.Lemma114Support
public import AEC.Section11.Infra_11_4_a
public import AEC.Section11.Claim1112
public import AEC.Section7.Infra_79s_s0_b
public import AEC.Section7.general_proposition_7_5_scheme_product_free
public import AEC.Section6.Infra_613s_b
public import AEC.Section7.Infra_79s_s0_a
public import AEC.Section6.general_theorem_6_10_scheme
public import AEC.Section6.general_proposition_6_12_scheme
public import AEC.Section7.GeneralTheorem79Scheme
public import AEC.Section7.Infra_713s_s1
public import AEC.Section11.Infra_11_11_b
public import AEC.Section11.GLObjectCode

@[expose] public section
/-! ### From infra_11_12_bd_limit -/
section
/-!
- result: Claim 11.12, second assertion, in `G_L`: the limit step
- source: source/openai-tex/build/sections/11-geometric-systems.tex:164-166
- step: "and take unions at limit stages" (4536); "Same-level chains of total size the level have
  unions in G_L, with the common-upperbound clause also for arrows into a larger eligible level"
  (4362); "For a continuous chain, extend witnessing pieces successively using Lemma 11.4, and take
  their unions at limit stages ... so all pieces still have size µ" (4368); "If each stage maps by
  an arrow into Z ... the union map is an arrow" (4370).
- The union of the chain of stages, with the union of their pieces as pieces, mapped into `Y` by
  the common-upper-bound clause.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem PointedSystemMap.onVertex_castCarrier {K : AbstractElementaryClass.{u}}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} (g : PointedSystemMap PX PY)
    {s t : Finset (Fin n)} (e : s = t) (w : (X.vertex s).carrier) :
    g.onVertex t (castCarrier e w) = castCarrier e (g.onVertex s w) := by
  subst e; rfl

/-- A map of `G_L` carrying the named pieces into the named pieces is a piece-preserving arrow:
independence is the point independence of the vertices (Definition 11.1), preserved and reflected
by strong pointed maps of models of size at least `λ₀` (Theorem 10.5). -/
theorem PointedSystemMap.exists_geometricArrow {K : AbstractElementaryClass.{u}}
    [CategoricalUnbounded K] {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} (g : PointedSystemMap PX PY)
    (hX : X.LargeVertices D)
    (hpiece : ∀ s hs, g.onVertex s '' X.piece s hs ⊆ Y.piece s hs) :
    ∃ G : GeometricArrow K X Y, G.IsPointed PX PY ∧ ∀ t, G.onVertex t = g.onVertex t :=
  ⟨{ onVertex := g.onVertex
     onVertex_strong := g.onVertex_strong
     comm := g.comm
     extends_piece := hpiece
     indep_image := fun t S => by
       rw [PX.indep_eq, PY.indep_eq]
       exact pointIndep_map_iff K D hD _ _ (PX.copy t) (PY.copy t) (g.onVertex t) (X.inK t)
         (Y.inK t) (PX.copy_strong t) (g.onVertex_strong t) (g.pointed t) (hX t) hls0 S },
    g.pointed, fun _ => rfl⟩

/-- Unions of chains of stages (at the levels where Lemma 11.5's union clause holds). -/
theorem infra_11_12_bd_limit (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      BoundedLimitStep K S W Gd T' hT' := by
  classical
  have hTT : EligibleSubclass T T := ⟨subset_rfl, hTe.2.1, hTe.2.2⟩
  refine ⟨eligibleTail T D.lam0, EligibleSubclass.tail hTT _,
    ⟨fun μ hμ => hT.1 hμ.1, (EligibleSubclass.tail hTT D.lam0).2.1⟩, ?_⟩
  intro μ hμ X Y sf hsf f hfa J _ _ _ hJ c hc
  have hlam0 : D.lam0 ≤ μ := hμ.2
  have hL : Admissible n L := (Gd.G X).admissible
  have hW : μ ∈ W.eligible := hT.1 hμ.1
  -- the chain maps (unique over `Y`)
  choose k hk hke using hc
  have hinj : ∀ (j : J) t, Function.Injective ((c j).h.onVertex t) := fun j t =>
    ((c j).h.onVertex t).injective
  have hpt : ∀ i j (hij : i ≤ j), (k i j hij).IsPointed (Gd.P (c i).U) (Gd.P (c j).U) := by
    intro i j hij t
    ext x
    apply hinj j t
    have e1 := DFunLike.congr_fun (hk i j hij t) ((Gd.P (c i).U).copy t x)
    have e2 := DFunLike.congr_fun ((c i).h.pointed t) x
    have e3 := DFunLike.congr_fun ((c j).h.pointed t) x
    simp only [Language.Embedding.comp_apply] at e1 e2 e3 ⊢
    rw [e1, e2, e3]
  let F : ∀ {i j : J}, i ≤ j → PointedSystemMap (Gd.P (c i).U) (Gd.P (c j).U) :=
    fun {i j} hij => (k i j hij).toPointedSystemMap (hpt i j hij)
  have hF : ∀ {i j l : J} (hij : i ≤ j) (hjl : j ≤ l) t,
      (F (hij.trans hjl)).onVertex t = ((F hjl).onVertex t).comp ((F hij).onVertex t) := by
    intro i j l hij hjl t
    ext x
    apply hinj l t
    have e1 := DFunLike.congr_fun (hk i l (hij.trans hjl) t) x
    have e2 := DFunLike.congr_fun (hk j l hjl t) ((k i j hij).onVertex t x)
    have e3 := DFunLike.congr_fun (hk i j hij t) x
    simp only [Language.Embedding.comp_apply] at e1 e2 e3 ⊢
    show (c l).h.onVertex t ((k i l (hij.trans hjl)).onVertex t x) =
      (c l).h.onVertex t ((k j l hjl).onVertex t ((k i j hij).onVertex t x))
    rw [e1, e2, e3]
  have hRf : ∀ {i j : J} (hij : i ≤ j) s (hs : s ∈ L),
      (F hij).onVertex s '' (Gd.G (c i).U).piece s hs ⊆ (Gd.G (c j).U).piece s hs :=
    fun {i j} hij s hs => (k i j hij).extends_piece s hs
  have hunif : ∀ j, (Gd.G (c j).U).UniformAt μ := fun j => Gd.uniform μ hW (c j).U
  -- the union, with the union of the pieces (Lemma 11.5, aec.tex 4376)
  obtain ⟨U, PU, g0, hU, hg0, hcov0, hpiece0⟩ := infra_11_5_union_system K D hD hls0 hL μ hlam0
    J (fun j => Gd.G (c j).U) (fun j => Gd.P (c j).U) hunif F hF (Or.inl hJ)
    (fun j => (Gd.G (c j).U).piece) (fun j => (Gd.P (c j).U).piece_witnessing) hRf
  -- the union maps into `Y` (common upper bound, aec.tex 4378)
  obtain ⟨v0, hv0⟩ := infra_11_5_union_upper K D hD hls0 hL μ hlam0 J
    (fun j => Gd.G (c j).U) (fun j => Gd.P (c j).U) hunif F hF
    (fun j => (Gd.G (c j).U).piece) (fun j => (Gd.P (c j).U).piece_witnessing) hRf
    U PU g0 hU hg0 hcov0 hpiece0 μ le_rfl (Gd.G Y) (Gd.P Y) (Gd.uniform μ hW Y)
    (fun j => (c j).h) (fun {i j} hij t => hk i j hij t)
  -- the union is isomorphic to the face of an object of `G_L` (aec.tex 4332; 4428 "every object at
  -- an input level is isomorphic to its presentation"); transport the union maps along it
  obtain ⟨Ub, φ, hφp, hφb, hφo⟩ := Gd.realize μ hW U PU hU
  obtain ⟨ψ, ψb, ψo, hψφ, -⟩ := φ.exists_inverse hφb hφo
  choose g hg using fun j => PointedSystemMap.exists_comp_iso (g0 j) φ hφp hφb hφo
  obtain ⟨v, hvψ⟩ := PointedSystemMap.exists_iso_comp ψ
    (GeometricArrow.isPointed_of_leftInverse hφp hψφ) ψb ψo v0
  have hpiece : ∀ s (hs : s ∈ L),
      (Gd.G Ub).piece s hs = ⋃ i, (g i).onVertex s '' (Gd.G (c i).U).piece s hs := by
    intro s hs
    rw [← hφo s hs, hpiece0 s hs, Set.image_iUnion]
    refine Set.iUnion_congr fun i => ?_
    rw [Set.image_image, hg]
    rfl
  have hv : ∀ j t, (v.onVertex t).comp ((g j).onVertex t) = (c j).h.onVertex t := by
    intro j t
    ext x
    rw [Language.Embedding.comp_apply, hvψ, hg, Language.Embedding.comp_apply,
      Language.Embedding.comp_apply, hψφ, ← hv0 j t, Language.Embedding.comp_apply]
  -- the stage maps into the union are piece-preserving arrows
  have hgeo : ∀ j, ∃ G : GeometricArrow K (Gd.G (c j).U) (Gd.G Ub),
      G.IsPointed (Gd.P (c j).U) (Gd.P Ub) ∧ ∀ t, G.onVertex t = (g j).onVertex t := fun j =>
    (g j).exists_geometricArrow hD hls0 ((hunif j).largeVertices hlam0) (fun s hs => by
      rw [hpiece s hs]
      exact Set.subset_iUnion (fun i => (g i).onVertex s '' (Gd.G (c i).U).piece s hs) j)
  choose G hGpt hGv using hgeo
  have hvinj : ∀ t, Function.Injective (v.onVertex t) := fun t => (v.onVertex t).injective
  have hvG : ∀ j t x, v.onVertex t ((G j).onVertex t x) = (c j).h.onVertex t x := by
    intro j t x
    rw [hGv j t]
    exact DFunLike.congr_fun (hv j t) x
  obtain ⟨j0⟩ := (inferInstance : Nonempty J)
  let gX : GeometricArrow K (Gd.G X) (Gd.G Ub) := (c j0).g.compArrow (G j0)
  have hgX : ∀ j t x, (G j).onVertex t ((c j).g.onVertex t x) = gX.onVertex t x := by
    intro j t x
    apply hvinj t
    rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_apply, hvG, hvG]
    have e1 := DFunLike.congr_fun ((c j).sub.2.2.2.2.1 t) x
    have e2 := DFunLike.congr_fun ((c j0).sub.2.2.2.2.1 t) x
    simp only [Language.Embedding.comp_apply] at e1 e2
    rw [e1, e2]
  have hgXpt : gX.IsPointed (Gd.P X) (Gd.P Ub) := by
    intro t
    rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_assoc,
      (c j0).sub.2.2.2.1 t, hGpt j0 t]
  have hvgX : ∀ t, (v.onVertex t).comp (gX.onVertex t) = f.onVertex t := by
    intro t
    ext x
    rw [Language.Embedding.comp_apply, ← hgX j0, hvG]
    exact DFunLike.congr_fun ((c j0).sub.2.2.2.2.1 t) x
  -- scheme arrows (aec.tex 4338)
  obtain ⟨sg, hsgA⟩ := Gd.arrow_exists μ μ hW hW X Ub (gX.toPointedSystemMap hgXpt)
  obtain ⟨sh, hshA⟩ := Gd.arrow_exists μ μ hW hW Ub Y v
  have hsg := (Gd.permitted_iff μ μ hW hW X Ub sg).2 ⟨_, hsgA⟩
  have hsh := (Gd.permitted_iff μ μ hW hW Ub Y sh).2 ⟨_, hshA⟩
  have hcomp : SystemArrow.comp sg sh = sf := by
    apply SystemArrow.ext
    intro w
    ext x
    apply ((Gd.F Y).carrier w).injective
    obtain ⟨e1, h1⟩ := hsgA w
    obtain ⟨e2, h2⟩ := hshA w
    obtain ⟨e3, h3⟩ := hfa w
    show (Gd.F Y).carrier w (sh.onVertex w (sg.onVertex w x)) = (Gd.F Y).carrier w (sf.onVertex w x)
    rw [h2, h1, h3, PointedSystemMap.onVertex_castCarrier, castCarrier_trans]
    congr 1
    exact DFunLike.congr_fun (hvgX _) _
  -- the complementary pieces: the union of the stages' pieces
  let extra : ∀ s, s ∈ L → Set ((Gd.G Ub).vertex s).carrier := fun s hs =>
    ⋃ j, (G j).onVertex s '' (c j).extra s hs
  have hpe : IsPieceExtension gX extra := by
    intro s hs
    have himg : ∀ j, (G j).onVertex s '' ((c j).g.onVertex s '' (Gd.G X).piece s hs) =
        gX.onVertex s '' (Gd.G X).piece s hs := by
      intro j
      rw [Set.image_image]
      exact Set.image_congr (fun x _ => hgX j s x)
    refine ⟨Set.disjoint_iUnion_right.2 fun j => ?_, ?_⟩
    · rw [← himg j]
      exact (Set.disjoint_image_iff ((G j).onVertex s).injective).mpr ((c j).sub.2.2.2.2.2 s hs).1
    · show gX.onVertex s '' (Gd.G X).piece s hs ∪ ⋃ j, (G j).onVertex s '' (c j).extra s hs =
        (Gd.G Ub).piece s hs
      rw [hpiece s hs]
      ext y
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (hy | ⟨j, hy⟩)
        · refine ⟨j0, ?_⟩
          rw [← himg j0] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          refine ⟨z, ?_, (hGv j0 s ▸ rfl)⟩
          rw [← ((c j0).sub.2.2.2.2.2 s hs).2]
          exact Or.inl hz
        · obtain ⟨z, hz, rfl⟩ := hy
          refine ⟨j, z, ?_, (hGv j s ▸ rfl)⟩
          rw [← ((c j).sub.2.2.2.2.2 s hs).2]
          exact Or.inr hz
      · rintro ⟨j, z, hz, rfl⟩
        rw [← ((c j).sub.2.2.2.2.2 s hs).2] at hz
        rcases hz with hz | hz
        · left
          rw [← himg j, ← hGv j s]
          exact Set.mem_image_of_mem _ hz
        · right
          exact ⟨j, z, hz, (hGv j s ▸ rfl)⟩
  let b : GLSubext Gd sf f := ⟨Ub, sg, hsg, sh, hsh, gX, v, extra,
    ⟨hcomp, hsgA, hshA, hgXpt, hvgX, hpe⟩⟩
  refine ⟨b, fun j => ⟨G j, fun t => ?_, fun s hs => Set.subset_iUnion
    (fun i => (G i).onVertex s '' (c i).extra s hs) j⟩, ?_⟩
  · ext x
    exact hvG j t x
  · intro s hs y hy
    obtain ⟨j, z, hz, rfl⟩ := Set.mem_iUnion.1 hy
    exact ⟨j, G j, fun t => by ext x; exact hvG j t x, z, hz, rfl⟩

end
end AEC
end

/-! ### From infra_11_12_bd_recursion -/
section
/-!
- result: Claim 11.12, second assertion, in `G_L`: the transfinite recursion
- source: source/openai-tex/build/sections/11-geometric-systems.tex:802-807
- step: "For a bounded list of cardinality τ, include its entries successively by this finite
  construction, with the preceding subextension as base, and take unions at limit stages. There are
  finitely many labels. At most τ finite increments therefore add at most κ = max(τ, ℵ₀) < µ
  coordinates in total."
- Recursion along a well-order of the entries: before each entry take the union of the earlier
  stages (`BoundedLimitStep`), then add the entry (`BoundedSuccStep`); the final stage is the union
  of all stages. Each piece stays of size at most κ, and there are finitely many labels.
-/


namespace AEC
section

universe u v

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Transfinite recursion along a well-order `J`: a base stage, a successor step for each index and
upper bounds of well-ordered chains (of length at most `#J`) give one stage good for every index.
Before each index take an upper bound of the earlier stages, then apply the successor step; the
final stage bounds all of them. -/
theorem chain_recursion {J : Type u} [LinearOrder J] [WellFoundedLT J] {σ : Type v}
    (R : σ → σ → Prop) (hrefl : ∀ a, R a a) (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (P : σ → Prop) (base : σ) (hbase : P base) (good : J → σ → Prop)
    (hgood : ∀ {i a b}, good i a → R a b → good i b)
    (hsucc : ∀ i a, P a → ∃ b, R a b ∧ P b ∧ good i b)
    (hlim : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I], #I ≤ #J →
      ∀ c : I → σ, (∀ a b, a ≤ b → R (c a) (c b)) → (∀ a, P (c a)) →
        ∃ b, (∀ a, R (c a) b) ∧ P b) :
    ∃ b, P b ∧ ∀ i, good i b := by
  classical
  have hlim' : ∀ (i : J) (c : {j // j < i} → {a // P a}), ∃ b : {a // P a},
      (∀ x y, x ≤ y → R (c x).1 (c y).1) → ∀ x, R (c x).1 b.1 := by
    intro i c
    by_cases hne : Nonempty {j // j < i}
    · by_cases hch : ∀ x y, x ≤ y → R (c x).1 (c y).1
      · obtain ⟨b, hb, hPb⟩ := hlim {j // j < i} (Cardinal.mk_subtype_le _) (fun x => (c x).1)
          hch (fun x => (c x).2)
        exact ⟨⟨b, hPb⟩, fun _ => hb⟩
      · exact ⟨⟨base, hbase⟩, fun h => (hch h).elim⟩
    · exact ⟨⟨base, hbase⟩, fun _ x => (hne ⟨x⟩).elim⟩
  choose lim hlimspec using hlim'
  have hsucc' : ∀ (i : J) (a : {a // P a}), ∃ b : {a // P a}, R a.1 b.1 ∧ good i b.1 := by
    intro i a
    obtain ⟨b, h1, h2, h3⟩ := hsucc i a.1 a.2
    exact ⟨⟨b, h2⟩, h1, h3⟩
  choose nxt hnxt using hsucc'
  let F : J → {a // P a} := fun i =>
    (wellFounded_lt (α := J)).fix (C := fun _ => {a // P a})
      (fun i rec => nxt i (lim i (fun j => rec j.1 j.2))) i
  have hF : ∀ i, F i = nxt i (lim i (fun j => F j.1)) := fun i =>
    WellFounded.fix_eq _ _ i
  have key : ∀ i, ∀ j, j < i → R (F j).1 (F i).1 := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      have hc : ∀ x y : {j // j < i}, x ≤ y → R (F x.1).1 (F y.1).1 := by
        intro x y hxy
        rcases hxy.lt_or_eq with h | h
        · exact ih y.1 y.2 x.1 h
        · rw [h]; exact hrefl _
      intro j hj
      rw [hF i]
      exact htrans (hlimspec i (fun j => F j.1) hc ⟨j, hj⟩) (hnxt i _).1
  have hgoodF : ∀ i, good i (F i).1 := by
    intro i; rw [hF i]; exact (hnxt i _).2
  have hcF : ∀ x y : J, x ≤ y → R (F x).1 (F y).1 := by
    intro x y hxy
    rcases hxy.lt_or_eq with h | h
    · exact key y x h
    · rw [h]; exact hrefl _
  by_cases hne : Nonempty J
  · obtain ⟨b, hb, hPb⟩ := hlim J le_rfl (fun i => (F i).1) hcF (fun i => (F i).2)
    exact ⟨b, hPb, fun i => hgood (hgoodF i) (hb i)⟩
  · exact ⟨base, hbase, fun i => (hne ⟨i⟩).elim⟩

/-- The bounded assertion from the successor and limit steps. -/
theorem infra_11_12_bd_recursion (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hsucc : BoundedSuccStep K S W Gd T hT) (hlim : BoundedLimitStep K S W Gd T hT) :
    BoundedRankCost K S W Gd T hT := by
  classical
  intro μ hμ X Y sf hsf f hfa ι d hι
  have hκ : ℵ₀ ≤ max #ι ℵ₀ := le_max_right _ _
  have hικ : #ι ≤ max #ι ℵ₀ := le_max_left _ _
  obtain ⟨e⟩ : Nonempty ((#ι).ord.ToType ≃ ι) := Cardinal.eq.1 (Cardinal.mk_ord_toType #ι)
  obtain ⟨b, hPb, hgood⟩ := chain_recursion (J := (#ι).ord.ToType) (σ := GLSubext Gd sf f)
    GLSubext.Le GLSubext.Le.refl (fun h1 h2 => h1.trans h2)
    (fun a => complementTotal a.extra ≤ max #ι ℵ₀) (GLSubext.base sf hsf f hfa)
    (complementTotal_le_of_forall _ hκ (fun s hs => by simp [GLSubext.base_extra]))
    (fun j a => ∃ x, a.h.onVertex (d (e j)).1 x = (d (e j)).2)
    (by
      rintro i a b ⟨x, hx⟩ ⟨k, hk, -⟩
      refine ⟨k.onVertex _ x, ?_⟩
      rw [← hx, ← hk]
      rfl)
    (by
      intro i a hPa
      obtain ⟨b, k, hk, himg, hfin, hcov⟩ := hsucc μ hμ X Y sf hsf f hfa a (d (e i)).1 (d (e i)).2
      refine ⟨b, ⟨k, hk, himg⟩, complementTotal_le_of_forall _ hκ (fun s hs => ?_), hcov⟩
      calc #(b.extra s hs)
          ≤ #(↥(k.onVertex s '' a.extra s hs ∪ (b.extra s hs \ k.onVertex s '' a.extra s hs))) :=
            Cardinal.mk_le_mk_of_subset (fun z hz => by
              by_cases h : z ∈ k.onVertex s '' a.extra s hs
              · exact Or.inl h
              · exact Or.inr ⟨hz, h⟩)
        _ ≤ #(k.onVertex s '' a.extra s hs) + #(↥(b.extra s hs \ k.onVertex s '' a.extra s hs)) :=
            Cardinal.mk_union_le _ _
        _ ≤ max #ι ℵ₀ := Cardinal.add_le_of_le hκ
            (Cardinal.mk_image_le.trans ((mk_le_complementTotal _ s hs).trans hPa))
            ((Cardinal.lt_aleph0_iff_set_finite.2 (hfin s hs)).le.trans hκ))
    (by
      intro I _ _ _ hI c hc hPc
      have hIμ : #I < μ := hI.trans_lt (by rw [Cardinal.mk_ord_toType]; exact hι)
      obtain ⟨b, hb, hcover⟩ := hlim μ hμ X Y sf hsf f hfa I hIμ.le c hc
      refine ⟨b, hb, complementTotal_le_of_forall _ hκ (fun s hs => ?_)⟩
      choose kk hkk using hb
      have hsub : b.extra s hs ⊆ ⋃ j, (kk j).onVertex s '' (c j).extra s hs := by
        intro y hy
        obtain ⟨j, k, hk, x, hx, rfl⟩ := hcover s hs y hy
        refine Set.mem_iUnion.2 ⟨j, x, hx, ?_⟩
        apply (b.h.onVertex s).injective
        have h1 := DFunLike.congr_fun ((hkk j).1 s) x
        have h2 := DFunLike.congr_fun (hk s) x
        simp only [Language.Embedding.comp_apply] at h1 h2
        rw [h1, h2]
      have hIκ : #I ≤ max #ι ℵ₀ := hI.trans (by rw [Cardinal.mk_ord_toType]; exact hικ)
      calc #(b.extra s hs) ≤ #(↥(⋃ j, (kk j).onVertex s '' (c j).extra s hs)) :=
            Cardinal.mk_le_mk_of_subset hsub
        _ ≤ Cardinal.sum (fun j => #((kk j).onVertex s '' (c j).extra s hs)) :=
            Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : I => max #ι ℵ₀) := Cardinal.sum_le_sum _ _ (fun j =>
            Cardinal.mk_image_le.trans ((mk_le_complementTotal _ s hs).trans (hPc j)))
        _ = #I * max #ι ℵ₀ := by simp [Cardinal.sum_const]
        _ ≤ max #ι ℵ₀ * max #ι ℵ₀ := mul_le_mul_left hIκ _
        _ = max #ι ℵ₀ := Cardinal.mul_eq_self hκ)
  refine ⟨b.U, b.sg, b.hsg, b.sh, b.hsh, b.g, b.h, b.extra, b.sub, fun i => ?_, hPb⟩
  have := hgood (e.symm i)
  rw [e.apply_symm_apply] at this
  exact this

end
end AEC
end

/-! ### From infra_11_12_bd_succ -/
section
/-!
- result: Claim 11.12, second assertion, in `G_L`: the successor step
- source: source/openai-tex/build/sections/11-geometric-systems.tex:802-804
- step: "include its entries successively by this finite construction, with the preceding
  subextension as base"
- The finite assertion (`FiniteRankCost`) applied to the arrow `U → Y` of the current stage and the
  next entry; the two subextensions compose.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The successor step of the bounded construction, from the finite assertion. -/
theorem infra_11_12_bd_succ (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfin : FiniteRankCost K S W Gd T hT) : BoundedSuccStep K S W Gd T hT := by
  intro μ hμ X Y sf hsf f hfa a t y
  obtain ⟨U', sg', hsg', sh', hsh', g', h', extra', hsub', hcov, hfinp⟩ :=
    hfin μ hμ a.U Y a.sh a.hsh a.h a.sub.2.2.1 (ι := PUnit.{u + 1})
      (fun _ => (⟨t, y⟩ : Σ t : Finset (Fin n), ((Gd.G Y).vertex t).carrier))
      (Cardinal.lt_aleph0_of_finite _)
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := hsub'
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := a.sub
  have hsub : GLSubextension K S W Gd sf (SystemArrow.comp a.sg sg') sh' f (a.g.compArrow g') h'
      (fun s hs => g'.onVertex s '' a.extra s hs ∪ extra' s hs) := by
    refine ⟨?_, ?_, hc3, ?_, ?_, ?_⟩
    · calc SystemArrow.comp (SystemArrow.comp a.sg sg') sh'
          = SystemArrow.comp a.sg (SystemArrow.comp sg' sh') := SystemArrow.ext (fun v => rfl)
        _ = SystemArrow.comp a.sg a.sh := by rw [hc1]
        _ = sf := ha1
    · intro v
      obtain ⟨e1, h1⟩ := ha2 v
      obtain ⟨e2, h2⟩ := hc2 v
      refine ⟨e1.trans e2, fun x => ?_⟩
      show (Gd.F U').carrier v (sg'.onVertex v (a.sg.onVertex v x)) = _
      rw [h2, h1, GeometricArrow.onVertex_castCarrier, castCarrier_trans,
        GeometricArrow.compArrow_onVertex]
      rfl
    · intro t
      rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_assoc, ha4 t, hc4 t]
    · intro t
      rw [GeometricArrow.compArrow_onVertex, ← Language.Embedding.comp_assoc, hc5 t, ha5 t]
    · intro s hs
      obtain ⟨d1, u1⟩ := ha6 s hs
      obtain ⟨d2, u2⟩ := hc6 s hs
      have himg : (a.g.compArrow g').onVertex s '' (Gd.G X).piece s hs =
          g'.onVertex s '' (a.g.onVertex s '' (Gd.G X).piece s hs) := by
        rw [GeometricArrow.compArrow_onVertex, ← Set.image_comp]
        rfl
      rw [himg]
      refine ⟨Disjoint.union_right ?_ ?_, ?_⟩
      · exact (Set.disjoint_image_iff (g'.onVertex s).injective).mpr d1
      · exact d2.mono_left (Set.image_mono (u1 ▸ Set.subset_union_left))
      · rw [← Set.union_assoc, ← Set.image_union, u1, u2]
  refine ⟨⟨U', SystemArrow.comp a.sg sg', W.comp _ _ a.hsg hsg', sh', hsh', a.g.compArrow g', h',
    fun s hs => g'.onVertex s '' a.extra s hs ∪ extra' s hs, hsub⟩, g', hc5,
    fun s hs => Set.subset_union_left, fun s hs => ?_, ?_⟩
  · refine ((Cardinal.lt_aleph0_iff_set_finite.mp (hfinp s hs))).subset ?_
    intro z hz
    rcases hz.1 with h | h
    · exact (hz.2 h).elim
    · exact h
  · exact hcov PUnit.unit

end
end AEC
end

/-! ### From infra_11_12_ch_include -/
section
/-!
- result: Claim 11.12, final assertion, in `G_L`: including the requested coordinates
- source: source/openai-tex/build/sections/11-geometric-systems.tex:818-822
- step: "Request all the latter supporting coordinates in their own vertices, and include them in
  the next subextension using the bounded construction just proved. At every step at most κ
  coordinates are requested and the total new rank remains at most κ."
- The bounded assertion (`BoundedRankCost`) applied to `U → Y` and the requested coordinates; the
  two subextensions compose.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- One round: a later stage containing the requested coordinates, of total rank at most `κ`. -/
theorem infra_11_12_ch_include (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T) (hbd : BoundedRankCost K S W Gd T hT)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (f : PointedSystemMap (Gd.P X) (Gd.P Y))
    (a : GLSubext Gd sf f) (R : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hκμ : κ < μ) (ha : complementTotal a.extra ≤ κ)
    (hR : ∀ s hs, #(R s hs) ≤ κ) :
    ∃ b : GLSubext Gd sf f, a.Le b ∧ complementTotal b.extra ≤ κ ∧
      ∀ s hs y, y ∈ R s hs → ∃ x, b.h.onVertex s x = y := by
  have hι : #(Σ s : {s : Finset (Fin n) // s ∈ L}, ↥(R s.1 s.2)) ≤ κ := by
    have := complementTotal_le_of_forall R hκ hR
    unfold complementTotal at this
    rwa [Cardinal.lift_id] at this
  obtain ⟨U', sg', hsg', sh', hsh', g', h', extra', hsub', hcov, htot'⟩ :=
    hbd μ hμ a.U Y a.sh a.hsh a.h a.sub.2.2.1
      (fun c : Σ s : {s : Finset (Fin n) // s ∈ L}, ↥(R s.1 s.2) =>
        (⟨c.1.1, c.2.1⟩ : Σ t : Finset (Fin n), ((Gd.G Y).vertex t).carrier))
      (hι.trans_lt hκμ)
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := hsub'
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := a.sub
  have hsub : GLSubextension K S W Gd sf (SystemArrow.comp a.sg sg') sh' f (a.g.compArrow g') h'
      (fun s hs => g'.onVertex s '' a.extra s hs ∪ extra' s hs) := by
    refine ⟨?_, ?_, hc3, ?_, ?_, ?_⟩
    · calc SystemArrow.comp (SystemArrow.comp a.sg sg') sh'
          = SystemArrow.comp a.sg (SystemArrow.comp sg' sh') := SystemArrow.ext (fun v => rfl)
        _ = SystemArrow.comp a.sg a.sh := by rw [hc1]
        _ = sf := ha1
    · intro v
      obtain ⟨e1, h1⟩ := ha2 v
      obtain ⟨e2, h2⟩ := hc2 v
      refine ⟨e1.trans e2, fun x => ?_⟩
      show (Gd.F U').carrier v (sg'.onVertex v (a.sg.onVertex v x)) = _
      rw [h2, h1, GeometricArrow.onVertex_castCarrier, castCarrier_trans,
        GeometricArrow.compArrow_onVertex]
      rfl
    · intro t
      rw [GeometricArrow.compArrow_onVertex, Language.Embedding.comp_assoc, ha4 t, hc4 t]
    · intro t
      rw [GeometricArrow.compArrow_onVertex, ← Language.Embedding.comp_assoc, hc5 t, ha5 t]
    · intro s hs
      obtain ⟨d1, u1⟩ := ha6 s hs
      obtain ⟨d2, u2⟩ := hc6 s hs
      have himg : (a.g.compArrow g').onVertex s '' (Gd.G X).piece s hs =
          g'.onVertex s '' (a.g.onVertex s '' (Gd.G X).piece s hs) := by
        rw [GeometricArrow.compArrow_onVertex, ← Set.image_comp]
        rfl
      rw [himg]
      refine ⟨Disjoint.union_right ?_ ?_, ?_⟩
      · exact (Set.disjoint_image_iff (g'.onVertex s).injective).mpr d1
      · exact d2.mono_left (Set.image_mono (u1 ▸ Set.subset_union_left))
      · rw [← Set.union_assoc, ← Set.image_union, u1, u2]
  refine ⟨⟨U', SystemArrow.comp a.sg sg', W.comp _ _ a.hsg hsg', sh', hsh', a.g.compArrow g', h',
    fun s hs => g'.onVertex s '' a.extra s hs ∪ extra' s hs, hsub⟩, ⟨g', hc5,
    fun s hs => Set.subset_union_left⟩, complementTotal_le_of_forall _ hκ (fun s hs => ?_), ?_⟩
  · calc #(↥(g'.onVertex s '' a.extra s hs ∪ extra' s hs))
        ≤ #(g'.onVertex s '' a.extra s hs) + #(extra' s hs) := Cardinal.mk_union_le _ _
      _ ≤ κ := Cardinal.add_le_of_le hκ
          (Cardinal.mk_image_le.trans ((mk_le_complementTotal _ s hs).trans ha))
          ((mk_le_complementTotal _ s hs).trans (htot'.trans (max_le (hι) hκ)))
  · intro s hs y hy
    exact hcov ⟨⟨s, hs⟩, ⟨y, hy⟩⟩

end
end AEC
end

/-! ### From infra_11_12_ch_support -/
section
/-!
- result: Claim 11.12, final assertion, in `G_L`: finite target supports
- source: source/openai-tex/build/sections/11-geometric-systems.tex:814-819
- step: "Choose relative bases for the current subextension over X. Each gained basis element in
  vertex t has a finite support in the fixed target basis, consisting of old coordinates and
  coordinates of C_{s^Y} with s ⊆ t. ... At every step at most κ coordinates are requested"
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A piece element of a pointed system is a point of its vertex (Definition 11.1: the union of
the pieces is independent in the top vertex; points descend along the strong pointed inclusion,
Corollary 10.10). -/
theorem GeometricSystem.IsPointed.piece_inPoint {K : AbstractElementaryClass.{u}}
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    {s : Finset (Fin n)} (hs : s ∈ L) {z : (X.vertex s).carrier} (hz : z ∈ X.piece s hs) :
    InPointSet D (X.vertex s) (PX.copy s) z := by
  have h1 : pointIndep D (X.vertex Finset.univ) (PX.copy Finset.univ)
      {X.le (Finset.subset_univ s) z} :=
    PX.piece_indep _ (Set.finite_singleton _) (by rintro y rfl; exact ⟨s, hs, z, hz, rfl⟩)
  have h2 := (pointIndep_singleton_iff D hD _ _ (X.inK _) _).mp h1
  obtain ⟨x, hx, hxP⟩ := infra_10_10_inPoint_down hD hls0
    (A := ⟨X.vertex s, PX.copy s, PX.copy_strong s, PX.copy_delta s⟩)
    (B := ⟨X.vertex Finset.univ, PX.copy Finset.univ, PX.copy_strong _, PX.copy_delta _⟩)
    (X.le (Finset.subset_univ s)) (X.le_strong _) (PX.copy_comm _) h2 ⟨z, rfl⟩
  have : x = z := (X.le (Finset.subset_univ s)).injective hx
  subst this
  exact hxP

/-- The requested coordinates of one round: at most `κ` coordinates of the specified complementary
pieces supporting every gained basis element of the current stage. -/
theorem infra_11_12_ch_support (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X Y : W.Object μ hμ}
    {sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {f : PointedSystemMap (Gd.P X) (Gd.P Y)}
    (Q : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier) (hQ : (Gd.G Y).IsWitnessingPartition Q)
    (hfQ : ∀ s hs, f.onVertex s '' (Gd.G X).piece s hs ⊆ Q s hs)
    (a : GLSubext Gd sf f) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (ha : complementTotal a.extra ≤ κ) :
    ∃ R : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier,
      (∀ s hs, R s hs ⊆ targetComplement Gd f Q s hs) ∧ (∀ s hs, #(R s hs) ≤ κ) ∧
        a.SupportedBy Gd R := by
  classical
  have hpt : ∀ t (ht : t ∈ L) z, z ∈ a.extra t ht →
      a.h.onVertex t z ∈ PointClosureOf ((Gd.G Y).indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ w, w ∈ Q s hs ∧ (Gd.G Y).le hst w = y} := by
    intro t ht z hz
    have hzU : z ∈ (Gd.G a.U).piece t ht := by
      rw [← (a.sub.2.2.2.2.2 t ht).2]; exact Or.inr hz
    have hzP := (Gd.P a.U).piece_inPoint hD hls0 ht hzU
    have hyP := infra_10_10_inPoint_up
      (A := ⟨_, (Gd.P a.U).copy t, (Gd.P a.U).copy_strong t, (Gd.P a.U).copy_delta t⟩)
      (B := ⟨_, (Gd.P Y).copy t, (Gd.P Y).copy_strong t, (Gd.P Y).copy_delta t⟩)
      (a.h.onVertex t) (a.h.onVertex_strong t) (a.h.pointed t) hzP
    have : a.h.onVertex t z ∈ (Gd.G Y).inP t := by rw [(Gd.P Y).inP_eq t]; exact hyP
    rwa [hQ.2.2 t] at this
  have hF : ∀ c : Σ t : {t : Finset (Fin n) // t ∈ L}, ↥(a.extra t.1 t.2),
      ∃ F : Set ((Gd.G Y).vertex c.1.1).carrier,
        F ⊆ {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ c.1.1, ∃ w, w ∈ Q s hs ∧ (Gd.G Y).le hst w = y} ∧
          F.Finite ∧ InFiniteClosure ((Gd.G Y).indep c.1.1) F (a.h.onVertex c.1.1 c.2.1) :=
    fun c => (hpt c.1.1 c.1.2 c.2.1 c.2.2).2
  choose F hFsub hFfin hFcl using hF
  have htot : #(Σ t : {t : Finset (Fin n) // t ∈ L}, ↥(a.extra t.1 t.2)) ≤ κ := by
    have := ha
    unfold complementTotal at this
    rwa [Cardinal.lift_id] at this
  refine ⟨fun s hs => {w | w ∈ targetComplement Gd f Q s hs ∧
      ∃ c, ∃ hst : s ⊆ c.1.1, (Gd.G Y).le hst w ∈ F c}, fun s hs w hw => hw.1,
    fun s hs => ?_, ?_⟩
  · have hfin : ∀ c : Σ t : {t : Finset (Fin n) // t ∈ L}, ↥(a.extra t.1 t.2),
        ({w | ∃ hst : s ⊆ c.1.1, (Gd.G Y).le hst w ∈ F c} : Set ((Gd.G Y).vertex s).carrier).Finite := by
      intro c
      by_cases hst : s ⊆ c.1.1
      · refine ((hFfin c).preimage ((Gd.G Y).le hst).injective.injOn).subset ?_
        rintro w ⟨h', hw⟩
        exact hw
      · refine Set.finite_empty.subset ?_
        rintro w ⟨h', _⟩
        exact (hst h').elim
    calc #({w | w ∈ targetComplement Gd f Q s hs ∧
          ∃ c, ∃ hst : s ⊆ c.1.1, (Gd.G Y).le hst w ∈ F c} : Set ((Gd.G Y).vertex s).carrier)
        ≤ #(↥(⋃ c, ({w | ∃ hst : s ⊆ c.1.1, (Gd.G Y).le hst w ∈ F c} :
            Set ((Gd.G Y).vertex s).carrier))) :=
          Cardinal.mk_le_mk_of_subset (fun w hw => Set.mem_iUnion.2 hw.2)
      _ ≤ Cardinal.sum (fun c => #({w | ∃ hst : s ⊆ c.1.1, (Gd.G Y).le hst w ∈ F c} :
            Set ((Gd.G Y).vertex s).carrier)) := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : (Σ t : {t : Finset (Fin n) // t ∈ L}, ↥(a.extra t.1 t.2)) => ℵ₀) :=
          Cardinal.sum_le_sum _ _ (fun c => (Cardinal.lt_aleph0_iff_set_finite.2 (hfin c)).le)
      _ = #(Σ t : {t : Finset (Fin n) // t ∈ L}, ↥(a.extra t.1 t.2)) * ℵ₀ := by
          simp [Cardinal.sum_const]
      _ ≤ κ * κ := mul_le_mul htot hκ (zero_le) (zero_le)
      _ = κ := Cardinal.mul_eq_self hκ
  · intro t ht z hz
    refine ⟨(hpt t ht z hz).1, F ⟨⟨t, ht⟩, ⟨z, hz⟩⟩, ?_, hFfin ⟨⟨t, ht⟩, ⟨z, hz⟩⟩, hFcl ⟨⟨t, ht⟩, ⟨z, hz⟩⟩⟩
    intro y hy
    obtain ⟨s, hs, hst, w, hw, rfl⟩ := hFsub _ hy
    by_cases hold : w ∈ f.onVertex s '' (Gd.G X).piece s hs
    · exact ⟨s, hs, hst, w, Or.inl hold, rfl⟩
    · exact ⟨s, hs, hst, w, Or.inr ⟨⟨hw, hold⟩, ⟨⟨t, ht⟩, ⟨z, hz⟩⟩, hst, hy⟩, rfl⟩

end
end AEC
end

/-! ### From infra_11_12_cu_indep -/
section
/-!
- result: Claim 11.12, final assertion: the new pieces are independent
- source: source/openai-tex/build/sections/11-geometric-systems.tex:825-827
- step: "These sets are independent, together with the pieces of X, because they are subsets of the
  target partition."
- A family of sets `P` of a pointed system `U` whose images under an arrow `h : U → Y` of `G_L`
  lie in a witnessing partition `Q` of `Y` is disjoint and independent in the top of `U`: the top
  vertex map preserves and reflects point independence (Theorem 10.5, aec.tex 4012 "Strong
  embeddings over M₀ preserve and reflect both membership in P and finite independence").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_11_12_cu_reflect -/
section
/-!
- result: Claim 11.12, final assertion: spans reflect along the union map
- source: source/openai-tex/build/sections/11-geometric-systems.tex:827-830
- step: "They span every union vertex over its old pieces: an element occurs at a stage, is spanned
  there by the gained pieces and the old pieces, and the finite target supports of those gained
  pieces were requested at the next stage." The span is computed in `Y` (the target supports) and
  read back in the union vertex: aec.tex 4012 "Strong embeddings over M₀ preserve and reflect both
  membership in P and finite independence"; 4340 "All closures and independence assertions are
  computed in a common containing pointed model."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_11_12_cu_span -/
section
/-!
- result: Claim 11.12, final assertion: the span identities in both directions
- source: source/openai-tex/build/sections/11-geometric-systems.tex:830-833
- step: "They span every union vertex over its old pieces ... Conversely the closed P-set of each
  union vertex contains all the indicated coordinates below its label. Thus the span identities hold
  in both directions."
- If new pieces `P` of a pointed system lie in the point sets, and every element of the named pieces
  at `s` is in the closure of the new pieces below `s`, then every `P(U_t)` is the closure of the
  new pieces below `t` (closures in the vertex pregeometry, Theorem 10.5, as matroids, Lemma 11.4).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_11_12_fb_contra -/
section
/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:796-799
- step: "This is impossible by Claim 11.11: the free lift of its fresh singleton marginal must be
  fresh over U, whereas a_n ∈ P(U_s)."
- Claim 11.11's first clause (`FreeLiftFresh`) applied to `tp(a_k/X)` and its lift `tp(a_k/U)`
  along `X → U`: freshness over `U` through the identity arrow puts `a_k` outside `U`'s own piece.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- `tp(a_k/U)` is not free from `X`: Claim 11.11. -/
theorem infra_11_12_fb_contra (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfresh : FreeLiftFresh K S W Gd T hT)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X U Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (sg : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
    (hsg : W.permitted (X := X) (Y := U) sg)
    (sh : SystemArrow K S (W.asSystem _ U) (W.asSystem _ Y))
    (f : PointedSystemMap (Gd.P X) (Gd.P Y)) (g : GeometricArrow K (Gd.G X) (Gd.G U))
    (h : PointedSystemMap (Gd.P U) (Gd.P Y))
    (extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier)
    {ι : Type u} (dU : ι → Occurrence K S (W.asSystem _ U))
    (s : Finset (Fin n)) (hs : s ∈ L) (a : ℕ → ((Gd.G U).vertex s).carrier)
    (hset : FreshSequenceSetting K S W Gd sf sg hsg sh f g h extra dU s hs a) (k : ℕ) :
    ¬ General.IsTiedFree sg (singleOver sg hsg (seqOcc K S W Gd hs a k))
      (selfTuple W U (seqOcc K S W Gd hs a k)) (Equiv.refl _) := by
  classical
  intro hk
  obtain ⟨hfa, hsub, -, -, ha, hfr⟩ := hset
  obtain ⟨-, hagg, -, hgP, -, hpiece⟩ := hsub
  -- the identity arrow of `U`'s face
  let idG : GeometricArrow K (Gd.G U) (Gd.G U) :=
    { onVertex := fun t => Language.Embedding.refl K.τ ((Gd.G U).vertex t).carrier
      onVertex_strong := fun t => K.strong_refl _ ((Gd.G U).inK t)
      comm := fun _ => by ext; rfl
      extends_piece := fun s hs => by
        rintro _ ⟨z, hz, rfl⟩
        exact hz
      indep_image := fun t S => iff_of_eq (congrArg ((Gd.G U).indep t) (Set.image_id S).symm) }
  have hidP : idG.IsPointed (Gd.P U) (Gd.P U) := fun t => by ext; rfl
  have hidA : SchemeFacesAgree idG (SystemArrow.refl _) (Gd.F U) (Gd.F U) :=
    fun v => ⟨rfl, fun x => rfl⟩
  have cc : ∀ {s t : Finset (Fin n)} (h : s = t) (x : ((Gd.G U).vertex t).carrier),
      castCarrier h (castCarrier h.symm x) = x := by
    intro s t h x; subst h; rfl
  have hvt : (Gd.F U).vertex ((Gd.F U).vertex.symm s) = s := (Gd.F U).vertex.apply_symm_apply s
  have hval : ∀ (hv : (Gd.F U).vertex ((Gd.F U).vertex.symm s) = s),
      castCarrier hv ((Gd.F U).carrier ((Gd.F U).vertex.symm s)
        (((Gd.F U).carrier ((Gd.F U).vertex.symm s)).symm
          (castCarrier ((Gd.F U).vertex.apply_symm_apply s).symm (a k)))) = a k := by
    intro hv
    rw [((Gd.F U).carrier ((Gd.F U).vertex.symm s)).apply_symm_apply
      (castCarrier ((Gd.F U).vertex.apply_symm_apply s).symm (a k))]
    exact cc hv (a k)
  have hfr1 : JointlyFreshIndexed g (fun _ : PUnit.{u + 1} => s) (fun _ => hs)
      (fun _ => a k) :=
    JointlyFreshIndexed.comp hfr (fun _ : PUnit.{u + 1} => k) (fun _ _ _ => Subsingleton.elim _ _)
  have hpre : ∃ hv : (Gd.F U).vertex ((seqOcc K S W Gd hs a k).1) = s,
      JointlyFreshIndexed g (fun _ : PUnit.{u + 1} => s) (fun _ => hs)
        (fun _ => castCarrier hv ((Gd.F U).carrier ((seqOcc K S W Gd hs a k).1)
          ((seqOcc K S W Gd hs a k).2))) := by
    refine ⟨hvt, ?_⟩
    have : (fun _ : PUnit.{u + 1} => castCarrier hvt ((Gd.F U).carrier
        ((seqOcc K S W Gd hs a k).1) ((seqOcc K S W Gd hs a k).2))) = fun _ => a k :=
      funext fun _ => hval hvt
    convert hfr1 using 1
    exact this
  obtain ⟨hv', ⟨-, -, extra', hdisj, -, hmem⟩, -⟩ :=
    hfresh μ hμ X U sg hsg (singleOver sg hsg (seqOcc K S W Gd hs a k))
      (selfTuple W U (seqOcc K S W Gd hs a k)) (Equiv.refl _) (Equiv.refl _) s hs g g idG rfl rfl
      hgP hgP hidP hk hagg hagg hidA hpre
  have h1 := hmem PUnit.unit
  have h1' : a k ∈ extra' s hs := by
    exact (hval hv') ▸ h1
  have h2 : a k ∈ idG.onVertex s '' (Gd.G U).piece s hs := by
    refine ⟨a k, ?_, rfl⟩
    rw [← (hpiece s hs).2]
    exact Or.inr (ha k)
  exact Set.disjoint_left.mp (hdisj s hs) h2 h1'

end
end AEC
end

/-! ### From infra_11_12_fb_descend -/
section
/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:792-795
- step: restricting the base of a tied product along g : X → A, when the second factor over A is tied free from X.
- excerpt: aec.tex 4478 "The base-change rule of Proposition 6.12, together with the freeness of a_n over V_n from X, gives that a_n and d have product over X."
- note: proved (Dec 15): restrict the realization x of p along g (Galois equality restricts, by associativity of composition); the free factor is free over X by infra_79s_tied_trans. REPAIR OF STUB DECOMPOSITION: the hypothesis Nonempty S.Vertex (so that the level of the host of x is at least μ, W.vertex_card) is discharged in the assembly by the scheme face of G_L (a vertex for the empty label).
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fb_product` along aec.tex 4470-4478. REPAIR OF ENGLISH PROOF: see infra_11_12_fb_swap; this is the restriction step, by transitivity of tied free lifts (`infra_79s_tied_trans`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A tied product over A restricts to a tied product over X when the second factor is tied
free over A from X (aec.tex 4478). -/
theorem infra_11_12_fb_descend {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) (hS : Nonempty S.Vertex) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X A : W.Object μ hμ)
        (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
        (hg : W.permitted (X := X) (Y := A) g)
        (p q joint : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx),
        p.ν = μ → q.ν = μ → joint.ν = μ → #p.idx < μ → #q.idx < μ →
        General.IsTiedFreeMixed g (q.restrict g hg) q (Equiv.refl _) →
        General.IsProductTied p q joint e →
        General.IsProductTied (p.restrict g hg) (q.restrict g hg) (joint.restrict g hg) e := by
  refine ⟨T5, ⟨subset_rfl, hT5.2.1, hT5.2.2⟩, ?_⟩
  intro μ hμT hμ X A g hg p q joint e hp hq hj hpi hqi hqfree hprod
  obtain ⟨x, ex, hpx, y, ey, hfree, hjx⟩ := hprod
  have hres : ∀ {I : Type u} (t1 t2 : TupleOver K S W hμ A) (e1 : t1.idx ≃ I) (e2 : t2.idx ≃ I),
      SameGaloisType t1 t2 e1 e2 → SameGaloisType (t1.restrict g hg) (t2.restrict g hg) e1 e2 := by
    rintro I t1 t2 e1 e2 ⟨ρ, hρ, top, f1, f2, h1, h2, h3, h4⟩
    refine ⟨ρ, hρ, top, f1, f2, h1, h2, fun v => ?_, h4⟩
    show (f1.onVertex v).comp ((t1.incl.onVertex v).comp (g.onVertex v)) =
      (f2.onVertex v).comp ((t2.incl.onVertex v).comp (g.onVertex v))
    rw [← FirstOrder.Language.Embedding.comp_assoc, h3 v, FirstOrder.Language.Embedding.comp_assoc]
  have hle : μ ≤ x.ν := by
    obtain ⟨v⟩ := hS
    have a := W.vertex_card hμ A v
    have b := W.vertex_card x.hν x.host v
    have h1 := Cardinal.mk_le_of_injective (x.incl.onVertex v).injective
    exact (a.symm.trans_le h1).trans_eq b
  refine ⟨x.restrict g hg, ex, hres p x ex (Equiv.refl _) hpx, y, ey, ?_, ?_⟩
  have h := infra_79s_tied_trans hW g hg x.incl x.incl_arrow (q.restrict g hg) q y (Equiv.refl _) ey
    le_rfl hle hqfree hfree
  · exact h
  · obtain ⟨ρ, hρ, top, f1, f2, h1, h2, h3, h4⟩ := hjx
    refine ⟨ρ, hρ, top, f1, f2, h1, h2, fun v => ?_, fun i => by rcases i with i | i <;> exact h4 _⟩
    show (f1.onVertex v).comp ((joint.incl.onVertex v).comp (g.onVertex v)) =
      (f2.onVertex v).comp ((y.incl.onVertex v).comp ((x.incl.onVertex v).comp (g.onVertex v)))
    have h3v : (f1.onVertex v).comp (joint.incl.onVertex v) =
        (f2.onVertex v).comp ((y.incl.onVertex v).comp (x.incl.onVertex v)) := h3 v
    rw [← FirstOrder.Language.Embedding.comp_assoc, h3v]
    rfl

end
end AEC
end

/-! ### From infra_11_12_fb_dominated -/
section
/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:795-796
- step: "Domination of U over X + d now makes tp(a_n/U) free from X."
- From the product of `a_k` and `d` over `X` and `U` all-dominated over `X + d` (Definition 7.4):
  the realized type of `a_k` over `U` is the tied free lift of its type over `X`.
- This is Proposition 7.5(3) (aec.tex 2888 "In an actual coupling, if a bounded tuple x has product with
  b over X, then tp(x/Y) is free from X") for the scheme `G_L`, with `Y = U`, `b = d`, `x = a_k`. The
  repo has 7.5(3) only for single-model schemes (`general_75_product_free`, `oneVertexShape`); the
  any-scheme form is a Section 7 general port.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem fbd_tuple_eq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {ν : Cardinal.{u}} {hν : ν ∈ W.eligible} {host : W.Object ν hν}
    {i1 i2 : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν host)}
    {h1 : W.permitted (X := A) (Y := host) i1} {h2 : W.permitted (X := A) (Y := host) i2}
    {idx : Type u} {v1 v2 : idx → Occurrence K S (W.asSystem hν host)}
    (hi : i1 = i2) (hv : v1 = v2) :
    (⟨ν, hν, host, i1, h1, idx, v1⟩ : TupleOver K S W hμ A) = ⟨ν, hν, host, i2, h2, idx, v2⟩ := by
  subst hi hv
  rfl

theorem fbd_productTied_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {p p' q q' J J' : TupleOver K S W hμ A}
    (hp : p = p') (hq : q = q') (hJ : J = J')
    {e : p.idx ⊕ q.idx ≃ J.idx} {e' : p'.idx ⊕ q'.idx ≃ J'.idx} (he : HEq e e')
    (h : General.IsProductTied p q J e) : General.IsProductTied p' q' J' e' := by
  subst hp hq hJ
  cases he
  exact h

theorem fbd_tiedFree_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
    {f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B)}
    {q q' : TupleOver K S W hμ A} {qB : TupleOver K S W hμ B}
    (hq : q = q') {e : q.idx ≃ qB.idx} {e' : q'.idx ≃ qB.idx} (he : HEq e e')
    (h : General.IsTiedFree f q qB e) : General.IsTiedFree f q' qB e' := by
  subst hq
  cases he
  exact h

theorem fbd_comp_refl {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X U : SystemObject K S} (sg : SystemArrow K S X U) :
    SystemArrow.comp sg (SystemArrow.refl U) = sg :=
  SystemArrow.ext (fun v => by ext x; rfl)

/-- Domination turns the product over `X` into freeness of `tp(a_k/U)` from `X`. -/
theorem infra_11_12_fb_dominated (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
    (hprod : FreshSequenceProduct K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FreshSequenceFree K S W Gd T' hT' := by
  obtain ⟨T1, hE, hFree⟩ := general_proposition_7_5_scheme_product_free W hpack T hTe
  have hEe : EligibleSubclass W.eligible T1 := EligibleSubclass.trans hE hTe
  refine ⟨T1, hE, ⟨hEe.1, hEe.2.1⟩, ?_⟩
  intro μ hμ X U Y sf sg hsg sh f g h extra ι dU s hs a hset
  have hset' := hset
  obtain ⟨-, -, hfin, hAll, -, -⟩ := hset'
  obtain ⟨k, hk⟩ := hprod μ (hE.1 hμ) X U Y sf sg hsg sh f g h extra dU s hs a hset
  refine ⟨k, ?_⟩
  let o := seqOcc K S W Gd hs a k
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ (hEe.1 hμ)
  have hbd : #ι < μ := (Cardinal.lt_aleph0_of_finite ι).trans_le hinf
  have hone : #(selfTuple W U o).idx < μ := by
    show #(PUnit.{u + 1}) < μ
    exact (by simp : #(PUnit.{u + 1}) < ℵ₀).trans_le hinf
  have hcr := fbd_comp_refl sg
  have hprod' : General.IsProductTied ((selfTuple W U o).restrict sg hsg)
      (General.infra_75_markOver sg hsg (selfTuple W U o) dU)
      (General.infra_75_jointOver sg hsg (selfTuple W U o) dU) (Equiv.refl _) := by
    refine fbd_productTied_congr ?_ ?_ ?_ HEq.rfl hk
    · exact fbd_tuple_eq hcr.symm rfl
    · exact fbd_tuple_eq hcr.symm rfl
    · refine fbd_tuple_eq hcr.symm (funext fun t => ?_)
      cases t <;> rfl
  have hfree := hFree μ hμ (hEe.1 hμ) sg hsg dU hbd hAll (selfTuple W U o) rfl hone hprod'
  refine fbd_tiedFree_congr ?_ HEq.rfl
    (fun seq {ι'} Z Z0 h1 h2 h3 h4 => hfree seq Z Z0 h1 h2 h3 h4)
  exact fbd_tuple_eq hcr.symm rfl

end
end AEC
end

/-! ### From infra_11_12_fb_join -/
section
/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:791
- step: a tuple b realized in B and a tuple over B that is tied free from A have product over A (Proposition 6.12's definition of p ⊗ q).
- excerpt: aec.tex 4476 "Hence d and a_n have product over V_n."; 2688 "realize p in an extension B ≥ A and then realize q^B in a further extension. The joint type of (x, y) over A, denoted p ⊗ q"
- note: proved (Dec 15): the definition of IsProductTied with x = asTuple f hf b and y = p; tied freeness at one level is the mixed form.
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fb_product` along aec.tex 4470-4478.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Realizing b in B and then a tuple over B tied free from A gives the product over A
(aec.tex 2688, 4476). -/
theorem infra_11_12_fb_join {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) {ι : Type u}
    (b : ι → Occurrence K S (W.asSystem hμ B)) (p : TupleOver K S W hμ B)
    (hfree : General.IsTiedFree f (p.restrict f hf) p (Equiv.refl _)) :
    General.IsProductTied (asTuple f hf b) (p.restrict f hf) ((asTuple f hf b).join p)
      (Equiv.refl _) := by
  refine ⟨asTuple f hf b, Equiv.refl _, SameGaloisType.refl _, p, Equiv.refl _, hfree, ?_⟩
  have key : ∀ e1 : ((asTuple f hf b).join p).idx ≃ ((asTuple f hf b).idx ⊕ p.idx),
      e1 = Equiv.refl _ →
      SameGaloisType ((asTuple f hf b).join p) ((asTuple f hf b).join p) e1 (Equiv.refl _) := by
    rintro e1 rfl
    exact SameGaloisType.refl _
  exact key _ (by ext x; rcases x with x | x <;> rfl)

end
end AEC
end

/-! ### From infra_11_12_fb_local -/
section
/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:788-791
- step: Proposition 6.13 at the limit of an ω-witnessing chain: a finite tuple over the top stage V_ω is tied free from some stage V_n.
- excerpt: aec.tex 4476 "The tuple d is finite, so Proposition 6.13 at the limit of cofinality ω makes the actual type tp(d/V_ω; U) free from some V_n."
- note: proved (Dec 15): the stages C.stage (eω.symm n) form a General.SameLevelChain of length ω with union C.stage ⊤ (the top stage is no successor in WithTop L.δ, so continuity covers it), and infra_613s_local applies since a finite tuple has |p| < ℵ₀ = cof ω. REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fb_product` along aec.tex 4470-4478. The stages of a witnessing chain indexed by ω form a same-level chain whose union is the top stage (continuity of Definition 7.10), and `infra_613s_local` applies.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Proposition 6.13 on the stages of a witnessing chain for an ω-list (aec.tex 4476). -/
theorem infra_11_12_fb_local {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ) (L : TupleList W hμ X)
        [LinearOrder L.δ] (eω : L.δ ≃o ℕ) (C : General.TiedListWitnessingChain L)
        (p : TupleOver K S W hμ (C.stage ⊤)), p.ν = μ → Finite p.idx →
        ∃ i : L.δ, General.IsTiedFree (C.step (le_top : (i : WithTop L.δ) ≤ ⊤))
          (p.restrict (C.step (le_top : (i : WithTop L.δ) ≤ ⊤)) (C.step_arrow le_top)) p
          (Equiv.refl _) := by
  obtain ⟨T, hT, H⟩ := infra_613s_local W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro μ hμT hμ X L _ eω C p hpν hfin
  classical
  have hn : ∀ i : Ordinal.{u}, i < Ordinal.omega0 → ∃ n : ℕ, i = n :=
    fun i hi => Ordinal.lt_omega0.1 hi
  let toN : (i : Ordinal.{u}) → i < Ordinal.omega0 → ℕ := fun i hi => Classical.choose (hn i hi)
  have toN_spec : ∀ i hi, i = (toN i hi : Ordinal.{u}) := fun i hi => Classical.choose_spec (hn i hi)
  let st : (i : Ordinal.{u}) → i < Ordinal.omega0 → WithTop L.δ :=
    fun i hi => ((eω.symm (toN i hi) : L.δ) : WithTop L.δ)
  have st_mono : ∀ {i j : Ordinal.{u}} (hi : i < Ordinal.omega0) (hj : j < Ordinal.omega0),
      i ≤ j → st i hi ≤ st j hj := by
    intro i j hi hj hij
    have h : toN i hi ≤ toN j hj := by
      have h' := hij
      rw [toN_spec i hi, toN_spec j hj] at h'
      exact_mod_cast h'
    exact WithTop.coe_le_coe.2 (eω.symm.monotone h)
  have hnat : ∀ n : ℕ, (n : Ordinal.{u}) < Ordinal.omega0 := fun n => Ordinal.lt_omega0.2 ⟨n, rfl⟩
  -- the top stage is the union of the stages below it (continuity of Definition 7.10)
  have hjoint : ∀ x : Occurrence K S (W.asSystem hμ (C.stage ⊤)),
      ∃ (i : Ordinal.{u}) (hi : i < Ordinal.omega0)
        (y : Occurrence K S (W.asSystem hμ (C.stage (st i hi)))),
        (C.step (le_top : st i hi ≤ ⊤)).mapOcc y = x := by
    rintro ⟨v, x⟩
    have hnc : ∀ i : WithTop L.δ, ¬ i ⋖ ⊤ := by
      intro i hi
      induction i using WithTop.recTopCoe with
      | top => exact lt_irrefl _ hi.lt
      | coe a =>
        have h1 : (a : WithTop L.δ) < ((eω.symm (eω a + 1) : L.δ) : WithTop L.δ) := by
          refine WithTop.coe_lt_coe.2 ?_
          rw [← eω.lt_iff_lt, OrderIso.apply_symm_apply]
          exact Nat.lt_succ_self _
        exact hi.2 h1 (WithTop.coe_lt_top _)
    have hne : ∃ i : WithTop L.δ, i < ⊤ := ⟨((eω.symm 0 : L.δ) : WithTop L.δ), WithTop.coe_lt_top _⟩
    obtain ⟨i, hi, y, hy⟩ := C.continuous ⊤ hnc hne v x
    induction i using WithTop.recTopCoe with
    | top => exact absurd hi (lt_irrefl _)
    | coe a =>
      refine ⟨(eω a : Ordinal.{u}), hnat _, ?_⟩
      have hle : (a : WithTop L.δ) ≤ st (eω a) (hnat _) := by
        have h := toN_spec (eω a : Ordinal.{u}) (hnat _)
        have h' : toN (eω a) (hnat _) = eω a := by exact_mod_cast h.symm
        refine WithTop.coe_le_coe.2 (le_of_eq ?_)
        rw [h', OrderIso.symm_apply_apply]
      refine ⟨⟨v, (C.step hle).onVertex v y⟩, ?_⟩
      have hc := DFunLike.congr_fun (C.step_comp hle (le_top : st (eω a) (hnat _) ≤ ⊤) v) y
      simp only [Language.Embedding.comp_apply] at hc
      change (⟨v, (C.step (le_top : st (eω a) (hnat _) ≤ ⊤)).onVertex v
        ((C.step hle).onVertex v y)⟩ : Occurrence K S (W.asSystem hμ (C.stage ⊤))) = ⟨v, x⟩
      rw [hc, hy]
  let Ch : General.SameLevelChain W hμ :=
    { δ := Ordinal.omega0
      hlim := ⟨Ordinal.omega0_pos, Ordinal.isSuccLimit_omega0⟩
      obj := fun i hi => C.stage (st i hi)
      le := fun hi hj hij => C.step (st_mono hi hj hij)
      le_arrow := fun hi hj hij => C.step_arrow _
      le_comp := fun hi hj hk hij hjk => SystemArrow.ext fun v => C.step_comp _ _ v
      unionObj := C.stage ⊤
      toUnion := fun i hi => C.step (le_top : st i hi ≤ ⊤)
      toUnion_arrow := fun i hi => C.step_arrow _
      toUnion_comp := fun hi hj hij => SystemArrow.ext fun v => C.step_comp _ _ v
      joint := hjoint }
  have hfinlt : #p.idx < ℵ₀ := Cardinal.lt_aleph0_of_finite _
  have hcof : #p.idx < Ch.δ.cof := by
    show #p.idx < (Ordinal.omega0).cof
    rw [Ordinal.cof_omega0]; exact hfinlt
  obtain ⟨i, hi, hfree⟩ := H μ hμT hμ Ch p hpν (hfinlt.trans_le (W.eligible_infinite μ hμ)) hcof
  exact ⟨eω.symm (toN i hi), hfree⟩

end
end AEC
end

/-! ### From infra_11_12_fb_source_congr -/
section
/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/06-calculus.tex:574-576
- step: tied freeness of a lift depends only on the Galois type of the tuple it lifts: a lift of q' tied free over A is a tied free lift of every q with the same Galois type over A.
- excerpt: aec.tex 2688 "realize $ q^{B} $ in a further extension. The joint type of $ (x, y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices."
- note: proved (Dec 15) from infra_79s_tiedFreeMixed_left_congr and infra_79s_diagramEq_of_sameGalois. REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fb_congr` (step (b) of its plan). The product p ⊗ q reads only the type q, so a tied free lift of a tuple q' with tp(q') = tp(q) serves for q.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Tied freeness of a lift is invariant under Galois-type equality of the lifted tuple
(aec.tex 2688). -/
theorem infra_11_12_fb_source_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (q q' : TupleOver K S W hν A) (y : TupleOver K S W hμ B)
    (eq : q.idx ≃ q'.idx) (e' : q'.idx ≃ y.idx)
    (hlen : #q.idx < ν) (hgal : SameGaloisType q q' eq (Equiv.refl _))
    (htied : General.IsTiedFreeMixed f q' y e') :
    General.IsTiedFreeMixed f q y (eq.trans e') := by
  have hlen' : #q'.idx < ν := (Cardinal.mk_congr eq).symm.trans_lt hlen
  exact infra_79s_tiedFreeMixed_left_congr f (q := q') (q' := q) (qB := y) e' eq htied
    (fun {β} Z hβ => by
      have hs : #(q'.idx ⊕ β) < ν := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hν) hlen' hβ
      have D := infra_79s_diagramEq_of_sameGalois hgal Z
        (infra_79s_lt_host q (alignJoint eq (typeJoint (p := q) Z)) hs)
        (infra_79s_lt_host q' (alignJoint (Equiv.refl _) (typeJoint (p := q') Z)) hs)
      refine infra_79s_dEq_transport D (Equiv.sumCongr eq (Equiv.refl β)) ?_ ?_
      · rintro (k | x)
        · change typeJoint (p := q) Z (Sum.inl k) = typeJoint (p := q) Z (Sum.inl (eq.symm (eq k)))
          rw [Equiv.symm_apply_apply]
        · rfl
      · rintro (k | x) <;> rfl)

end
end AEC
end

/-! ### From infra_11_12_fb_swap -/
section
/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/06-calculus.tex:576-577
- step: symmetry of tied products: if p and q have product joint over A, then q and p have the same joint with the coordinates swapped.
- excerpt: aec.tex 2688 "Binary products are symmetric, with the indicated permutation of coordinates."; 4478 "gives that a_n and d have product over X"
- note: proved (Dec 15): realize q by itself, take the free lift of p over its host (general_theorem_6_10_scheme), and compare with the given joint by the symmetry clause of general_proposition_6_12_scheme.
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fb_product` along aec.tex 4470-4478. REPAIR OF ENGLISH PROOF (with fb_descend): the paper cites the base-change rule (p ⊗ q)^B = p_B ⊗ q^B; as formalized (`infra_612s_base_change`) it needs both factors to be free lifts over B, and tp(d/V_n) is not one. The descent from V_n to X instead swaps the factors (this node), restricts the base along X → V_n using that a_n is tied free over V_n from X (fb_descend), and swaps back.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem fbs_reindex {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ} {I J : Type u}
    {t1 t2 : TupleOver K S W hμ A} {e1 : t1.idx ≃ I} {e2 : t2.idx ≃ I}
    (h : SameGaloisType t1 t2 e1 e2) (σ : I ≃ J) :
    SameGaloisType t1 t2 (e1.trans σ) (e2.trans σ) := by
  obtain ⟨ρ, hρ, top, f1, f2, h1, h2, h3, h4⟩ := h
  exact ⟨ρ, hρ, top, f1, f2, h1, h2, h3, fun j => h4 (σ.symm j)⟩

theorem fbs_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ} {I : Type u}
    {t1 t2 : TupleOver K S W hμ A} {e1 e1' : t1.idx ≃ I} {e2 e2' : t2.idx ≃ I}
    (h1 : e1 = e1') (h2 : e2 = e2') (h : SameGaloisType t1 t2 e1 e2) :
    SameGaloisType t1 t2 e1' e2' := by
  subst h1; subst h2; exact h

/-- Symmetry of tied binary products for a fixed joint (aec.tex 2688). -/
theorem infra_11_12_fb_swap {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q joint : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx),
        p.ν = μ → q.ν = μ → joint.ν = μ → #p.idx < μ → #q.idx < μ →
        General.IsProductTied p q joint e →
        General.IsProductTied q p joint ((Equiv.sumComm _ _).trans e) := by
  obtain ⟨T6, h6, H6, -⟩ := general_theorem_6_10_scheme W hW T5 hT5
  obtain ⟨T12, h12, H12⟩ := general_proposition_6_12_scheme W hW T5 hT5
  refine ⟨T6 ∩ T12, EligibleSubclass.inter h6 h12, ?_⟩
  intro μ hμT hμ A p q joint e hp hq hj hpi hqi hprod
  -- a free lift of p over the host of q
  have hqT : q.ν ∈ T6 := by rw [hq]; exact hμT.1
  obtain ⟨qB, eB, hqB, -, hfree⟩ :=
    H6 μ q.ν hμT.1 hqT hμ q.hν hq.symm.le q.incl q.incl_arrow p hp hpi
  have hprod2 : General.IsProductTied q p (q.join qB) (Equiv.sumCongr (Equiv.refl _) eB) := by
    refine ⟨q, Equiv.refl _, SameGaloisType.refl q, qB, eB, hfree, ?_⟩
    refine fbs_congr ?_ rfl (SameGaloisType.refl (q.join qB))
    exact (Equiv.symm_trans_self _).symm
  obtain ⟨-, -, Hsym, -⟩ := H12 μ hμT.2 hμ A p q hp hq hpi hqi
  have S0 := Hsym joint (q.join qB) e (Equiv.sumCongr (Equiv.refl _) eB) hprod hprod2 joint
    (q.join qB) (Equiv.refl _) (Equiv.refl _) (SameGaloisType.refl _) (SameGaloisType.refl _) hj
    (hqB.trans hq)
  refine ⟨q, Equiv.refl _, SameGaloisType.refl q, qB, eB, hfree, ?_⟩
  have S1 := fbs_reindex S0
    ((((Equiv.refl _).trans (Equiv.sumCongr (Equiv.refl q.idx) eB).symm).trans
      (Equiv.sumComm _ _)).symm)
  refine fbs_congr ?_ ?_ S1
  · ext x
    simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.refl_apply, Equiv.refl_symm,
      Equiv.symm_symm, Equiv.sumComm_symm]
  all_goals exact Equiv.self_trans_symm _

end
end AEC
end

/-! ### From infra_11_12_fh_dominated -/
section
/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:765-766
- step: all-domination over X + b transfers along a scheme isomorphism Z ≅ U.
- excerpt: aec.tex 4528 "Call its image U."; Definition 7.4 (all-dominated) is stated by types over X, which isomorphisms over X preserve.
- note: proved (Dec 15); takes #ι < μ (INTERPRETATION, aec.tex 4524 "A finite tuple d of Y"). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fh_image` ("Call its image U", aec.tex 4528). Route: types over X are computed in hosts; the isomorphism moves each relative isolation witness (DiagramEq transport along k and kinv).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- All-domination is invariant under isomorphisms of the extension (aec.tex 4528). -/
theorem infra_11_12_fh_dominated {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X Z U : W.Object μ hμ}
    (sz : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z))
    (hsz : W.permitted (X := X) (Y := Z) sz)
    (k : SystemArrow K S (W.asSystem hμ Z) (W.asSystem hμ U))
    (hk : W.permitted (X := Z) (Y := U) k)
    (kinv : SystemArrow K S (W.asSystem hμ U) (W.asSystem hμ Z))
    (hkinv : W.permitted (X := U) (Y := Z) kinv)
    (hl : ∀ v x, kinv.onVertex v (k.onVertex v x) = x)
    (hr : ∀ v y, k.onVertex v (kinv.onVertex v y) = y)
    {ι : Type u} (b : ι → Occurrence K S (W.asSystem hμ Z)) (hι : #ι < μ)
    (hb : AllDominated sz hsz ι b) :
    AllDominated (SystemArrow.comp sz k) (W.comp sz k hsz hk) ι (fun i => k.mapOcc (b i)) := by
  intro cIdx c' hc
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  let c : cIdx → Occurrence K S (W.asSystem hμ Z) := fun j => kinv.mapOcc (c' j)
  obtain ⟨ι', Zp, hZ, hiso⟩ := hb cIdx c hc
  refine ⟨ι', Zp, hZ, fun q' e' hν hmarg hdiag => ?_⟩
  -- the marginal condition for the tuple in Z
  have hmargZ : SameGaloisType
      ((asTuple sz hsz (seqJoint b c)).marginal (Equiv.refl (ι ⊕ cIdx)))
      (q'.marginal e') (Equiv.refl ι) (Equiv.refl ι) := by
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, h3, h4⟩ := hmarg
    exact ⟨ρ, hρ, top, SystemArrow.comp k f1, f2, W.comp k f1 hk hf1, hf2, fun v => h3 v,
      fun i => h4 i⟩
  -- the diagram condition for the tuple in Z
  have hjoint : (alignJoint (Equiv.refl (ι ⊕ cIdx))
        (typeJoint (p := asTuple (SystemArrow.comp sz k) (W.comp sz k hsz hk)
          (seqJoint (fun i => k.mapOcc (b i)) c')) Zp)) =
      fun a => ⟨(alignJoint (Equiv.refl (ι ⊕ cIdx))
        (typeJoint (p := asTuple sz hsz (seqJoint b c)) Zp) a).1,
        k.onVertex _ (alignJoint (Equiv.refl (ι ⊕ cIdx))
          (typeJoint (p := asTuple sz hsz (seqJoint b c)) Zp) a).2⟩ := by
    funext a
    rcases a with (i | j) | z
    · rfl
    · show c' j = ⟨(c' j).1, k.onVertex _ (kinv.onVertex _ (c' j).2)⟩
      rw [hr]
    · rfl
  have hbound : #((ι ⊕ cIdx) ⊕ ι') < μ := by
    rw [Cardinal.mk_sum, Cardinal.mk_sum]
    simp only [Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf (Cardinal.add_lt_of_lt hinf hι hc) hZ
  have hdiagZ := W.diagram_trans _ _ _ _ _ _
    (W.diagram_preserved Z U k hk
      (alignJoint (Equiv.refl (ι ⊕ cIdx)) (typeJoint (p := asTuple sz hsz (seqJoint b c)) Zp))
      hbound hbound)
    (hjoint ▸ hdiag)
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, h3, h4⟩ := hiso q' e' hν hmargZ hdiagZ
  refine ⟨ρ, hρ, top, SystemArrow.comp kinv f1, f2, W.comp kinv f1 hkinv hf1, hf2,
    fun v => ?_, fun a => ?_⟩
  · rw [← h3 v]
    ext x
    show f1.onVertex v (kinv.onVertex v (k.onVertex v (sz.onVertex v x))) = _
    rw [hl]
    rfl
  · rw [← h4 a]
    rcases a with i | j
    · show (⟨(b i).1, f1.onVertex _ (kinv.onVertex _ (k.onVertex _ (b i).2))⟩ :
        Occurrence K S _) = ⟨(b i).1, f1.onVertex _ (b i).2⟩
      rw [hl]
    · rfl

end
end AEC
end

/-! ### From infra_11_12_fh_occ -/
section
/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:765-766
- step: an occurrence of U whose image in Y is the face occurrence of y is the face occurrence of a preimage of y under the agreeing G_L arrow.
- excerpt: aec.tex 4528 "Call its image U."; 4332 "The basis partition witnesses the definition; it is not named in the system structure."
- note: proved (Dec 15). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fh_image` ("Call its image U", aec.tex 4528). Route: SchemeFacesAgreeP at the vertex of the occurrence; faces are equivalences.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The face occurrence of a carried element is the original occurrence. -/
theorem SchemeFace.occOf_castCarrier {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {U : W.Object μ hμ}
    {n : ℕ} {L : Set (Finset (Fin n))} {G : GeometricSystem K n L} (F : SchemeFace W hμ U G)
    (w : S.Vertex) (t : Finset (Fin n)) (e : F.vertex w = t)
    (z : ((W.asSystem hμ U).obj w).carrier) :
    F.occOf t (castCarrier e (F.carrier w z)) = ⟨w, z⟩ := by
  subst e
  have key : ∀ w' (hw : w' = w) (h : F.vertex w = F.vertex w'),
      (⟨w', (F.carrier w').symm (castCarrier h (F.carrier w z))⟩ :
        Occurrence K S (W.asSystem hμ U)) = ⟨w, z⟩ := by
    rintro w' rfl h
    simp [castCarrier]
  exact key _ (F.vertex.symm_apply_apply w) _

/-- Copied from `PointedSystemMap.onVertex_castCarrier` (infra_11_12_bd_limit), to keep this file
independent of that node. -/
theorem PointedSystemMap.onVertex_castCarrier_occ {K : AbstractElementaryClass.{u}}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} (g : PointedSystemMap PX PY)
    {s t : Finset (Fin n)} (e : s = t) (w : (X.vertex s).carrier) :
    g.onVertex t (castCarrier e w) = castCarrier e (g.onVertex s w) := by
  subst e; rfl

/-- Reading an occurrence through agreeing faces (aec.tex 4528). -/
theorem infra_11_12_fh_occ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {U : W.Object μ hμ} {Y : W.Object ν hν} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {Gu Gy : GeometricSystem K n L} {PU : Gu.IsPointed D}
    {PY : Gy.IsPointed D} (h : PointedSystemMap PU PY)
    (sh : SystemArrow K S (W.asSystem hμ U) (W.asSystem hν Y))
    (Fu : SchemeFace W hμ U Gu) (Fy : SchemeFace W hν Y Gy)
    (hag : SchemeFacesAgreeP h sh Fu Fy) (o : Occurrence K S (W.asSystem hμ U))
    (t : Finset (Fin n)) (y : (Gy.vertex t).carrier) (ho : sh.mapOcc o = Fy.occOf t y) :
    ∃ x : (Gu.vertex t).carrier, Fu.occOf t x = o ∧ h.onVertex t x = y := by
  obtain ⟨w, ov⟩ := o
  have h1 : w = Fy.vertex.symm t := congrArg Sigma.fst ho
  have et : Fy.vertex w = t := by rw [h1]; simp
  subst et
  have hB := SchemeFace.occOf_castCarrier Fy w (Fy.vertex w) rfl ((Fy.carrier w).symm y)
  simp only [Equiv.apply_symm_apply] at hB
  have hB' : Fy.occOf (Fy.vertex w) y = ⟨w, (Fy.carrier w).symm y⟩ := hB
  rw [hB'] at ho
  have h2 : sh.onVertex w ov = (Fy.carrier w).symm y := eq_of_heq (Sigma.mk.inj_iff.1 ho).2
  obtain ⟨hv, hagx⟩ := hag w
  refine ⟨castCarrier hv (Fu.carrier w ov), SchemeFace.occOf_castCarrier Fu w _ hv ov, ?_⟩
  rw [PointedSystemMap.onVertex_castCarrier_occ, ← hagx, h2]
  simp

end
end AEC
end

/-! ### From infra_11_12_fh_scheme -/
section
/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:764-765
- step: "For finite d, take an all-dominated object over X + d and embed it into Y by Proposition 7.5."
- The hull is Theorem 7.9 (existence, finite case) for the scheme `G_L` (4482 "All the
  one-dimensional calculus and dominated-hull results are then available for G_L"); the embedding
  over `X` is Proposition 7.5 (`general_proposition_7_5_scheme_embed`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Scheme half of the hull step of Claim 11.12. -/
theorem infra_11_12_fh_scheme (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FiniteHullScheme K S W Gd T' hT' := by
  obtain ⟨Cl⟩ := general_levelClosure W hpack T hTe
  obtain ⟨T79, hE, h79⟩ := general_theorem_7_9_scheme W hpack T hTe Cl
  have hEe : EligibleSubclass W.eligible T79 := EligibleSubclass.trans hE hTe
  refine ⟨T79, hE, ⟨hEe.1, hEe.2.1⟩, ?_⟩
  intro μ hμ X Y sf hsf ι d hι
  have hfin : Finite ι := Cardinal.lt_aleph0_iff_finite.mp hι
  let p : TupleOver K S W (hEe.1 hμ) X :=
    asTuple (W := W) sf hsf (fun i => (Gd.F Y).occOf (d i).1 (d i).2)
  obtain ⟨Z, sz, hsz, b, hAll, hGal⟩ := (h79 μ hμ X p).1 rfl hfin
  have hbd : #p.idx < μ := by
    have h1 : #p.idx < ℵ₀ := hι
    exact h1.trans_le (W.eligible_infinite μ (hEe.1 hμ))
  obtain ⟨sk, hsk, hcomp, hmap⟩ := (h79 μ hμ X p).2.2 rfl hbd Z sz hsz b hAll hGal μ
    (hEe.1 hμ) Y sf hsf (fun i => (Gd.F Y).occOf (d i).1 (d i).2) le_rfl (SameGaloisType.refl p)
  exact ⟨Z, sz, hsz, sk, hsk, b, hcomp, hAll, hmap⟩

end
end AEC
end

/-! ### From infra_11_12_finite_chain -/
section
/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:766-768
- step: "Suppose one complementary piece of U is infinite. Choose a sequence (a_i : i < ω) from that
  piece. It is jointly fresh"
- Purely geometric: an infinite complementary piece of `X → U` contains an injective `ω`-sequence,
  jointly fresh over `X` (Definition 11.8, 4458).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- An infinite complementary piece contains a jointly fresh `ω`-sequence. -/
theorem infra_11_12_finite_chain {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X U : GeometricSystem K n L} (g : GeometricArrow K X U)
    (extra : ∀ s, s ∈ L → Set (U.vertex s).carrier) (hpiece : IsPieceExtension g extra)
    (s : Finset (Fin n)) (hs : s ∈ L) (hκ : ℵ₀ ≤ #(↥(extra s hs))) :
    ∃ a : ℕ → (U.vertex s).carrier,
      (∀ i, a i ∈ extra s hs) ∧ JointlyFreshIndexed g (fun _ : ℕ => s) (fun _ => hs) a := by
  classical
  have hle : #(ULift.{u} ℕ) ≤ #(↥(extra s hs)) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact hκ
  obtain ⟨seq⟩ := (Cardinal.le_def (ULift.{u} ℕ) (↥(extra s hs))).mp hle
  refine ⟨fun i => (seq (ULift.up i)).1, fun i => (seq (ULift.up i)).2,
    ⟨extra, fun t ht => (hpiece t ht).1, fun t ht => (hpiece t ht).2,
      fun i => (seq (ULift.up i)).2⟩, ?_⟩
  intro i j hij
  have h2 : (seq (ULift.up i)).1 = (seq (ULift.up j)).1 := eq_of_heq (Sigma.mk.inj hij).2
  have := seq.injective (Subtype.ext h2)
  exact congrArg ULift.down this

end
end AEC
end

/-! ### From infra_11_12_bounded -/
section
/-!
- result: Claim 11.12, second assertion, in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:802-809
- step: "For a bounded list of cardinality τ, include its entries successively by this finite
  construction, with the preceding subextension as base, and take unions at limit stages. There are
  finitely many labels. At most τ finite increments therefore add at most κ = max(τ, ℵ₀) < µ
  coordinates in total. All objects continue to have size µ, and their unions have total size µ."
- assembly: limit step at the levels of Lemma 11.5's union clause (`infra_11_12_bd_limit`),
  successor step from the finite assertion (`infra_11_12_bd_succ`), recursion
  (`infra_11_12_bd_recursion`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Claim 11.12, second assertion, from the first. -/
theorem infra_11_12_bounded (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
    (hfin : FiniteRankCost K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      BoundedRankCost K S W Gd T' hT' := by
  obtain ⟨T2, hE2, hT2, hlim⟩ := infra_11_12_bd_limit K S W hpack Gd hD hls0 T hTe hT
  exact ⟨T2, hE2, hT2, infra_11_12_bd_recursion K S W Gd T2 hT2
    (infra_11_12_bd_succ K S W Gd T2 hT2 (hfin.mono hE2.1)) hlim⟩

end
end AEC
end

/-! ### From infra_11_12_ch_union -/
section
/-!
- result: Claim 11.12, final assertion, in `G_L`: the union and its pieces
- source: source/openai-tex/build/sections/11-geometric-systems.tex:824-836
- step: "In the union let C_s consist of the requested coordinates of label s. These sets are
  independent, together with the pieces of X, because they are subsets of the target partition.
  They span every union vertex over its old pieces: an element occurs at a stage, is spanned there
  by the gained pieces and the old pieces, and the finite target supports of those gained pieces
  were requested at the next stage. Conversely the closed P-set of each union vertex contains all
  the indicated coordinates below its label. Thus the span identities hold in both directions. The
  C_s are precisely complementary pieces of the union, have total size at most κ, and are subsets
  of the prescribed C_{s^Y}."
- The union of the ω-chain of stages (`BoundedLimitStep`, "take unions"), re-pieced by the old
  pieces and the requested coordinates, is an object of `G_L` (aec.tex 4332).
- assembly: `C_s` = the elements of the union vertex mapped into the requested coordinates of label
  `s`; the new partition `g(H_X) ∪ C` is independent (`infra_11_12_cu_indep`, "because they are
  subsets of the target partition"); every gained piece of the union is spanned by it
  (`infra_11_12_cu_reflect`, the supports of `GLSubext.SupportedBy` were requested at the next
  stage); the span identities follow (`infra_11_12_cu_span`); the re-pieced union is uniform at `µ`
  (`|C_s| ≤ κ < µ`) and realized in `G_L` (`infra_11_12_cu_realize`).
- Interpretation, not a repair: the standing hypotheses `ls K ≤ λ₀` and `λ₀ ≤ µ` (aec.tex 4316
  "All model sizes exceed the threshold of Corollary 10.10") are hypotheses of this step, since the
  span calculation uses the vertex pregeometries of Theorem 10.5.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

section helpers

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}

/-- An element of a witnessing partition of a pointed system is a point of its vertex (the union
of the partition is independent in the top vertex; points descend along the strong pointed
inclusion, Corollary 10.10). -/
theorem GeometricSystem.IsPointed.witnessing_inPoint (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0) {X : GeometricSystem K n L} (PX : X.IsPointed D)
    {R : ∀ s, s ∈ L → Set (X.vertex s).carrier} (hR : X.IsWitnessingPartition R)
    {s : Finset (Fin n)} (hs : s ∈ L) {z : (X.vertex s).carrier} (hz : z ∈ R s hs) :
    InPointSet D (X.vertex s) (PX.copy s) z := by
  have h1 : pointIndep D (X.vertex Finset.univ) (PX.copy Finset.univ)
      {X.le (Finset.subset_univ s) z} :=
    (PX.indep_eq _ _).mp (hR.2.1 _ (Set.finite_singleton _) (by rintro y rfl; exact ⟨s, hs, z, hz, rfl⟩))
  have h2 := (pointIndep_singleton_iff D hD _ _ (X.inK _) _).mp h1
  obtain ⟨x, hx, hxP⟩ := infra_10_10_inPoint_down hD hls0
    (A := ⟨X.vertex s, PX.copy s, PX.copy_strong s, PX.copy_delta s⟩)
    (B := ⟨X.vertex Finset.univ, PX.copy Finset.univ, PX.copy_strong _, PX.copy_delta _⟩)
    (X.le (Finset.subset_univ s)) (X.le_strong _) (PX.copy_comm _) h2 ⟨z, rfl⟩
  have : x = z := (X.le (Finset.subset_univ s)).injective hx
  subst this
  exact hxP

/-- A pointed system re-pieced by a witnessing partition is pointed with the same copies. -/
def infra_11_12_repiecePointed {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (P : ∀ s, s ∈ L → Set (X.vertex s).carrier) (hP : X.IsWitnessingPartition P) :
    (X.repiece P).IsPointed D where
  copy := PX.copy
  copy_strong := PX.copy_strong
  copy_delta := PX.copy_delta
  root_diagram := PX.root_diagram
  copy_comm := PX.copy_comm
  inP_eq t := by
    show PointClosureOf (X.indep t) _ = _
    rw [← hP.2.2 t, PX.inP_eq]
    rfl
  indep_eq := PX.indep_eq
  piece_disjoint := hP.1
  piece_indep F hF hsub := (PX.indep_eq _ F).mp (hP.2.1 F hF hsub)

/-- A pointed system uniform at `µ`, between `X` and `Y` by arrows of `G_L` composing to `f`, is a
subextension in `G_L` (aec.tex 4332 "The resulting scheme is denoted G_L"; 4338 arrows). -/
theorem infra_11_12_cu_realize [CategoricalUnbounded K] {S : SystemShape.{u}}
    {W : WorkingScheme K S} (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}} (hW : μ ∈ W.eligible)
    {X Y : W.Object μ hW} (sf : SystemArrow K S (W.asSystem hW X) (W.asSystem hW Y))
    (f : PointedSystemMap (Gd.P X) (Gd.P Y)) (hfa : SchemeFacesAgreeP f sf (Gd.F X) (Gd.F Y))
    (G' : GeometricSystem K n L) (PG' : G'.IsPointed D) (huni : G'.UniformAt μ)
    (g0 : GeometricArrow K (Gd.G X) G') (hg0 : g0.IsPointed (Gd.P X) PG')
    (h0 : PointedSystemMap PG' (Gd.P Y))
    (hhg : ∀ t, (h0.onVertex t).comp (g0.onVertex t) = f.onVertex t)
    (extra0 : ∀ s, s ∈ L → Set (G'.vertex s).carrier) (hpe : IsPieceExtension g0 extra0) :
    ∃ (U : W.Object μ hW) (sg : SystemArrow K S (W.asSystem hW X) (W.asSystem hW U))
      (hsg : W.permitted (X := X) (Y := U) sg)
      (sh : SystemArrow K S (W.asSystem hW U) (W.asSystem hW Y))
      (hsh : W.permitted (X := U) (Y := Y) sh)
      (g : GeometricArrow K (Gd.G X) (Gd.G U)) (h : PointedSystemMap (Gd.P U) (Gd.P Y))
      (extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier),
      GLSubextension K S W Gd sf sg sh f g h extra ∧
        (∀ t y, (∃ x, h0.onVertex t x = y) → ∃ x, h.onVertex t x = y) ∧
        complementTotal extra = complementTotal extra0 ∧
        ∀ s hs, h.onVertex s '' extra s hs = h0.onVertex s '' extra0 s hs := by
  -- `G'` is isomorphic to the face of an object (aec.tex 4428 "every object at an input level is
  -- isomorphic to its presentation"); transport `g0`, `h0` and `extra0` along that isomorphism
  obtain ⟨U, φ, hφp, hφb, hφo⟩ := Gd.realize μ hW G' PG' huni
  obtain ⟨ψ, ψb, ψo, hψφ, -⟩ := φ.exists_inverse hφb hφo
  obtain ⟨g, hg⟩ := GeometricArrow.exists_comp K (Gd.G X) G' (Gd.G U) g0 φ
  have hgp : g.IsPointed (Gd.P X) (Gd.P U) := by
    intro t
    rw [hg, Language.Embedding.comp_assoc, hg0 t, hφp t]
  obtain ⟨h, hh⟩ := PointedSystemMap.exists_iso_comp ψ
    (GeometricArrow.isPointed_of_leftInverse hφp hψφ) ψb ψo h0
  have hhψ : ∀ t x, h.onVertex t (φ.onVertex t x) = h0.onVertex t x := by
    intro t x
    rw [hh, Language.Embedding.comp_apply, hψφ]
  have hhgU : ∀ t, (h.onVertex t).comp (g.onVertex t) = f.onVertex t := by
    intro t
    ext x
    rw [Language.Embedding.comp_apply, hg, Language.Embedding.comp_apply, hhψ, ← hhg t,
      Language.Embedding.comp_apply]
  let extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier := fun s hs =>
    φ.onVertex s '' extra0 s hs
  have hgimg : ∀ s (hs : s ∈ L), g.onVertex s '' (Gd.G X).piece s hs =
      φ.onVertex s '' (g0.onVertex s '' (Gd.G X).piece s hs) := by
    intro s hs
    rw [Set.image_image, hg]
    rfl
  have hpeU : IsPieceExtension g extra := by
    intro s hs
    refine ⟨?_, ?_⟩
    · rw [hgimg]
      exact (Set.disjoint_image_iff (φ.onVertex s).injective).mpr (hpe s hs).1
    · rw [hgimg, ← Set.image_union, (hpe s hs).2, hφo]
  obtain ⟨sg, hsgA⟩ := Gd.arrow_exists μ μ hW hW X U (g.toPointedSystemMap hgp)
  obtain ⟨sh, hshA⟩ := Gd.arrow_exists μ μ hW hW U Y h
  have hsg := (Gd.permitted_iff μ μ hW hW X U sg).2 ⟨_, hsgA⟩
  have hsh := (Gd.permitted_iff μ μ hW hW U Y sh).2 ⟨_, hshA⟩
  have hcomp : SystemArrow.comp sg sh = sf := by
    apply SystemArrow.ext
    intro w
    ext x
    apply ((Gd.F Y).carrier w).injective
    obtain ⟨e1, h1⟩ := hsgA w
    obtain ⟨e2, h2⟩ := hshA w
    obtain ⟨e3, h3⟩ := hfa w
    show (Gd.F Y).carrier w (sh.onVertex w (sg.onVertex w x)) = (Gd.F Y).carrier w (sf.onVertex w x)
    rw [h2, h1, h3, PointedSystemMap.onVertex_castCarrier, castCarrier_trans]
    congr 1
    exact DFunLike.congr_fun (hhgU _) _
  refine ⟨U, sg, hsg, sh, hsh, g, h, extra, ⟨hcomp, hsgA, hshA, hgp, hhgU, hpeU⟩,
    ?_, ?_, fun s hs => ?_⟩
  · rintro t _ ⟨x, rfl⟩
    exact ⟨φ.onVertex t x, hhψ t x⟩
  · unfold complementTotal
    congr 1
    exact Cardinal.mk_congr (Equiv.sigmaCongrRight fun s =>
      (Equiv.Set.image _ (extra0 s.1 s.2) (φ.onVertex s.1).injective).symm)
  · rw [Set.image_image]
    exact Set.image_congr fun x _ => hhψ s x

end helpers

/-- The union of the rounds, with the requested coordinates as complementary pieces. -/
theorem infra_11_12_ch_union (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T) (hlim : BoundedLimitStep K S W Gd T hT)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (hlam0 : D.lam0 ≤ μ) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf) (f : PointedSystemMap (Gd.P X) (Gd.P Y))
    (hfa : SchemeFacesAgreeP f sf (Gd.F X) (Gd.F Y))
    (Q : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier) (hQ : (Gd.G Y).IsWitnessingPartition Q)
    (hfQ : ∀ s hs, f.onVertex s '' (Gd.G X).piece s hs ⊆ Q s hs)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hκμ : κ < μ)
    (a : ℕ → GLSubext Gd sf f) (R : ℕ → ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier)
    (hchain : ∀ m, (a m).Le (a (m + 1)))
    (hRC : ∀ m s hs, R m s hs ⊆ targetComplement Gd f Q s hs) (hRκ : ∀ m s hs, #(R m s hs) ≤ κ)
    (hsupp : ∀ m, (a m).SupportedBy Gd (R m))
    (hreq : ∀ m s hs y, y ∈ R m s hs → ∃ x, (a (m + 1)).h.onVertex s x = y) :
    ∃ (U : W.Object μ (Tail.mem hT hμ))
      (sg : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
      (hsg : W.permitted (X := X) (Y := U) sg)
      (sh : SystemArrow K S (W.asSystem _ U) (W.asSystem _ Y))
      (hsh : W.permitted (X := U) (Y := Y) sh)
      (g : GeometricArrow K (Gd.G X) (Gd.G U)) (h : PointedSystemMap (Gd.P U) (Gd.P Y))
      (extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier),
      GLSubextension K S W Gd sf sg sh f g h extra ∧
        (∀ t x, ∃ x', h.onVertex t x' = (a 0).h.onVertex t x) ∧
        complementTotal extra ≤ κ ∧
        ∀ s hs, h.onVertex s '' extra s hs ⊆ Q s hs \ f.onVertex s '' (Gd.G X).piece s hs := by
  have infra_11_12_cu_indep {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
      {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
      {L : Set (Finset (Fin n))} {U Y : GeometricSystem K n L} {PU : U.IsPointed D}
      {PY : Y.IsPointed D} (h : PointedSystemMap PU PY) (hU : U.LargeVertices D)
      (Q : ∀ s, s ∈ L → Set (Y.vertex s).carrier) (hQ : Y.IsWitnessingPartition Q)
      (P : ∀ s, s ∈ L → Set (U.vertex s).carrier)
      (hPQ : ∀ s hs, h.onVertex s '' P s hs ⊆ Q s hs) :
      (∀ s (hs : s ∈ L) t (ht : t ∈ L), s ≠ t →
        Disjoint (U.le (Finset.subset_univ s) '' P s hs) (U.le (Finset.subset_univ t) '' P t ht)) ∧
      (∀ F : Set (U.vertex Finset.univ).carrier, F.Finite →
        F ⊆ {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ P s hs ∧ U.le (Finset.subset_univ s) z = y} →
        U.indep Finset.univ F) := by
    have hYL : Y.LargeVertices D := by
      intro t
      exact (hU t).trans (Cardinal.mk_le_of_injective (h.onVertex t).injective)
    have hcomm : ∀ s (z : (U.vertex s).carrier),
        h.onVertex Finset.univ (U.le (Finset.subset_univ s) z) =
          Y.le (Finset.subset_univ s) (h.onVertex s z) := by
      intro s z
      simpa only [Language.Embedding.comp_apply] using
        DFunLike.congr_fun (h.comm (Finset.subset_univ s)) z
    constructor
    · intro s hs t ht hne
      refine Set.disjoint_left.2 ?_
      rintro z ⟨a, ha, rfl⟩ ⟨b, hb, heq⟩
      have haQ : h.onVertex s a ∈ Q s hs := hPQ s hs ⟨a, ha, rfl⟩
      have hbQ : h.onVertex t b ∈ Q t ht := hPQ t ht ⟨b, hb, rfl⟩
      have heqTop : Y.le (Finset.subset_univ s) (h.onVertex s a) =
          Y.le (Finset.subset_univ t) (h.onVertex t b) := by
        calc
          Y.le (Finset.subset_univ s) (h.onVertex s a) =
              h.onVertex Finset.univ (U.le (Finset.subset_univ s) a) :=
            (hcomm s a).symm
          _ = h.onVertex Finset.univ (U.le (Finset.subset_univ t) b) :=
            congrArg (h.onVertex Finset.univ) heq.symm
          _ = Y.le (Finset.subset_univ t) (h.onVertex t b) :=
            hcomm t b
      exact Set.disjoint_left.1 (hQ.1 s hs t ht hne)
        ⟨h.onVertex s a, haQ, rfl⟩ ⟨h.onVertex t b, hbQ, heqTop.symm⟩
    · intro F hF hFsub
      have hImageSub :
          h.onVertex Finset.univ '' F ⊆
            {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ Q s hs ∧
              Y.le (Finset.subset_univ s) z = y} := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨s, hs, z, hz, rfl⟩ := hFsub hx
        refine ⟨s, hs, h.onVertex s z, hPQ s hs ⟨z, hz, rfl⟩, ?_⟩
        exact (hcomm s z).symm
      have hTargetIndep : Y.indep Finset.univ (h.onVertex Finset.univ '' F) :=
        hQ.2.1 _ (hF.image (h.onVertex Finset.univ)) hImageSub
      apply (PU.indep_eq Finset.univ F).2
      exact (pointIndep_map_iff K D hD (U.vertex Finset.univ) (Y.vertex Finset.univ)
        (PU.copy Finset.univ) (PY.copy Finset.univ) (h.onVertex Finset.univ)
        (U.inK Finset.univ) (Y.inK Finset.univ) (PU.copy_strong Finset.univ)
        (h.onVertex_strong Finset.univ) (h.pointed Finset.univ) (hU Finset.univ) hls0 F).2
        ((PY.indep_eq Finset.univ _).1 hTargetIndep)
  have infra_11_12_cu_reflect {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
      {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
      {L : Set (Finset (Fin n))} {U Y : GeometricSystem K n L} {PU : U.IsPointed D}
      {PY : Y.IsPointed D} (h : PointedSystemMap PU PY) (hU : U.LargeVertices D)
      (hY : Y.LargeVertices D) (t : Finset (Fin n)) {B : Set (U.vertex t).carrier}
      (hB : B ⊆ U.inP t) {z : (U.vertex t).carrier}
      (hz : h.onVertex t z ∈ PointClosureOf (Y.indep t) (h.onVertex t '' B)) :
      z ∈ PointClosureOf (U.indep t) B := by
    have hBimage : h.onVertex t '' B ⊆ Y.inP t := by
      rintro _ ⟨x, hx, rfl⟩
      rw [PY.inP_eq t]
      exact point_image K D hD (U.vertex t) (Y.vertex t) (PU.copy t) (PY.copy t)
        (h.onVertex t) (U.inK t) (Y.inK t) (PU.copy_strong t) (h.onVertex_strong t)
        (h.pointed t) (by simpa only [PU.inP_eq t, Set.mem_ofPred_eq] using hB hx)
    have htarget :
        h.onVertex t z ∈ (PY.mat hD hls0 hY t).closure (h.onVertex t '' B) := by
      rw [← PY.pcl_eq hD hls0 hY t hBimage]
      exact hz
    have hsource : z ∈ (PU.mat hD hls0 hU t).closure B := by
      rw [h.toEmb.mat_comap hD hls0 hU hY t, Matroid.comap_closure_eq]
      exact htarget
    rw [PU.pcl_eq hD hls0 hU t hB]
    exact hsource
  have infra_11_12_cu_span {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
      {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
      {L : Set (Finset (Fin n))} {U : GeometricSystem K n L} (PU : U.IsPointed D)
      (hU : U.LargeVertices D) (P : ∀ s, s ∈ L → Set (U.vertex s).carrier)
      (hP : ∀ s hs, P s hs ⊆ U.inP s)
      (hcl : ∀ s (hs : s ∈ L) z, z ∈ U.piece s hs → z ∈ PointClosureOf (U.indep s)
        {y | ∃ r, ∃ hr : r ∈ L, ∃ hrs : r ⊆ s, ∃ w, w ∈ P r hr ∧ U.le hrs w = y}) :
      ∀ t, U.inP t = PointClosureOf (U.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ P s hs ∧ U.le hst z = y} := by
    have pointMap : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) {x : (U.vertex s).carrier},
        x ∈ U.inP s → U.le hst x ∈ U.inP t := by
      intro s t hst x hx
      have hxPoint : InPointSet D (U.vertex s) (PU.copy s) x := by
        simpa only [PU.inP_eq s, Set.mem_ofPred_eq] using hx
      have hmap := point_image K D hD (U.vertex s) (U.vertex t) (PU.copy s) (PU.copy t)
        (U.le hst) (U.inK s) (U.inK t) (PU.copy_strong s) (U.le_strong hst)
        (PU.copy_comm hst) hxPoint
      simpa only [PU.inP_eq t, Set.mem_ofPred_eq] using hmap
    intro t
    let newPieces : Set (U.vertex t).carrier :=
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ P s hs ∧ U.le hst z = y}
    let oldPieces : Set (U.vertex t).carrier :=
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ U.piece s hs ∧ U.le hst z = y}
    have hNewPoint : newPieces ⊆ U.inP t := by
      rintro y ⟨s, hs, hst, z, hz, rfl⟩
      exact pointMap hst (hP s hs hz)
    have hOldPoint : oldPieces ⊆ U.inP t := by
      rintro y ⟨s, hs, hst, z, hz, rfl⟩
      have hzClosure := hcl s hs z hz
      have hzIndependent : U.indep s {z} := hzClosure.1
      have hzPoint : InPointSet D (U.vertex s) (PU.copy s) z :=
        (pointIndep_singleton_iff D hD (U.vertex s) (PU.copy s) (U.inK s) z).1
          ((PU.indep_eq s {z}).1 hzIndependent)
      have hzInP : z ∈ U.inP s := by
        simpa only [PU.inP_eq s, Set.mem_ofPred_eq] using hzPoint
      exact pointMap hst hzInP
    have hSpanOld : U.inP t = (PU.mat hD hls0 hU t).closure oldPieces := by
      calc
        U.inP t = PointClosureOf (U.indep t) oldPieces := by
          simpa only [oldPieces] using (PU.piece_witnessing.2.2 t)
        _ = (PU.mat hD hls0 hU t).closure oldPieces :=
          PU.pcl_eq hD hls0 hU t hOldPoint
    have hOldToNew : oldPieces ⊆ (PU.mat hD hls0 hU t).closure newPieces := by
      rintro y ⟨s, hs, hst, z, hz, rfl⟩
      let localPieces : Set (U.vertex s).carrier :=
        {x | ∃ r, ∃ hr : r ∈ L, ∃ hrs : r ⊆ s, ∃ w, w ∈ P r hr ∧ U.le hrs w = x}
      have hLocalPoint : localPieces ⊆ U.inP s := by
        rintro x ⟨r, hr, hrs, w, hw, rfl⟩
        exact pointMap hrs (hP r hr hw)
      have hzLocal : z ∈ (PU.mat hD hls0 hU s).closure localPieces := by
        rw [← PU.pcl_eq hD hls0 hU s hLocalPoint]
        exact hcl s hs z hz
      have hMapClosure :
          U.le hst '' (PU.mat hD hls0 hU s).closure localPieces ⊆
            (PU.mat hD hls0 hU t).closure (U.le hst '' localPieces) := by
        rw [PU.mat_le hD hls0 hU hst]
        exact Matroid.image_closure_comap _ _ _
      have hMapPieces : U.le hst '' localPieces ⊆ newPieces := by
        rintro x ⟨w, hw, rfl⟩
        obtain ⟨r, hr, hrs, v, hv, rfl⟩ := hw
        exact ⟨r, hr, hrs.trans hst, v, hv, (U.le_le_apply hrs hst (hrs.trans hst) v).symm⟩
      exact (PU.mat hD hls0 hU t).closure_subset_closure hMapPieces
        (hMapClosure ⟨z, hzLocal, rfl⟩)
    have hNewToOld : newPieces ⊆ (PU.mat hD hls0 hU t).closure oldPieces := by
      intro y hy
      rw [← hSpanOld]
      exact hNewPoint hy
    have hClosures :
        (PU.mat hD hls0 hU t).closure oldPieces =
          (PU.mat hD hls0 hU t).closure newPieces := by
      apply le_antisymm
      · exact (PU.mat hD hls0 hU t).closure_subset_closure_of_subset_closure hOldToNew
      · exact (PU.mat hD hls0 hU t).closure_subset_closure_of_subset_closure hNewToOld
    calc
      U.inP t = (PU.mat hD hls0 hU t).closure oldPieces := hSpanOld
      _ = (PU.mat hD hls0 hU t).closure newPieces := hClosures
      _ = PointClosureOf (U.indep t) newPieces :=
        (PU.pcl_eq hD hls0 hU t hNewPoint).symm
  classical
  have hW : μ ∈ W.eligible := Tail.mem hT hμ
  -- the ω-chain of rounds and its union (aec.tex 4542 "In the union")
  have hle : ∀ m d, (a m).Le (a (m + d)) := by
    intro m d
    induction d with
    | zero => exact GLSubext.Le.refl _
    | succ d ih => exact ih.trans (hchain (m + d))
  have hchain' : ∀ i j : ULift.{u} ℕ, i ≤ j → (a i.down).Le (a j.down) := by
    intro i j hij
    have hij' : i.down ≤ j.down := hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij'
    rw [hd]
    exact hle _ _
  have hJ : #(ULift.{u} ℕ) ≤ μ := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact hκ.trans hκμ.le
  obtain ⟨b, hab, hbx⟩ := hlim μ hμ X Y sf hsf f hfa (ULift.{u} ℕ) hJ (fun i => a i.down) hchain'
  have hbhg : ∀ t x, b.h.onVertex t (b.g.onVertex t x) = f.onVertex t x := fun t x =>
    DFunLike.congr_fun (b.sub.2.2.2.2.1 t) x
  have hbreq : ∀ m r (hr : r ∈ L) w, w ∈ R m r hr → ∃ x, b.h.onVertex r x = w := by
    intro m r hr w hw
    obtain ⟨x, hx⟩ := hreq m r hr w hw
    obtain ⟨k, hk, -⟩ := hab ⟨m + 1⟩
    exact ⟨k.onVertex r x, (DFunLike.congr_fun (hk r) x).trans hx⟩
  -- the requested coordinates in the union, and the new partition g(H_X) ∪ C
  let C : ∀ s, s ∈ L → Set ((Gd.G b.U).vertex s).carrier := fun s hs =>
    {x | b.h.onVertex s x ∈ ⋃ m, R m s hs}
  let P' : ∀ s, s ∈ L → Set ((Gd.G b.U).vertex s).carrier := fun s hs =>
    b.g.onVertex s '' (Gd.G X).piece s hs ∪ C s hs
  have hP'Q : ∀ s hs, b.h.onVertex s '' P' s hs ⊆ Q s hs := by
    rintro s hs _ ⟨x, hx | hx, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [hbhg]
      exact hfQ s hs ⟨z, hz, rfl⟩
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
      exact (hRC m s hs hm).1
  have hCκ : ∀ s hs, #(C s hs) ≤ κ := by
    intro s hs
    have h1 : #(↥(⋃ m, R m s hs)) ≤ κ := by
      have := (Cardinal.mk_iUnion_le_sum_mk_lift (f := fun m => R m s hs)).trans
        (Cardinal.sum_le_sum _ (fun _ : ℕ => κ) (fun m => hRκ m s hs))
      rw [Cardinal.lift_uzero, Cardinal.sum_const, Cardinal.mk_nat, Cardinal.lift_aleph0,
        Cardinal.lift_uzero, Cardinal.aleph0_mul_eq hκ] at this
      exact this
    refine le_trans (Cardinal.mk_le_of_injective
      (f := fun x : C s hs => (⟨b.h.onVertex s x.1, x.2⟩ : ↥(⋃ m, R m s hs)))
      (fun x y hxy => Subtype.ext ((b.h.onVertex s).injective (congrArg Subtype.val hxy)))) h1
  have hUL : (Gd.G b.U).LargeVertices D := (Gd.uniform μ hW b.U).largeVertices hlam0
  have hYL : (Gd.G Y).LargeVertices D := (Gd.uniform μ hW Y).largeVertices hlam0
  -- independence (aec.tex 4542 "because they are subsets of the target partition")
  have hw := infra_11_12_cu_indep hD hls0 b.h hUL Q hQ P' hP'Q
  -- the new pieces are points
  have hP'pt : ∀ s hs, P' s hs ⊆ (Gd.G b.U).inP s := by
    intro s hs x hx
    rw [(Gd.P b.U).inP_eq s]
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · exact (Gd.P b.U).piece_inPoint hD hls0 hs (b.g.extends_piece s hs ⟨z, hz, rfl⟩)
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
      have hy := (Gd.P Y).witnessing_inPoint hD hls0 hQ hs (hRC m s hs hm).1
      obtain ⟨x', hx', hP⟩ := infra_10_10_inPoint_down hD hls0
        (A := ⟨_, (Gd.P b.U).copy s, (Gd.P b.U).copy_strong s, (Gd.P b.U).copy_delta s⟩)
        (B := ⟨_, (Gd.P Y).copy s, (Gd.P Y).copy_strong s, (Gd.P Y).copy_delta s⟩)
        (b.h.onVertex s) (b.h.onVertex_strong s) (b.h.pointed s) hy ⟨x, rfl⟩
      rwa [(b.h.onVertex s).injective hx'] at hP
  have hlowpt : ∀ t, {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ P' s hs ∧
      (Gd.G b.U).le hst z = y} ⊆ (Gd.G b.U).inP t := by
    rintro t _ ⟨s, hs, hst, z, hz, rfl⟩
    have := hP'pt s hs hz
    rw [(Gd.P b.U).inP_eq] at this ⊢
    exact infra_10_10_inPoint_up
      (A := ⟨_, (Gd.P b.U).copy s, (Gd.P b.U).copy_strong s, (Gd.P b.U).copy_delta s⟩)
      (B := ⟨_, (Gd.P b.U).copy t, (Gd.P b.U).copy_strong t, (Gd.P b.U).copy_delta t⟩)
      ((Gd.G b.U).le hst) ((Gd.G b.U).le_strong hst) ((Gd.P b.U).copy_comm hst) this
  -- every piece of the union is spanned by the new pieces (aec.tex 4542 "an element occurs at a
  -- stage, is spanned there by the gained pieces and the old pieces, and the finite target
  -- supports of those gained pieces were requested at the next stage")
  have hcl : ∀ s (hs : s ∈ L) z, z ∈ (Gd.G b.U).piece s hs → z ∈ PointClosureOf
      ((Gd.G b.U).indep s)
      {y | ∃ r, ∃ hr : r ∈ L, ∃ hrs : r ⊆ s, ∃ w, w ∈ P' r hr ∧ (Gd.G b.U).le hrs w = y} := by
    intro s hs z hz
    rw [← (b.sub.2.2.2.2.2 s hs).2] at hz
    rcases hz with hz | hz
    · rw [(Gd.P b.U).pcl_eq hD hls0 hUL s (hlowpt s)]
      refine Matroid.subset_closure _ _ (by rw [(Gd.P b.U).mat_E]; exact hlowpt s) ?_
      exact ⟨s, hs, Finset.Subset.refl s, z, Or.inl hz,
        (DFunLike.congr_fun ((Gd.G b.U).le_refl s) z).trans rfl⟩
    · obtain ⟨j, k, hk, x, hx, rfl⟩ := hbx s hs z hz
      apply infra_11_12_cu_reflect hD hls0 b.h hUL hYL s (hlowpt s)
      have h1 := hsupp j.down s hs x hx
      have e : b.h.onVertex s (k.onVertex s x) = (a j.down).h.onVertex s x :=
        DFunLike.congr_fun (hk s) x
      rw [e]
      refine ⟨h1.1, InClosure.mono ?_ h1.2⟩
      rintro _ ⟨r, hr, hrs, w, hw | hw, rfl⟩
      · obtain ⟨x0, hx0, rfl⟩ := hw
        refine ⟨(Gd.G b.U).le hrs (b.g.onVertex r x0),
          ⟨r, hr, hrs, _, Or.inl ⟨x0, hx0, rfl⟩, rfl⟩, ?_⟩
        have := DFunLike.congr_fun (b.h.comm hrs) (b.g.onVertex r x0)
        simp only [Language.Embedding.comp_apply] at this
        rw [this, hbhg]
      · obtain ⟨x1, hx1⟩ := hbreq j.down r hr w hw
        refine ⟨(Gd.G b.U).le hrs x1, ⟨r, hr, hrs, x1,
          Or.inr (Set.mem_iUnion.2 ⟨j.down, by rw [hx1]; exact hw⟩), rfl⟩, ?_⟩
        have := DFunLike.congr_fun (b.h.comm hrs) x1
        simp only [Language.Embedding.comp_apply] at this
        rw [this, hx1]
  -- the span identities (aec.tex 4542 "Thus the span identities hold in both directions")
  have hwit : (Gd.G b.U).IsWitnessingPartition P' :=
    ⟨hw.1, hw.2, infra_11_12_cu_span hD hls0 (Gd.P b.U) hUL P' hP'pt hcl⟩
  let PP' := infra_11_12_repiecePointed (Gd.P b.U) P' hwit
  have huni : ((Gd.G b.U).repiece P').UniformAt μ := by
    refine ⟨(Gd.uniform μ hW b.U).1, fun s hs => ?_⟩
    show #(P' s hs) = μ
    have hH : #((Gd.G X).piece s hs) = μ :=
      ((Gd.G X).piece_card s hs).trans ((Gd.uniform μ hW X).2 s hs)
    have hgH : #(b.g.onVertex s '' (Gd.G X).piece s hs) = μ := by
      rw [Cardinal.mk_image_eq (b.g.onVertex s).injective, hH]
    apply le_antisymm
    · calc #(P' s hs) ≤ #(b.g.onVertex s '' (Gd.G X).piece s hs) + #(C s hs) :=
            Cardinal.mk_union_le _ _
        _ ≤ μ + μ := add_le_add hgH.le ((hCκ s hs).trans hκμ.le)
        _ = μ := Cardinal.add_eq_self (hκ.trans hκμ.le)
    · exact hgH.symm.le.trans (Cardinal.mk_le_mk_of_subset Set.subset_union_left)
  -- the arrows of the re-pieced union
  let g0 : GeometricArrow K (Gd.G X) ((Gd.G b.U).repiece P') :=
    { onVertex := b.g.onVertex
      onVertex_strong := b.g.onVertex_strong
      comm := b.g.comm
      extends_piece := fun s hs => Set.subset_union_left
      indep_image := b.g.indep_image }
  have hg0 : g0.IsPointed (Gd.P X) PP' := b.sub.2.2.2.1
  let h0 : PointedSystemMap PP' (Gd.P Y) :=
    { onVertex := b.h.onVertex
      onVertex_strong := b.h.onVertex_strong
      comm := b.h.comm
      pointed := b.h.pointed
      extends_witness := ⟨P', Q, ⟨hw.1, hw.2, fun t => rfl⟩, hQ, hP'Q⟩ }
  have hpe : IsPieceExtension g0 C := by
    intro s hs
    refine ⟨Set.disjoint_left.2 ?_, rfl⟩
    rintro _ ⟨z, hz, rfl⟩ hC
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hC
    exact (hRC m s hs hm).2 ⟨z, hz, (hbhg s z).symm⟩
  obtain ⟨Ub, sg, hsg, sh, hsh, g, h, extra, hsub, himg, htot, hext⟩ :=
    infra_11_12_cu_realize Gd hW sf f hfa _ PP' huni g0 hg0 h0 b.sub.2.2.2.2.1 C hpe
  refine ⟨Ub, sg, hsg, sh, hsh, g, h, extra, hsub, fun t x => ?_, ?_, fun s hs => ?_⟩
  · obtain ⟨k, hk, -⟩ := hab ⟨0⟩
    exact himg t _ ⟨k.onVertex t x, DFunLike.congr_fun (hk t) x⟩
  · rw [htot]
    exact complementTotal_le_of_forall C hκ hCκ
  · rw [hext s hs]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
    exact hRC m s hs hm

end
end AEC
end

/-! ### From infra_11_12_fb_congr -/
section
/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/06-calculus.tex:574-576
- step: a tied product depends only on the Galois types of its factors and of the joint.
- excerpt: aec.tex 2688 "The joint type of (x, y) over A, denoted p ⊗ q, is independent of all choices."; 4470 "the tuple d and every a_i retain their actual positions in U. Equivalently, the witnessing-chain amalgamation may retain all of these data in a common extension."
- note: proved (Dec 15): free lift y2 of q' over the host of p (general_theorem_6_10_scheme); y2 is a tied free lift of q too (infra_11_12_fb_source_congr), so p.join y2 is a product of p and q; the uniqueness clause of general_proposition_6_12_scheme identifies it with joint', and the product of p', q' is witnessed by the realization p and the lift y2. REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fb_product` along aec.tex 4470-4478. Used to read the product computed in the common extension of the witnessing chain back on the tuples hosted in U.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Tied products are invariant under Galois-type equality of the factors and the joint
(aec.tex 2688, 4470). -/
theorem infra_11_12_fb_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (A : W.Object μ hμ)
        (p q joint p' q' joint' : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ joint.idx)
        (e' : p'.idx ⊕ q'.idx ≃ joint'.idx) (ep : p.idx ≃ p'.idx) (eq : q.idx ≃ q'.idx)
        (ej : joint.idx ≃ joint'.idx),
        p.ν = μ → q.ν = μ → joint.ν = μ → p'.ν = μ → q'.ν = μ → joint'.ν = μ →
        #p.idx < μ → #q.idx < μ →
        SameGaloisType p p' ep (Equiv.refl _) → SameGaloisType q q' eq (Equiv.refl _) →
        SameGaloisType joint joint' ej (Equiv.refl _) →
        e.trans ej = (Equiv.sumCongr ep eq).trans e' →
        General.IsProductTied p q joint e → General.IsProductTied p' q' joint' e' := by
  obtain ⟨T6, h6, H6, -⟩ := general_theorem_6_10_scheme W hW T5 hT5
  obtain ⟨T12, h12, H12⟩ := general_proposition_6_12_scheme W hW T5 hT5
  refine ⟨T6 ∩ T12, EligibleSubclass.inter h6 h12, ?_⟩
  intro μ hμT hμ A p q joint p' q' joint' e e' ep eq ej hp hq hj hp' hq' hj' hpi hqi hgp hgq hgj
    hcomp hprod
  -- (a) a free lift y2 of q' over the host of p (Theorem 6.10, level μ)
  have hpT : p.ν ∈ T6 := by rw [hp]; exact hμT.1
  have hq'i : #q'.idx < μ := (Cardinal.mk_congr eq).symm.trans_lt hqi
  obtain ⟨y2, ey2, hy2, -, hfree⟩ :=
    H6 μ p.ν hμT.1 hpT hμ p.hν hp.symm.le p.incl p.incl_arrow q' hq' hq'i
  -- (b) y2 is also a tied free lift of q (same Galois type)
  have hfreeq : General.IsTiedFreeMixed p.incl q y2 (eq.trans ey2) :=
    infra_11_12_fb_source_congr p.incl q q' y2 eq ey2 hqi hgq hfree
  -- (c) p.join y2 is a product of p and q; uniqueness of products (Proposition 6.12)
  have hprod2 : General.IsProductTied p q (p.join y2)
      (Equiv.sumCongr (Equiv.refl _) (eq.trans ey2)) := by
    refine ⟨p, Equiv.refl _, SameGaloisType.refl p, y2, eq.trans ey2, hfreeq, ?_⟩
    refine fbs_congr ?_ rfl (SameGaloisType.refl (p.join y2))
    exact (Equiv.symm_trans_self _).symm
  obtain ⟨-, Huniq, -⟩ := H12 μ hμT.2 hμ A p q hp hq hpi hqi
  have S0 := Huniq joint (p.join y2) e (Equiv.sumCongr (Equiv.refl _) (eq.trans ey2)) hprod hprod2
    joint' (p.join y2) ej.symm (Equiv.refl _) hgj.swap_refl (SameGaloisType.refl _) hj'
    (hy2.trans hp)
  -- (d) read the product on p', q': realization p, free lift y2
  refine ⟨p, ep.symm, hgp.swap_refl.symm, y2, ey2, hfree, ?_⟩
  have S1 := fbs_reindex S0 (Equiv.sumCongr (Equiv.refl p.idx) (eq.trans ey2))
  refine fbs_congr ?_ ?_ S1
  · ext z
    have h1 := congrArg (fun φ : p.idx ⊕ q.idx ≃ joint'.idx => φ.symm z) hcomp
    simp only [Equiv.symm_trans_apply] at h1
    simp only [Equiv.trans_apply]
    rw [h1]
    rcases e'.symm z with a | b
    · simp
    · simp
  · rw [Equiv.refl_trans]
    exact Equiv.symm_trans_self _

end
end AEC
end

/-! ### From infra_11_12_fh_faces -/
section
/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:765-766
- step: G_L maps agreeing with sg, sh and sg ; sh compose to the map agreeing with the composite.
- excerpt: aec.tex 4528 "Call its image U."; 4332 "The basis partition witnesses the definition; it is not named in the system structure."
- note: proved (Dec 15). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fh_image` ("Call its image U", aec.tex 4528). Route: SchemeFacesAgree at each vertex; face vertex maps are equivalences, carriers are equivalences.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem castCarrier_trans_faces {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {Y : GeometricSystem K n L} {a b c : Finset (Fin n)}
    (e1 : a = b) (e2 : b = c) (x : (Y.vertex a).carrier) :
    castCarrier e2 (castCarrier e1 x) = castCarrier (e1.trans e2) x := by
  subst e1; subst e2; rfl

theorem castCarrier_inj_faces {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {Y : GeometricSystem K n L} {a b : Finset (Fin n)}
    (e : a = b) {x y : (Y.vertex a).carrier} (h : castCarrier e x = castCarrier e y) : x = y := by
  subst e; exact h

/-- Agreement with faces is compatible with composition (aec.tex 4528). -/
theorem infra_11_12_fh_faces {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν ρ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {hρ : ρ ∈ W.eligible} {X : W.Object μ hμ} {U : W.Object ν hν} {Y : W.Object ρ hρ}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gx Gu Gy : GeometricSystem K n L}
    {PX : Gx.IsPointed D} {PU : Gu.IsPointed D} {PY : Gy.IsPointed D}
    (g : GeometricArrow K Gx Gu) (h : PointedSystemMap PU PY) (f : PointedSystemMap PX PY)
    (sg : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν U))
    (sh : SystemArrow K S (W.asSystem hν U) (W.asSystem hρ Y))
    (Fx : SchemeFace W hμ X Gx) (Fu : SchemeFace W hν U Gu) (Fy : SchemeFace W hρ Y Gy)
    (hg : SchemeFacesAgree g sg Fx Fu) (hh : SchemeFacesAgreeP h sh Fu Fy)
    (hf : SchemeFacesAgreeP f (SystemArrow.comp sg sh) Fx Fy) :
    ∀ t, (h.onVertex t).comp (g.onVertex t) = f.onVertex t := by
  intro t
  obtain ⟨w, rfl⟩ := Fx.vertex.surjective t
  ext z
  obtain ⟨x, rfl⟩ := (Fx.carrier w).surjective z
  obtain ⟨e1, h1⟩ := hg w
  obtain ⟨e2, h2⟩ := hh w
  obtain ⟨e3, h3⟩ := hf w
  apply castCarrier_inj_faces e3
  rw [← h3]
  change _ = Fy.carrier w (sh.onVertex w (sg.onVertex w x))
  rw [h2, h1, PointedSystemMap.onVertex_castCarrier_occ, castCarrier_trans_faces]
  rfl

end
end AEC
end

/-! ### From infra_11_12_chosen -/
section
/-!
- result: Claim 11.12, third assertion, in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:811-836
- step: "For the final assertion fix the target partition ... Starting with a bounded-rank
  subextension containing d, repeat the following construction countably many times. ... The C_s are
  precisely complementary pieces of the union, have total size at most κ, and are subsets of the
  prescribed C_{s^Y}."
- assembly: the first stage from the bounded assertion; each round requests the supports
  (`infra_11_12_ch_support`) and includes them (`infra_11_12_ch_include`); the union of the rounds
  (`infra_11_12_ch_union`) at the levels of the limit step (`infra_11_12_bd_limit`).
- Interpretation (aec.tex 4536 "κ = max(τ, ℵ₀) < µ"): the levels are refined to `µ > ℵ₀`, so that
  `κ < µ` also for finite `d`; and to `µ ≥ λ₀` (aec.tex 4316 "All model sizes exceed the threshold
  of Corollary 10.10"), used by the span calculation of the union (`infra_11_12_ch_union`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Claim 11.12, third assertion, from the second. -/
theorem infra_11_12_chosen (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
    (hbd : BoundedRankCost K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      ChosenRankCost K S W Gd T' hT' := by
  classical
  obtain ⟨T2, hE2, hT2, hlim⟩ := infra_11_12_bd_limit K S W hpack Gd hD hls0 T hTe hT
  have hE3 : EligibleSubclass T (eligibleTail T2 (Order.succ ℵ₀ ⊔ D.lam0)) :=
    EligibleSubclass.tail hE2 _
  have hT3 : Tail W.eligible (eligibleTail T2 (Order.succ ℵ₀ ⊔ D.lam0)) :=
    ⟨fun μ hμ => hT2.1 hμ.1, hE3.2.1⟩
  refine ⟨_, hE3, hT3, ?_⟩
  intro μ hμ X Y sf hsf f hfa Q hQ hfQ ι d hι
  have hμ2 : μ ∈ T2 := hμ.1
  have hℵμ : ℵ₀ < μ := Order.succ_le_iff.mp (le_sup_left.trans hμ.2)
  have hlam0 : D.lam0 ≤ μ := le_sup_right.trans hμ.2
  have hκ : ℵ₀ ≤ max #ι ℵ₀ := le_max_right _ _
  have hκμ : max #ι ℵ₀ < μ := max_lt hι hℵμ
  obtain ⟨U0, sg0, hsg0, sh0, hsh0, g0, h0, extra0, hsub0, hcov0, htot0⟩ :=
    hbd μ (hE2.1 hμ2) X Y sf hsf f hfa d hι
  let a0 : {a : GLSubext Gd sf f // complementTotal a.extra ≤ max #ι ℵ₀} :=
    ⟨⟨U0, sg0, hsg0, sh0, hsh0, g0, h0, extra0, hsub0⟩, htot0⟩
  have hstep : ∀ a : {a : GLSubext Gd sf f // complementTotal a.extra ≤ max #ι ℵ₀},
      ∃ (R : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier)
        (b : {a : GLSubext Gd sf f // complementTotal a.extra ≤ max #ι ℵ₀}),
        ((∀ s hs, R s hs ⊆ targetComplement Gd f Q s hs) ∧ (∀ s hs, #(R s hs) ≤ max #ι ℵ₀) ∧
          a.1.SupportedBy Gd R) ∧ a.1.Le b.1 ∧
          ∀ s hs y, y ∈ R s hs → ∃ x, b.1.h.onVertex s x = y := by
    intro a
    obtain ⟨R, hRC, hRκ, hsupp⟩ := infra_11_12_ch_support K S W Gd hD hls0 Q hQ hfQ a.1 hκ a.2
    obtain ⟨b, hab, hb, hreq⟩ := infra_11_12_ch_include K S W Gd T hT hbd μ (hE2.1 hμ2) X Y sf f
      a.1 R hκ hκμ a.2 hRκ
    exact ⟨R, ⟨b, hb⟩, ⟨hRC, hRκ, hsupp⟩, hab, hreq⟩
  choose R nxt hR using hstep
  let seq : ℕ → {a : GLSubext Gd sf f // complementTotal a.extra ≤ max #ι ℵ₀} :=
    fun m => Nat.rec a0 (fun _ a => nxt a) m
  obtain ⟨U, sg, hsg, sh, hsh, g, h, extra, hsub, hcov, htot, hQ'⟩ :=
    infra_11_12_ch_union K S W Gd hD hls0 T2 hT2 hlim μ hμ2 hlam0 X Y sf hsf f hfa Q hQ hfQ hκ hκμ
      (fun m => (seq m).1) (fun m => R (seq m))
      (fun m => (hR (seq m)).2.1) (fun m => (hR (seq m)).1.1) (fun m => (hR (seq m)).1.2.1)
      (fun m => (hR (seq m)).1.2.2) (fun m => (hR (seq m)).2.2)
  refine ⟨U, sg, hsg, sh, hsh, g, h, extra, hsub, fun i => ?_, htot, hQ'⟩
  obtain ⟨x, hx⟩ := hcov0 i
  obtain ⟨x', hx'⟩ := hcov (d i).1 x
  exact ⟨x', hx'.trans hx⟩

end
end AEC
end

/-! ### From infra_11_12_fb_product -/
section
/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:763-792
- step: "The witnessing-chain assertion of Theorem 7.13 retains this configuration in a chain
  X = V_0 → V_1 → ⋯ → V_ω, where a_i is free over V_i from X and belongs to V_{i+1}. We may construct
  this chain inside the actual U. ... The tuple d is finite, so Proposition 6.13 at the limit of
  cofinality ω makes the actual type tp(d/V_ω; U) free from some V_n. Hence d and a_n have product
  over V_n. The base-change rule of Proposition 6.12, together with the freeness of a_n over V_n
  from X, gives that a_n and d have product over X."
- note: proved (Dec 15). The ω-list (a_i) (indexed by ULift ℕ) is product-independent by Claim 11.11 (infra_11_11_fresh_pi, with FiniteFreshProduct from infra_11_11_remaining: aec.tex 4470 "It is jointly fresh and hence product-independent over X"); Theorem 7.13's witnessing chain (infra_713s_witness) is built in a common extension (aec.tex 4470 "Equivalently, the witnessing-chain amalgamation may retain all of these data in a common extension"); fb_local, fb_join, fb_swap, fb_descend, fb_swap and fb_congr then give the product over X. INTERPRETATION: the levels are restricted to ℵ₀ < μ (eligibleTail ... (succ ℵ₀)), an eligible subclass of T, so the ω-list is bounded below μ (Theorem 7.13 asks |list| < μ); the conclusion is asserted on an eligible subclass, as the statement already allows.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Some `a_k` and `d` have (tied) product over `X`. -/
theorem infra_11_12_fb_product (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FreshSequenceProduct K S W Gd T' hT' := by
  /- Assembly (aec.tex 4470-4478). -/
  by_cases hS : Nonempty S.Vertex
  swap
  · refine ⟨T, ⟨subset_rfl, hTe.2.1, hTe.2.2⟩, hT, ?_⟩
    intro μ hμ X U Y sf sg hsg sh f g h extra ι dU s hs a hset
    exact absurd ⟨(Gd.F X).vertex.symm ∅⟩ hS
  -- Claim 11.11: "It is jointly fresh and hence product-independent over X" (aec.tex 4470)
  obtain ⟨Tr, hTer, hTr, -, hprodr, -⟩ := infra_11_11_remaining K S W hpack Gd hD hls0 ⟨T, hTe⟩
  have hTe0 : EligibleSubclass W.eligible (T ∩ Tr) := EligibleSubclass.inter hTe hTer
  have hE0 : EligibleSubclass T (T ∩ Tr) := ⟨Set.inter_subset_left, hTe0.2.1, hTe0.2.2⟩
  have hT0 : Tail W.eligible (T ∩ Tr) := ⟨hTe0.1, hTe0.2.1⟩
  have hprod0 : FiniteFreshProduct K S W Gd (T ∩ Tr) hT0 := hprodr.mono Set.inter_subset_right
  obtain ⟨Cl⟩ := general_levelClosure W hpack (T ∩ Tr) hTe0
  obtain ⟨Tw, hw, Hw⟩ := infra_713s_witness W hpack (T ∩ Tr) hTe0 Cl
  obtain ⟨Tl, hl, Hl⟩ := infra_11_12_fb_local W hpack (T ∩ Tr) hTe0
  obtain ⟨Tc, hc, Hc⟩ := infra_11_12_fb_congr W hpack (T ∩ Tr) hTe0
  obtain ⟨Ts, hs', Hs⟩ := infra_11_12_fb_swap W hpack (T ∩ Tr) hTe0
  obtain ⟨Td, hd, Hd⟩ := infra_11_12_fb_descend W hpack (T ∩ Tr) hTe0 hS
  have hI : EligibleSubclass (T ∩ Tr)
      (eligibleTail ((((Tw ∩ Tl) ∩ Tc) ∩ Ts) ∩ Td) (Order.succ ℵ₀)) :=
    ((((hw.inter hl).inter hc).inter hs').inter hd).tail _
  have hTE' := EligibleSubclass.trans hI hTe0
  refine ⟨_, EligibleSubclass.trans hI hE0, ⟨hTE'.1, hTE'.2.1⟩, ?_⟩
  intro μ hμ X U Y sf sg hsg sh f g h extra ι dU s hs a hset
  have hμe : μ ∈ W.eligible := hTE'.1 hμ
  have hμw : μ ∈ Tw := hμ.1.1.1.1.1
  have hμl : μ ∈ Tl := hμ.1.1.1.1.2
  have hμc : μ ∈ Tc := hμ.1.1.1.2
  have hμs : μ ∈ Ts := hμ.1.1.2
  have hμd : μ ∈ Td := hμ.1.2
  have hμ0 : ℵ₀ < μ := Order.succ_le_iff.mp hμ.2
  have hμT0 : μ ∈ T ∩ Tr := hw.1 hμw
  obtain ⟨-, hsub, hfinι, -, -, hfr⟩ := hset
  obtain ⟨-, hface, -, hpt, -, -⟩ := hsub
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμe
  have hlenA : #PUnit.{u + 1} < μ := (Cardinal.lt_aleph0_of_finite _).trans_le hinf
  have hlenD : #ι < μ := (Cardinal.lt_aleph0_of_finite _).trans_le hinf
  -- the jointly fresh ω-list (a_i) over X, hosted in U, is product-independent
  let Ls := freshList sg hsg (Gd.F U) (ι := ULift.{u} ℕ) (fun _ => s) (fun _ => hs)
    (fun i => a i.down)
  letI : LinearOrder Ls.δ := (inferInstance : LinearOrder (ULift.{u} ℕ))
  haveI : WellFoundedLT Ls.δ := (inferInstance : WellFoundedLT (ULift.{u} ℕ))
  have hPI : General.ProductIndependentTied Ls :=
    infra_11_11_fresh_pi K S W Gd (T ∩ Tr) hT0 hprod0 μ hμT0 X U sg hsg g (ι := ULift.{u} ℕ)
      (fun _ => s) (fun _ => hs) (fun i => a i.down) hpt hface
      (hfr.comp (fun i : ULift.{u} ℕ => i.down) ULift.down_injective)
  have hcard : #(Σ i, Ls.indexAt i) < μ := by
    show #(Σ _ : ULift.{u} ℕ, PUnit.{u + 1}) < μ
    rw [Cardinal.mk_congr (Equiv.sigmaPUnit _), Cardinal.mk_eq_aleph0]
    exact hμ0
  -- the witnessing chain X = V_0 → V_1 → ⋯ → V_ω of Theorem 7.13 (in a common extension)
  obtain ⟨C⟩ := Hw μ hμw hμe X Ls hPI hcard
  -- d, read in the ambient of the chain, over V_ω
  let p : TupleOver K S W hμe (C.stage ⊤) :=
    asTuple C.toTop C.toTop_arrow (fun i => C.listToTop.mapOcc (dU i))
  -- Proposition 6.13: tp(d/V_ω) is free from some V_k
  obtain ⟨k, hkfree⟩ := Hl μ hμl hμe X Ls (⟨Equiv.ulift, Iff.rfl⟩ : Ls.δ ≃o ℕ) C p rfl hfinι
  have hk : ((k : WithTop Ls.δ)) ≤ ⊤ := le_top
  let aK : TupleOver K S W hμe (C.stage (k : WithTop Ls.δ)) :=
    asTuple (C.step hk) (C.step_arrow hk) (C.mark k ⊤ (WithTop.coe_lt_top k))
  let dK : TupleOver K S W hμe (C.stage (k : WithTop Ls.δ)) := p.restrict (C.step hk) (C.step_arrow hk)
  -- "Hence d and a_n have product over V_n" (aec.tex 4476)
  have P1 : General.IsProductTied aK dK (aK.join p) (Equiv.refl _) :=
    infra_11_12_fb_join (C.step hk) (C.step_arrow hk) (C.mark k ⊤ (WithTop.coe_lt_top k)) p hkfree
  have P2 := Hs μ hμs hμe (C.stage (k : WithTop Ls.δ)) aK dK (aK.join p) (Equiv.refl _) rfl rfl rfl
    hlenA hlenD P1
  -- base change along X → V_k, with a_k free over V_k from X (aec.tex 4478)
  have hfreeA : General.IsTiedFreeMixed (C.into (k : WithTop Ls.δ))
      (aK.restrict (C.into (k : WithTop Ls.δ)) (C.into_arrow _)) aK (Equiv.refl _) := C.free k
  have P3 := Hd μ hμd hμe X (C.stage (k : WithTop Ls.δ)) (C.into _) (C.into_arrow _) dK aK
    (aK.join p) _ rfl rfl rfl hlenD hlenA hfreeA P2
  have P4 := Hs μ hμs hμe X _ _ _ _ rfl rfl rfl hlenD hlenA P3
  -- the tuples built in the chain have the Galois types of a_k, d and (a_k, d) in U
  have hcomm : ∀ v x, C.toTop.onVertex v ((C.step hk).onVertex v ((C.into _).onVertex v x)) =
      C.listToTop.onVertex v (sg.onVertex v x) := by
    intro v x
    have h1 := DFunLike.congr_fun (C.into_step hk v) x
    have h2 := DFunLike.congr_fun (C.comm_A v) x
    simp only [Language.Embedding.comp_apply] at h1 h2
    rw [h1]; exact h2
  have hreflP : W.permitted (X := C.top) (Y := C.top) (SystemArrow.refl (W.asSystem hμe C.top)) :=
    W.structural_iso C.top C.top (SystemArrow.refl _) (W.isStructIso_refl C.top)
  have G1 : SameGaloisType (aK.restrict (C.into _) (C.into_arrow _))
      (singleOver sg hsg (seqOcc K S W Gd hs a k.down)) (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨μ, hμe, C.top, C.toTop, C.listToTop, C.toTop_arrow, C.listToTop_arrow, ?_, ?_⟩
    · intro v; ext x; exact hcomm v x
    · intro i; exact C.mark_spec k PUnit.unit
  have G2 : SameGaloisType (dK.restrict (C.into _) (C.into_arrow _)) (asTuple sg hsg dU)
      (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨μ, hμe, C.top, SystemArrow.refl _, C.listToTop, hreflP, C.listToTop_arrow, ?_, ?_⟩
    · intro v; ext x; exact hcomm v x
    · intro i; rfl
  have G3 : SameGaloisType ((aK.join p).restrict (C.into _) (C.into_arrow _))
      (asTuple sg hsg (Sum.elim (fun _ : PUnit.{u + 1} => seqOcc K S W Gd hs a k.down) dU))
      (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨μ, hμe, C.top, SystemArrow.refl _, C.listToTop, hreflP, C.listToTop_arrow, ?_, ?_⟩
    · intro v; ext x; exact hcomm v x
    · rintro (i | i)
      · exact C.mark_spec k PUnit.unit
      · rfl
  refine ⟨k.down, Hc μ hμc hμe X (aK.restrict (C.into _) (C.into_arrow _))
    (dK.restrict (C.into _) (C.into_arrow _)) ((aK.join p).restrict (C.into _) (C.into_arrow _))
    (singleOver sg hsg (seqOcc K S W Gd hs a k.down))
    (asTuple sg hsg dU)
    (asTuple sg hsg (Sum.elim (fun _ : PUnit.{u + 1} => seqOcc K S W Gd hs a k.down) dU)) _
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) rfl rfl rfl rfl rfl rfl hlenA hlenD
    G1 G2 G3 ?_ P4⟩
  ext x
  rcases x with x | x <;> rfl

end
end AEC
end

/-! ### From infra_11_12_fh_present -/
section
/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:765-766
- step: the hull Z, re-pieced by Lemma 11.4 to extend the pieces of X, is realized as an object U isomorphic to Z by permitted arrows both ways, with a pointed piece-preserving arrow G_X → G_U.
- excerpt: aec.tex 4528 "Call its image U."; 4332 "The basis partition witnesses the definition; it is not named in the system structure."
- note: proved (Dec 15); proof copied from infra_11_11_pp_present with the inverse realization arrow added (PointedSystemMap.exists_inverse). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fh_image` ("Call its image U", aec.tex 4528). Route: as `infra_11_11_pp_present` (Lemma114Extend, repiece, realize), exposing the inverse realization arrow (GeometricArrow.exists_inverse, arrow_exists, permitted_iff).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Scheme arrows agreeing with mutually inverse maps of `G_L` are mutually inverse. -/
theorem infra_11_12_fh_inv_aux {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {O1 : W.Object μ hμ} {O2 : W.Object ν hν} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {G1 G2 : GeometricSystem K n L} {P1 : G1.IsPointed D}
    {P2 : G2.IsPointed D} (a : PointedSystemMap P1 P2) (b : PointedSystemMap P2 P1)
    (sa : SystemArrow K S (W.asSystem hμ O1) (W.asSystem hν O2))
    (sb : SystemArrow K S (W.asSystem hν O2) (W.asSystem hμ O1))
    (F1 : SchemeFace W hμ O1 G1) (F2 : SchemeFace W hν O2 G2)
    (ha : SchemeFacesAgreeP a sa F1 F2) (hb : SchemeFacesAgreeP b sb F2 F1)
    (hab : ∀ t z, b.onVertex t (a.onVertex t z) = z) :
    ∀ v x, sb.onVertex v (sa.onVertex v x) = x := by
  intro v x
  obtain ⟨e1, h1⟩ := ha v
  obtain ⟨e2, h2⟩ := hb v
  apply (F1.carrier v).injective
  rw [h2, h1, PointedSystemMap.onVertex_castCarrier_occ, hab, castCarrier_trans_faces]
  rfl

/-- The re-pieced hull as an object of `G_L` (aec.tex 4528). -/
theorem infra_11_12_fh_present (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ} {L : Set (Finset (Fin n))}
    {D : MinimalData K} (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0) (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (X Z : W.Object μ hμ)
    (sz : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z))
    (hsz : W.permitted (X := X) (Y := Z) sz) :
    ∃ (U : W.Object μ hμ) (k : SystemArrow K S (W.asSystem hμ Z) (W.asSystem hμ U))
      (hk : W.permitted (X := Z) (Y := U) k)
      (kinv : SystemArrow K S (W.asSystem hμ U) (W.asSystem hμ Z))
      (hkinv : W.permitted (X := U) (Y := Z) kinv)
      (geo : GeometricArrow K (Gd.G X) (Gd.G U)),
      (∀ v x, kinv.onVertex v (k.onVertex v x) = x) ∧
      (∀ v y, k.onVertex v (kinv.onVertex v y) = y) ∧
      geo.IsPointed (Gd.P X) (Gd.P U) ∧
      SchemeFacesAgree geo (SystemArrow.comp sz k) (Gd.F X) (Gd.F U) := by
  classical
  -- the arrow of Definition 11.1 carried by s, with witnessing partitions R of X and Q of Z
  obtain ⟨f, hag⟩ := (Gd.permitted_iff μ μ hμ hμ X Z sz).1 hsz
  obtain ⟨R, Q, hR, hQ, hRQ⟩ := f.extends_witness
  have hcV : (Gd.G X).LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective ((Gd.P X).copy t).injective
  have hind : ∀ t (S' : Set ((Gd.G X).vertex t).carrier),
      (Gd.G X).indep t S' ↔ (Gd.G Z).indep t (f.onVertex t '' S') := fun t S' => by
    rw [(Gd.P X).indep_eq, (Gd.P Z).indep_eq]
    exact pointIndep_map_iff K D hD _ _ ((Gd.P X).copy t) ((Gd.P Z).copy t) (f.onVertex t)
      ((Gd.G X).inK t) ((Gd.G Z).inK t) ((Gd.P X).copy_strong t) (f.onVertex_strong t)
      (f.pointed t) (hcV t) hls0 S'
  -- the same map between the systems re-pieced by R and Q (aec.tex 4332: pieces not named)
  let PXR := (Gd.P X).repiece R hR
  let PYQ := (Gd.P Z).repiece Q hQ
  let gR : GeometricArrow K ((Gd.G X).repiece R) ((Gd.G Z).repiece Q) :=
    { onVertex := f.onVertex
      onVertex_strong := f.onVertex_strong
      comm := f.comm
      extends_piece := hRQ
      indep_image := hind }
  have hgp : gR.IsPointed PXR PYQ := fun t => f.pointed t
  let extra : ∀ s, s ∈ L → Set (((Gd.G Z).repiece Q).vertex s).carrier :=
    fun s hs => Q s hs \ f.onVertex s '' R s hs
  have hpe : IsPieceExtension gR extra := fun s hs =>
    ⟨Set.disjoint_sdiff_right, Set.union_sdiff_cancel (hRQ s hs)⟩
  -- the named pieces of X are a witnessing partition of the re-pieced X
  have hN := (Gd.P X).piece_witnessing
  have hR' : ((Gd.G X).repiece R).IsWitnessingPartition (Gd.G X).piece :=
    ⟨hN.1, hN.2.1, fun t => (hR.2.2 t).symm.trans (hN.2.2 t)⟩
  -- Lemma 11.4 exchange: f(named pieces of X) ∪ (Q \ f(R)) is a witnessing partition of Z
  obtain ⟨hQw, -⟩ := infra_11_10_tb_exchange K hD hls0 PXR PYQ gR hgp extra hpe
    (Gd.G X).piece hR'
  let Q' : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier :=
    fun s hs => f.onVertex s '' (Gd.G X).piece s hs ∪ extra s hs
  have hQ' : (Gd.G Z).IsWitnessingPartition Q' :=
    ⟨hQw.1, hQw.2.1, fun t => (hQ.2.2 t).trans (hQw.2.2 t)⟩
  -- Z re-pieced by Q' is a pointed system uniform at μ
  let G' := (Gd.G Z).repiece Q'
  let PG' : G'.IsPointed D := (Gd.P Z).repiece Q' hQ'
  have hvert : ∀ t, #((Gd.G Z).vertex t).carrier = μ := fun t => by
    have h1 := Cardinal.mk_congr ((Gd.F Z).carrier ((Gd.F Z).vertex.symm t))
    rw [(Gd.F Z).vertex.apply_symm_apply t] at h1
    rw [← h1]
    exact W.vertex_card hμ Z _
  have hpiece : ∀ s (hs : s ∈ L), #((Gd.G X).piece s hs) = μ :=
    fun s hs => ((Gd.G X).piece_card s hs).trans ((Gd.uniform μ hμ X).2 s hs)
  have hG' : G'.UniformAt μ := by
    refine ⟨(Gd.uniform μ hμ Z).1, fun s hs => ?_⟩
    show #(Q' s hs) = μ
    refine le_antisymm ((Cardinal.mk_set_le _).trans (hvert s).le) ?_
    calc μ = #((Gd.G X).piece s hs) := (hpiece s hs).symm
      _ = #(f.onVertex s '' (Gd.G X).piece s hs) :=
          (Cardinal.mk_image_eq (f.onVertex s).injective).symm
      _ ≤ #(Q' s hs) := Cardinal.mk_le_mk_of_subset Set.subset_union_left
  -- an object U presenting it, and the scheme arrow Z → U
  obtain ⟨U, φ, hφp, hφb, hφo⟩ := Gd.realize μ hμ G' PG' hG'
  let ψ : PointedSystemMap (Gd.P Z) (Gd.P U) :=
    { onVertex := φ.onVertex
      onVertex_strong := φ.onVertex_strong
      comm := φ.comm
      pointed := hφp
      extends_witness := ⟨Q', (Gd.G U).piece, hQ', (Gd.P U).piece_witnessing,
        fun s hs => (hφo s hs).le⟩ }
  obtain ⟨k, hagk⟩ := Gd.arrow_exists μ μ hμ hμ Z U ψ
  have hk : W.permitted (X := Z) (Y := U) k := (Gd.permitted_iff μ μ hμ hμ Z U k).2 ⟨ψ, hagk⟩
  -- X → U carries the named pieces of X into those of U
  let fN : GeometricArrow K (Gd.G X) G' :=
    { onVertex := f.onVertex
      onVertex_strong := f.onVertex_strong
      comm := f.comm
      extends_piece := fun s hs => Set.subset_union_left
      indep_image := hind }
  obtain ⟨geo, hgeo⟩ := GeometricArrow.exists_comp K (Gd.G X) G' (Gd.G U) fN φ
  have hcZ : (Gd.G Z).LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective ((Gd.P Z).copy t).injective
  obtain ⟨ψi, hψl, hψr⟩ := PointedSystemMap.exists_inverse hD hls0 hcZ ψ hφb
  obtain ⟨kinv, hagki⟩ := Gd.arrow_exists μ μ hμ hμ U Z ψi
  have hkinv : W.permitted (X := U) (Y := Z) kinv :=
    (Gd.permitted_iff μ μ hμ hμ U Z kinv).2 ⟨ψi, hagki⟩
  refine ⟨U, k, hk, kinv, hkinv, geo, infra_11_12_fh_inv_aux ψ ψi k kinv _ _ hagk hagki hψl,
    infra_11_12_fh_inv_aux ψi ψ kinv k _ _ hagki hagk hψr, fun t => ?_, fun v => ?_⟩
  · rw [hgeo, Language.Embedding.comp_assoc]
    exact (congrArg (fun e => (φ.onVertex t).comp e) (f.pointed t)).trans (hφp t)
  · obtain ⟨h1', e1'⟩ := hag v
    obtain ⟨h2', e2'⟩ := hagk v
    refine ⟨h1'.trans h2', fun x => ?_⟩
    have key : ∀ {a b c : Finset (Fin n)} (h1 : a = b) (h2 : b = c)
        (y : ((Gd.G X).vertex a).carrier),
        castCarrier h2 (φ.onVertex b (castCarrier h1 (f.onVertex a y))) =
          castCarrier (h1.trans h2) ((φ.onVertex a).comp (f.onVertex a) y) := by
      intro a b c h1 h2 y
      subst h1
      subst h2
      rfl
    show (Gd.F U).carrier v (k.onVertex v (sz.onVertex v x)) = _
    rw [e2', e1', hgeo]
    exact key h1' h2' _


end
end AEC
end

/-! ### From infra_11_12_finite_bound -/
section
/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:764-767
- step: "For finite d, take an all-dominated object over X + d and embed it into Y by Proposition 7.5.
  Call its image U. Suppose one complementary piece of U is infinite. ... Therefore every
  complementary piece of U is finite."
- `X → U → Y`, a finite tuple `d` in `U` with `U` all-dominated over `X + d`: every complementary
  piece of `U` is finite. An infinite piece gives a jointly fresh `ω`-sequence
  (`infra_11_12_finite_chain`); some `a_k` and `d` have product over `X` (`infra_11_12_fb_product`);
  domination makes `tp(a_k/U)` free from `X` (`infra_11_12_fb_dominated`); Claim 11.11 forbids it
  (`infra_11_12_fb_contra`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Every complementary piece of an all-dominated hull of a finite tuple is finite. -/
theorem infra_11_12_finite_bound (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
    (hfresh : FreeLiftFresh K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FiniteComplementBound K S W Gd T' hT' := by
  obtain ⟨T2, hE2, hT2, hprod⟩ := infra_11_12_fb_product K S W hpack Gd hD hls0 T hTe hT
  have hE2' : EligibleSubclass W.eligible T2 := EligibleSubclass.trans hE2 hTe
  obtain ⟨T3, hE3, hT3, hfree⟩ :=
    infra_11_12_fb_dominated K S W hpack Gd hD hls0 T2 hE2' hT2 hprod
  refine ⟨T3, EligibleSubclass.trans hE3 hE2, hT3, ?_⟩
  intro μ hμ X U Y sf hsf sg hsg sh hsh f g h extra hfa hsub ι _ dU hdom s hs
  by_contra hinf
  have hκ : ℵ₀ ≤ #(↥(extra s hs)) := not_lt.mp hinf
  obtain ⟨a, ha, hfr⟩ := infra_11_12_finite_chain g extra hsub.2.2.2.2.2 s hs hκ
  have hset : FreshSequenceSetting K S W Gd sf sg hsg sh f g h extra dU s hs a :=
    ⟨hfa, hsub, inferInstance, hdom, ha, hfr⟩
  obtain ⟨k, hk⟩ := hfree μ hμ X U Y sf sg hsg sh f g h extra dU s hs a hset
  exact infra_11_12_fb_contra K S W Gd T hT hfresh μ (hE2.1 (hE3.1 hμ)) X U Y sf sg hsg sh f g h
    extra dU s hs a hset k hk

end
end AEC
end

/-! ### From infra_11_12_fh_image -/
section
/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:765-766
- step: "Call its image U." (aec.tex 4528)
- The embedded hull, re-pieced to extend the pieces of `X`, is an object of `G_L` (4332) and a
  subextension `X → U → Y`; domination over `X + d` transfers along the identification.
- note: assembly (Dec 15) of fh_present, fh_dominated, fh_occ, fh_faces. REPAIR OF STUB DECOMPOSITION. The earlier obstruction note (the realized object need not share the vertex bijection of X) is answered by GLSchemeBase.arrow_exists: its SchemeFacesAgreeP includes equality of the face vertex maps, so the realized object comes with an agreeing scheme arrow.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Geometric half of the hull step ("Call its image U") of Claim 11.12. -/
theorem infra_11_12_fh_image (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FiniteHullImage K S W Gd T' hT' := by
  classical
  have hTT : EligibleSubclass T T := ⟨subset_rfl, hTe.2.1, hTe.2.2⟩
  refine ⟨T, hTT, hT, ?_⟩
  intro μ hμ X Z Y sf hsf sz hsz sk hsk f hf hcomp ι d b hι hb hbd
  obtain ⟨U, k, hk, kinv, hkinv, geo, hl, hr, hgeoP, hgeoF⟩ :=
    infra_11_12_fh_present K S W Gd hD hls0 μ (Tail.mem hT hμ) X Z sz hsz
  have hsh := W.comp kinv sk hkinv hsk
  obtain ⟨h, hh⟩ := (Gd.permitted_iff μ μ _ _ U Y (SystemArrow.comp kinv sk)).1 hsh
  have hsg := W.comp sz k hsz hk
  have hc : SystemArrow.comp (SystemArrow.comp sz k) (SystemArrow.comp kinv sk) = sf := by
    rw [← hcomp]
    apply SystemArrow.ext
    intro v
    ext x
    simp [SystemArrow.comp, hl]
  have hocc : ∀ i, (SystemArrow.comp kinv sk).mapOcc (k.mapOcc (b i)) =
      (Gd.F Y).occOf (d i).1 (d i).2 := by
    intro i
    rw [← hbd i]
    show (⟨(b i).1, sk.onVertex (b i).1 (kinv.onVertex (b i).1 (k.onVertex (b i).1 (b i).2))⟩ :
      Occurrence K S _) = ⟨(b i).1, sk.onVertex (b i).1 (b i).2⟩
    rw [hl]
  choose dU hdU1 hdU2 using fun i =>
    infra_11_12_fh_occ h (SystemArrow.comp kinv sk) (Gd.F U) (Gd.F Y) hh (k.mapOcc (b i))
      (d i).1 (d i).2 (hocc i)
  refine ⟨U, SystemArrow.comp sz k, hsg, SystemArrow.comp kinv sk, hsh, geo, h,
    fun s hs => (Gd.G U).piece s hs \ geo.onVertex s '' (Gd.G X).piece s hs,
    ⟨hc, hgeoF, hh, hgeoP, ?_, fun s hs => ⟨Set.disjoint_sdiff_right,
      Set.union_sdiff_cancel (geo.extends_piece s hs)⟩⟩, dU, hdU2, ?_⟩
  · exact infra_11_12_fh_faces geo h f _ _ (Gd.F X) (Gd.F U) (Gd.F Y) hgeoF hh (hc ▸ hf)
  · have heq : (fun i => (Gd.F U).occOf (d i).1 (dU i)) = fun i => k.mapOcc (b i) :=
      funext hdU1
    rw [heq]
    exact infra_11_12_fh_dominated sz hsz k hk kinv hkinv hl hr b
      (hι.trans_le (W.eligible_infinite μ (Tail.mem hT hμ))) hb

end
end AEC
end

/-! ### From infra_11_12_finite_hull -/
section
/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:764-766
- step: "For finite d, take an all-dominated object over X + d and embed it into Y by Proposition 7.5.
  Call its image U."
- The all-dominated object over `X + d` is the hull of Theorem 7.9 / Proposition 7.5 for the scheme
  `G_L` (4482 "All the one-dimensional calculus and dominated-hull results are then available for
  G_L"); its image is a subextension `X → U → Y` of `G_L` (glue of `infra_11_12_fh_scheme` and
  `infra_11_12_fh_image`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The hull step of Claim 11.12: an all-dominated object over `X + d` embedded into `Y`. -/
theorem infra_11_12_finite_hull (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FiniteHullEmbeds K S W Gd T' hT' := by
  obtain ⟨T2, hE2, hT2, hsch⟩ := infra_11_12_fh_scheme K S W hpack Gd hD hls0 T hTe hT
  obtain ⟨T3, hE3, hT3, himg⟩ := infra_11_12_fh_image K S W hpack Gd hD hls0 T2
    (EligibleSubclass.trans hE2 hTe) hT2
  refine ⟨T3, EligibleSubclass.trans hE3 hE2, hT3, ?_⟩
  intro μ hμ X Y sf hsf f hfa ι d hd
  obtain ⟨Z, sz, hsz, sk, hsk, b, hcomp, hdom, hb⟩ := hsch μ (hE3.1 hμ) X Y sf hsf d hd
  exact himg μ hμ X Z Y sf hsf sz hsz sk hsk f hfa hcomp d b hd hdom hb

end
end AEC
end

/-! ### From infra_11_12_finite -/
section
/-!
- result: Claim 11.12, first assertion, in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:751-753
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Claim 11.12, first assertion. -/
theorem infra_11_12_finite (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
    (hfresh : FreeLiftFresh K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FiniteRankCost K S W Gd T' hT' := by
  obtain ⟨T2, hE2, hT2, hhull⟩ := infra_11_12_finite_hull K S W hpack Gd hD hls0 T hTe hT
  obtain ⟨T3, hE3, hT3, hbd⟩ := infra_11_12_finite_bound K S W hpack Gd hD hls0 T2
    (EligibleSubclass.trans hE2 hTe) hT2 (hfresh.mono hE2.1)
  refine ⟨T3, EligibleSubclass.trans hE3 hE2, hT3, ?_⟩
  intro μ hμ X Y sf hsf f hfa ι d hd
  obtain ⟨U, sg, hsg, sh, hsh, g, h, extra, hsub, dU, hdU, hdom⟩ :=
    hhull μ (hE3.1 hμ) X Y sf hsf f hfa d hd
  haveI : Finite ι := Cardinal.lt_aleph0_iff_finite.mp hd
  exact ⟨U, sg, hsg, sh, hsh, g, h, extra, hsub, fun i => ⟨dU i, hdU i⟩,
    hbd μ hμ X U Y sf hsf sg hsg sh hsh f g h extra hfa hsub
      (fun i => (Gd.F U).occOf (d i).1 (dU i)) hdom⟩

end
end AEC
end

/-! ### From infra_11_12_remaining -/
section
/-!
# Hole tip `infra_11_12_remaining`

Claim 11.12 in `G_L`: the levels of Claim 11.11 (4482 "Refine the levels using Proposition 11.7"),
refined for the finite, bounded and chosen assertions in order (4528, 4536, 4538).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_12_remaining (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass W.eligible T ∧ ∃ hT : Tail W.eligible T,
      FiniteRankCost K S W Gd T hT ∧ BoundedRankCost K S W Gd T hT ∧
        ChosenRankCost K S W Gd T hT := by
  obtain ⟨T1, hE1, hT1, hfresh, -, -⟩ := infra_11_11_remaining K S W hpack Gd hD hls0 hT5
  obtain ⟨T2, hE2, hT2, hfin⟩ := infra_11_12_finite K S W hpack Gd hD hls0 T1 hE1 hT1 hfresh
  have hE2' : EligibleSubclass W.eligible T2 := EligibleSubclass.trans hE2 hE1
  obtain ⟨T3, hE3, hT3, hbd⟩ := infra_11_12_bounded K S W hpack Gd hD hls0 T2 hE2' hT2 hfin
  have hE3' : EligibleSubclass W.eligible T3 := EligibleSubclass.trans hE3 hE2'
  obtain ⟨T4, hE4, hT4, hch⟩ := infra_11_12_chosen K S W hpack Gd hD hls0 T3 hE3' hT3 hbd
  exact ⟨T4, EligibleSubclass.trans hE4 hE3', hT4,
    hfin.mono (fun x hx => hE3.1 (hE4.1 hx)), hbd.mono hE4.1, hch⟩

end
end AEC
end
