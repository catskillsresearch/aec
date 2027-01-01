module

public import AEC.Section10.Infra_10_9_a
public import AEC.Section9.infra_9_3_retained
public import AEC.Section10.Infra_10_10_s0
public import AEC.Section10.ResultsSupport

@[expose] public section
/-! ### From infra_10_9_chain_root -/
section
/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:415-418
- step: We work in the pointed scheme also naming this list, with its fixed joint diagram. Write
  $ C_{n} $ for its n-fold marked iteration with the root prescription r, as in Theorem 9.3.
- note: the distinguished copy of `M₀` in the root of every `C_n` object. It is a fixed name of the
  pointed scheme, so it is a root mark of `C_0`, and the lower-layer marks of `C_{n+1}` carry it
  to the root of every later object (`rootCopyAt`). Permitted arrows preserve marks, so they carry
  the copy (`rootCopyAt_natural`). Comparing occurrences in the top vertex ("top calculus") reads
  the root copy of an object through its upper layer (`top_root_upper`).
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

theorem FaceFamily.sigma_incl_eq {n : ℕ} (F : FaceFamily K n) {s t : Set (Fin n)} (h : s ⊆ t)
    (hst : s = t) (x : (F.obj s).carrier) :
    (⟨s, x⟩ : Σ s : Set (Fin n), (F.obj s).carrier) = ⟨t, F.incl h x⟩ := by
  subst hst
  rw [F.incl_refl]
  rfl

theorem FaceFamily.incl_bijective_of_eq {n : ℕ} (F : FaceFamily K n) {s t : Set (Fin n)}
    (h : s ⊆ t) (hst : s = t) : Function.Bijective (F.incl h) := by
  subst hst
  rw [F.incl_refl]
  exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

/-- A bijective strong map of pointed models reflects P-points. -/
theorem inPointSet_reflect (D : MinimalTypeData K) {M N : Model K.τ} (hN : K.Mem N)
    (g : Language.Embedding K.τ M.carrier N.carrier) (hbij : Function.Bijective g)
    {c : Language.Embedding K.τ D.M0.carrier M.carrier}
    {c' : Language.Embedding K.τ D.M0.carrier N.carrier} (hc : g.comp c = c')
    {y : N.carrier} (hy : InPointSet D N c' y) : ∃ x, g x = y ∧ InPointSet D M c x := by
  let e := embeddingEquivOfSurjective g hbij.2
  obtain ⟨x, rfl⟩ := hbij.2 y
  refine ⟨x, rfl, ?_⟩
  have hx : e.symm (g x) = x := e.symm_apply_apply x
  rw [← hx]
  refine inPointSet_map D e.symm.toEmbedding (strong_of_equiv K e.symm hN) ?_ hy
  ext a
  rw [← hc]
  exact e.symm_apply_apply (c a)

/-- The index-tracking form of the freshness transfer: a tuple of the same Galois type as a tuple
whose `k`-th entry is new has a new `k`-th entry. -/
theorem fresh_index_of_sameType {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {t q : GaloisTypeRep K S W hμ X} {ι : Type u}
    {e : t.idx ≃ ι} {d : q.idx ≃ ι} (h : SameGaloisType t q e d) (k : ι)
    (hq : q.val (d.symm k) ∉ Set.range q.incl.mapOcc) :
    t.val (e.symm k) ∉ Set.range t.incl.mapOcc := by
  obtain ⟨_, _, _, f, g, _, _, hbase, hval⟩ := h
  have he : f.mapOcc (t.val (e.symm k)) = g.mapOcc (q.val (d.symm k)) := hval k
  rintro ⟨x, hx⟩
  apply hq
  refine ⟨x, mapOcc_injective g ?_⟩
  rw [← he, ← hx]
  exact congrArg (Sigma.mk x.1) (DFunLike.congr_fun (hbase x.1) x.2).symm

namespace CubeScheme

variable {n : ℕ} {Dc : CubeScheme K (n + 1)} {C : CubeScheme K n}

theorem Layer.lower_root (L : Layer Dc C false) : (L.vmap ⟨∅⟩).down = ∅ := by
  rw [L.face]
  simp [layerFace]

theorem Layer.upper_root (L : Layer Dc C true) : (L.vmap ⟨∅⟩).down = {Fin.last n} := by
  rw [L.face]
  simp [layerFace]

theorem Layer.upper_top (L : Layer Dc C true) : (L.vmap ⟨Set.univ⟩).down = Set.univ := by
  rw [L.face]
  ext i
  induction i using Fin.lastCases <;> simp [layerFace]

/-- **Top calculus for a layer.** The top image of a layer occurrence, read in the successor
object, is its top image in the layer carried by the comparison isomorphism at the top. -/
theorem Layer.top_pullOcc {upper : Bool} (L : Layer Dc C upper) {μ : Cardinal.{u}}
    {hμ : μ ∈ Dc.W.eligible} (A : Dc.W.Object μ hμ)
    (o : Occurrence K (cubeShape.{u} n) (C.W.asSystem (L.levels hμ) (L.obj A))) :
    (Dc.faces hμ A).top (occOf (L.pullOcc A o)) =
      (Dc.faces hμ A).incl (Set.subset_univ _)
        ((L.iso A ⟨Set.univ⟩).symm ((C.faces _ (L.obj A)).top (occOf o))) := by
  obtain ⟨⟨v⟩, m⟩ := o
  have he := L.edge A (Set.subset_univ v) ((L.iso A ⟨v⟩).symm m)
  rw [Language.Equiv.apply_symm_apply] at he
  change (Dc.faces hμ A).incl _ ((L.iso A ⟨v⟩).symm m) =
    (Dc.faces hμ A).incl _ ((L.iso A ⟨Set.univ⟩).symm ((C.faces _ (L.obj A)).incl _ m))
  have h3 : ∀ y, L.iso A ⟨Set.univ⟩ y = (C.faces _ (L.obj A)).incl (Set.subset_univ v) m →
      (L.iso A ⟨Set.univ⟩).symm ((C.faces _ (L.obj A)).incl (Set.subset_univ v) m) = y := by
    intro y hy
    rw [← hy]
    exact (L.iso A ⟨Set.univ⟩).symm_apply_apply y
  rw [h3 _ he]
  exact (FaceFamily.incl_apply_trans _ _ _ _).symm

/-- **Top calculus for the vertical edge.** A lower-layer occurrence and its image under the
vertical inclusion have the same top image. -/
theorem AxisMark.top_pullOcc {L : Layer Dc C false} {U : Layer Dc C true}
    {p : StationaryPrescription K _ C.W} {μ : Cardinal.{u}} {hμ : μ ∈ Dc.W.eligible}
    {A : Dc.W.Object μ hμ} (m : AxisMark L U p A)
    (o : Occurrence K (cubeShape.{u} n) (C.W.asSystem (L.levels hμ) (L.obj A))) :
    (Dc.faces hμ A).top (occOf (L.pullOcc A o)) =
      (Dc.faces hμ A).top (occOf (U.pullOcc A (m.incl.mapOcc o))) := by
  obtain ⟨⟨v⟩, x⟩ := o
  have hv := m.vertical v ((L.iso A ⟨v⟩).symm x)
  rw [Language.Equiv.apply_symm_apply] at hv
  change (Dc.faces hμ A).top ⟨_, (L.iso A ⟨v⟩).symm x⟩ =
    (Dc.faces hμ A).top ⟨_, (U.iso A ⟨v⟩).symm (m.incl.onVertex ⟨v⟩ x)⟩
  have h3 : ∀ y, U.iso A ⟨v⟩ y = m.incl.onVertex ⟨v⟩ x →
      (U.iso A ⟨v⟩).symm (m.incl.onVertex ⟨v⟩ x) = y := by
    intro y hy
    rw [← hy]
    exact (U.iso A ⟨v⟩).symm_apply_apply y
  rw [h3 _ hv]
  exact (FaceFamily.top_incl _ _ _).symm

end CubeScheme

namespace NamedChainAt

variable [CategoricalInUnboundedlyMany K] {D : MinimalTypeData K} {lam : Cardinal.{u}}
  (N : NamedChainAt K D lam)

/-- **The distinguished copy of `M₀` in the root of a `C_n` object.** In `C_0` it is the named
copy; in `C_{n+1}` it is the copy of the lower layer, read at the root. -/
def rootCopyAt : ∀ (n : ℕ) {μ : Cardinal.{u}} {hμ : μ ∈ (N.ch.C n).W.eligible}
    (X : (N.ch.C n).W.Object μ hμ),
    Language.Embedding K.τ D.M0.carrier (((N.ch.C n).faces hμ X).obj ∅).carrier
  | 0, _, _, X => N.copy X
  | n + 1, _, hμ, A =>
    (((N.ch.C (n + 1)).faces hμ A).incl (N.ch.step n).lower.lower_root.subset).comp
      (((N.ch.step n).lower.iso A ⟨∅⟩).symm.toEmbedding.comp
        (rootCopyAt n ((N.ch.step n).lower.obj A)))

theorem rootCopyAt_strong : ∀ (n : ℕ) {μ : Cardinal.{u}} {hμ : μ ∈ (N.ch.C n).W.eligible}
    (X : (N.ch.C n).W.Object μ hμ), K.Strong (N.rootCopyAt n X)
  | 0, _, _, X => N.copy_strong X
  | n + 1, _, hμ, A =>
    K.strong_trans _ _
      (K.strong_trans _ _ (rootCopyAt_strong n _)
        (strong_of_equiv K _ (((N.ch.C n).faces _ ((N.ch.step n).lower.obj A)).inK ∅)))
      (((N.ch.C (n + 1)).faces hμ A).incl_strong _)

theorem rootCopyAt_delta : ∀ (n : ℕ) {μ : Cardinal.{u}} {hμ : μ ∈ (N.ch.C n).W.eligible}
    (X : (N.ch.C n).W.Object μ hμ),
    D.Delta (((N.ch.C n).faces hμ X).obj ∅) (N.rootCopyAt n X)
  | 0, _, _, X => N.copy_delta X
  | n + 1, _, hμ, A => by
    have h := D.Delta_strong _ _ _
      ((((N.ch.C (n + 1)).faces hμ A).incl (N.ch.step n).lower.lower_root.subset).comp
        ((N.ch.step n).lower.iso A ⟨∅⟩).symm.toEmbedding)
      (((N.ch.C n).faces _ ((N.ch.step n).lower.obj A)).inK ∅)
      (((N.ch.C (n + 1)).faces hμ A).inK ∅)
      (K.strong_trans _ _
        (strong_of_equiv K _ (((N.ch.C n).faces _ ((N.ch.step n).lower.obj A)).inK ∅))
        (((N.ch.C (n + 1)).faces hμ A).incl_strong _))
      (rootCopyAt_delta n ((N.ch.step n).lower.obj A))
    exact h

/-- The copy of `M₀` consists of root marks of kind `nameKind`. -/
theorem rootCopyAt_mark : ∀ (n : ℕ) {μ : Cardinal.{u}} {hμ : μ ∈ (N.ch.C n).W.eligible}
    (X : (N.ch.C n).W.Object μ hμ) (a : D.M0.carrier),
    ∃ i, N.ch.kind n X i = Sum.inl (N.nameLabel a) ∧
      (N.ch.C n).markData.dat X i = ⟨⟨∅⟩, N.rootCopyAt n X a⟩
  | 0, _, _, X, a => by
    obtain ⟨i, hl, hd⟩ := N.copy_mark X a
    exact ⟨i, by rw [CubeChain.kind_zero, hl], hd⟩
  | n + 1, _, hμ, A, a => by
    obtain ⟨i, hk, hd⟩ := rootCopyAt_mark n ((N.ch.step n).lower.obj A) a
    refine ⟨((N.ch.step n).markIdx A).symm (.inl i), by rw [CubeChain.kind_lower, hk], ?_⟩
    rw [((N.ch.step n).mark_lower A i).1, hd]
    apply CubeScheme.occOf_injective
    exact FaceFamily.sigma_incl_eq ((N.ch.C (n + 1)).faces hμ A) _
      (N.ch.step n).lower.lower_root _

/-- A root mark of kind `nameKind a` is the copy of `a`. -/
theorem dat_root_eq {n : ℕ} {μ : Cardinal.{u}} {hμ : μ ∈ (N.ch.C n).W.eligible}
    (X : (N.ch.C n).W.Object μ hμ) (i : (N.ch.C n).markData.idx X) (a : D.M0.carrier)
    (hk : N.ch.kind n X i = Sum.inl (N.nameLabel a))
    (hv : ((N.ch.C n).markData.dat X i).1 = ⟨∅⟩) :
    (N.ch.C n).markData.dat X i = ⟨⟨∅⟩, N.rootCopyAt n X a⟩ := by
  obtain ⟨j, hkj, hdj⟩ := N.rootCopyAt_mark n X a
  have hij : i = j := CubeChain.mark_ext X i j (by rw [hv, hdj]) (hk.trans hkj.symm)
  subst hij
  exact hdj

/-- **Permitted arrows carry the copy of `M₀`.** -/
theorem rootCopyAt_natural {n : ℕ} {μ ν : Cardinal.{u}} {hμ : μ ∈ (N.ch.C n).W.eligible}
    {hν : ν ∈ (N.ch.C n).W.eligible} (X : (N.ch.C n).W.Object μ hμ)
    (Y : (N.ch.C n).W.Object ν hν)
    (f : SystemArrow K (cubeShape.{u} n) ((N.ch.C n).W.asSystem hμ X)
      ((N.ch.C n).W.asSystem hν Y))
    (hf : (N.ch.C n).W.permitted (X := X) (Y := Y) f) (a : D.M0.carrier) :
    f.onVertex ⟨∅⟩ (N.rootCopyAt n X a) = N.rootCopyAt n Y a := by
  obtain ⟨-, σ, hσ⟩ := ((N.ch.marked n).arrows X Y f).1 hf
  obtain ⟨i, hk, hd⟩ := N.rootCopyAt_mark n X a
  have hY := N.dat_root_eq Y (σ i) a
    ((CubeChain.kind_eq_of_lab n Y X _ _ (hσ i).1).trans hk)
    (by rw [← (hσ i).2, hd]; rfl)
  have h := (hσ i).2
  rw [hd, hY] at h
  exact eq_of_heq (Sigma.mk.inj_iff.1 h).2

/-- The root copy of a successor object, read in the top through its upper layer. -/
theorem top_root_pull (n : ℕ) {μ : Cardinal.{u}} {hμ : μ ∈ (N.ch.C (n + 1)).W.eligible}
    (A : (N.ch.C (n + 1)).W.Object μ hμ) (a : D.M0.carrier) :
    ((N.ch.C (n + 1)).faces hμ A).top ⟨∅, N.rootCopyAt (n + 1) A a⟩ =
      ((N.ch.C (n + 1)).faces hμ A).top (CubeScheme.occOf ((N.ch.step n).upper.pullOcc A
        ⟨⟨∅⟩, N.rootCopyAt n ((N.ch.step n).upper.obj A) a⟩)) := by
  have h1 : ((N.ch.C (n + 1)).faces hμ A).top ⟨∅, N.rootCopyAt (n + 1) A a⟩ =
      ((N.ch.C (n + 1)).faces hμ A).top (CubeScheme.occOf ((N.ch.step n).lower.pullOcc A
        ⟨⟨∅⟩, N.rootCopyAt n ((N.ch.step n).lower.obj A) a⟩)) :=
    FaceFamily.top_incl _ _ _
  rw [h1, ((N.ch.step n).axis A).top_pullOcc]
  have h2 : ((N.ch.step n).axis A).incl.mapOcc
      ⟨⟨∅⟩, N.rootCopyAt n ((N.ch.step n).lower.obj A) a⟩ =
      ⟨⟨∅⟩, N.rootCopyAt n ((N.ch.step n).upper.obj A) a⟩ :=
    congrArg (Sigma.mk _) (N.rootCopyAt_natural _ _ _ ((N.ch.step n).axis A).permitted a)
  rw [h2]

theorem top_root_upper (n : ℕ) {μ : Cardinal.{u}} {hμ : μ ∈ (N.ch.C (n + 1)).W.eligible}
    (A : (N.ch.C (n + 1)).W.Object μ hμ) (a : D.M0.carrier) :
    ((N.ch.C (n + 1)).faces hμ A).top ⟨∅, N.rootCopyAt (n + 1) A a⟩ =
      ((N.ch.C (n + 1)).faces hμ A).incl (Set.subset_univ _)
        (((N.ch.step n).upper.iso A ⟨Set.univ⟩).symm
          (((N.ch.C n).faces _ ((N.ch.step n).upper.obj A)).top
            ⟨∅, N.rootCopyAt n ((N.ch.step n).upper.obj A) a⟩)) := by
  rw [N.top_root_pull n A a, (N.ch.step n).upper.top_pullOcc]
  rfl

end NamedChainAt

end
end AEC
end

/-! ### From infra_10_9_chain_axis -/
section
/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:510-516
- step: Hence $ x ∈ A $ and $ x′ = x. $ This contradicts the fact that the two marks are distinct.
  Indeed, in $ C_{2} $ the new mark lies in the root of its upper one-axis layer, whereas the old
  mark is the nonalgebraic mark of that layer and is outside its root.
- note: the axis marks of `C_1` and `C_2` (`axis_mark`, `axis_distinct`). The kind `axisKind` is
  the nonalgebraic component `axisIdx` of the prescription. In a `C_2` object the old mark (vertex
  `{0}`) is a lower mark, so it is the axis mark of the lower one-axis layer, carried by the
  vertical inclusion to the axis mark of the upper one-axis layer (`axis_old_mark`). That mark is
  outside the root of the upper layer (`axis_fresh_top`), whereas the new mark (vertex `{1}`) lies
  in it.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

theorem FaceFamily.exists_top_eq {n : ℕ} (F : FaceFamily K n) (o : Σ s : Set (Fin n), (F.obj s).carrier)
    {t : Set (Fin n)} (h : o.1 = t) : ∃ x : (F.obj t).carrier, F.top o = F.top ⟨t, x⟩ := by
  obtain ⟨s, x⟩ := o
  dsimp only at h
  subst h
  exact ⟨x, rfl⟩

namespace NamedChainAt

variable [CategoricalInUnboundedlyMany K] {D : MinimalTypeData K} {lam : Cardinal.{u}}
  (N : NamedChainAt K D lam)

/-- The kind of the nonalgebraic component of an axis mark. -/
abbrev axisKind : N.ch.Kind := Sum.inr ⟨N.axisIdx.val⟩

/-- **A one-axis object has the axis mark at its top vertex.** -/
theorem axis_mark (X : N.Obj 1) :
    ∃ i : N.idx X, N.kind X i = N.axisKind ∧ (N.occ X i).1 = Set.univ := by
  refine ⟨((N.ch.step 0).markIdx X).symm (.inr (.inr
    (((N.ch.p 0).arity _ ((N.ch.step 0).lower.obj X)).symm N.axisIdx))), ?_, ?_⟩
  · show N.ch.kind 1 X _ = _
    rw [CubeChain.kind_axis, Equiv.apply_symm_apply]
  · show ((N.ch.C 1).markData.dat X _).1.down = _
    rw [CubeChain.dat_axis, (N.ch.step 0).upper.upper_root]
    exact Set.eq_univ_of_forall fun i =>
      Set.mem_singleton_iff.2 (Fin.ext (Nat.lt_one_iff.1 i.isLt))

variable {N}

/-- A mark of a `C_1` object whose kind is a component is an axis mark of that component. -/
theorem axis_of_kind {μ : Cardinal.{u}} {hμ : μ ∈ (N.ch.C 1).W.eligible}
    (Z : (N.ch.C 1).W.Object μ hμ) (i : (N.ch.C 1).markData.idx Z) {k : ℕ}
    (h : N.ch.kind 1 Z i = Sum.inr ⟨k⟩) :
    ∃ j, i = ((N.ch.step 0).markIdx Z).symm (.inr (.inr j)) ∧
      ((N.ch.p 0).arity _ ((N.ch.step 0).lower.obj Z) j).val = k := by
  obtain ⟨a, rfl⟩ := ((N.ch.step 0).markIdx Z).symm.surjective i
  rcases a with a | a | j
  · rw [CubeChain.kind_lower, CubeChain.kind_zero] at h
    exact (Sum.inl_ne_inr h).elim
  · rw [CubeChain.kind_upper, CubeChain.kind_zero] at h
    exact (Sum.inl_ne_inr h).elim
  · rw [CubeChain.kind_axis] at h
    injection h with h
    injection h with h
    exact ⟨j, rfl, h⟩

/-- **The nonalgebraic mark of a one-axis object is outside its root** (in the top). -/
theorem axis_fresh_top (Z : N.Obj 1)
    (j : ((N.ch.p 0).assign _ ((N.ch.step 0).lower.obj Z)).idx)
    (harity : (N.ch.p 0).arity _ ((N.ch.step 0).lower.obj Z) j = N.axisIdx)
    (x : ((N.faces Z).obj ∅).carrier) :
    (N.faces Z).top (N.occ Z (((N.ch.step 0).markIdx Z).symm (.inr (.inr j)))) ≠
      (N.faces Z).top ⟨∅, x⟩ := by
  intro heq
  have hfresh := fresh_index_of_sameType ((N.ch.step 0).axis Z).realizes j
    (N.fresh ((N.ch.step 0).lower.obj Z) j harity)
  change ((N.ch.step 0).axis Z).mark j ∉ Set.range ((N.ch.step 0).axis Z).incl.mapOcc at hfresh
  obtain ⟨x0, hx0⟩ := FaceFamily.exists_top_eq (N.faces Z) ⟨∅, x⟩
    (N.ch.step 0).lower.lower_root.symm
  have hy : (N.faces Z).top (CubeScheme.occOf ((N.ch.step 0).lower.pullOcc Z
      ⟨⟨∅⟩, (N.ch.step 0).lower.iso Z ⟨∅⟩ x0⟩)) =
      (N.faces Z).top ⟨_, x0⟩ :=
    congrArg ((N.faces Z).incl (Set.subset_univ _))
      (((N.ch.step 0).lower.iso Z ⟨∅⟩).symm_apply_apply x0)
  rw [hx0, ← hy, ((N.ch.step 0).axis Z).top_pullOcc] at heq
  change (N.faces Z).top (CubeScheme.occOf
    ((N.ch.C 1).markData.dat Z (((N.ch.step 0).markIdx Z).symm (.inr (.inr j))))) = _ at heq
  rw [((N.ch.step 0).mark_axis Z j).1] at heq
  generalize ((N.ch.step 0).axis Z).mark j = o at heq hfresh
  obtain ⟨⟨v⟩, m⟩ := o
  obtain rfl : v = ∅ := Set.ext fun i => i.elim0
  apply hfresh
  refine ⟨⟨⟨∅⟩, (N.ch.step 0).lower.iso Z ⟨∅⟩ x0⟩, ?_⟩
  have h2 := ((N.ch.step 0).upper.iso Z ⟨∅⟩).symm.injective
    ((N.faces Z).incl_injective _ heq)
  exact congrArg (Sigma.mk _) h2.symm

/-- **The old mark of a two-axis object, read in its upper one-axis layer.** A lower mark of kind
`axisKind` is the nonalgebraic mark of the lower layer; the vertical inclusion carries it to the
nonalgebraic mark of the upper layer. -/
theorem axis_old_mark (X : N.Obj 2) (i : (N.ch.C 1).markData.idx ((N.ch.step 1).lower.obj X))
    (hi : N.ch.kind 1 ((N.ch.step 1).lower.obj X) i = N.axisKind) :
    ∃ j, (N.ch.p 0).arity _ ((N.ch.step 0).lower.obj ((N.ch.step 1).upper.obj X)) j = N.axisIdx ∧
      (N.faces X).top (N.occ X (((N.ch.step 1).markIdx X).symm (.inl i))) =
        (N.faces X).incl (Set.subset_univ _) (((N.ch.step 1).upper.iso X ⟨Set.univ⟩).symm
          ((N.faces ((N.ch.step 1).upper.obj X)).top
            (N.occ ((N.ch.step 1).upper.obj X)
              (((N.ch.step 0).markIdx ((N.ch.step 1).upper.obj X)).symm (.inr (.inr j)))))) := by
  obtain ⟨-, σ, hσ⟩ := ((N.ch.marked 1).arrows _ _ ((N.ch.step 1).axis X).incl).1
    ((N.ch.step 1).axis X).permitted
  have hk : N.ch.kind 1 ((N.ch.step 1).upper.obj X) (σ i) = Sum.inr ⟨N.axisIdx.val⟩ :=
    (CubeChain.kind_eq_of_lab 1 _ _ _ _ (hσ i).1).trans hi
  obtain ⟨j, hj, harity⟩ := axis_of_kind _ (σ i) hk
  refine ⟨j, Fin.ext harity, ?_⟩
  change (N.faces X).top (CubeScheme.occOf ((N.ch.C 2).markData.dat X _)) = _
  rw [((N.ch.step 1).mark_lower X i).1, ((N.ch.step 1).axis X).top_pullOcc, (hσ i).2, ← hj,
    (N.ch.step 1).upper.top_pullOcc]

/-- **In a two-axis object the axis marks of axes `0` and `1` differ in the top.** -/
theorem axis_distinct (X : N.Obj 2) (i j : N.idx X) (hi : N.kind X i = N.axisKind)
    (_hj : N.kind X j = N.axisKind) (hiv : (N.occ X i).1 = {0}) (hjv : (N.occ X j).1 = {1}) :
    (N.faces X).top (N.occ X i) ≠ (N.faces X).top (N.occ X j) := by
  obtain ⟨a, rfl⟩ := ((N.ch.step 1).markIdx X).symm.surjective i
  rcases a with i' | i' | j'
  · obtain ⟨k, hk, htop⟩ := axis_old_mark X i' (by rw [← CubeChain.kind_lower]; exact hi)
    have hroot : ((N.ch.step 1).upper.vmap ⟨∅⟩).down = {1} := (N.ch.step 1).upper.upper_root
    obtain ⟨x, hx⟩ := FaceFamily.exists_top_eq (N.faces X) (N.occ X j) (hjv.trans hroot.symm)
    have hy : (N.faces X).top (CubeScheme.occOf ((N.ch.step 1).upper.pullOcc X
        ⟨⟨∅⟩, (N.ch.step 1).upper.iso X ⟨∅⟩ x⟩)) = (N.faces X).top ⟨_, x⟩ :=
      congrArg ((N.faces X).incl (Set.subset_univ _))
        (((N.ch.step 1).upper.iso X ⟨∅⟩).symm_apply_apply x)
    rw [htop, hx, ← hy, (N.ch.step 1).upper.top_pullOcc]
    intro heq
    exact axis_fresh_top _ k hk _
      (((N.ch.step 1).upper.iso X ⟨Set.univ⟩).symm.injective ((N.faces X).incl_injective _ heq))
  · exfalso
    change ((N.ch.C 2).markData.dat X _).1.down = _ at hiv
    rw [CubeChain.dat_upper, show ((N.ch.C 1).markData.dat ((N.ch.step 1).upper.obj X) i').1 =
      ⟨((N.ch.C 1).markData.dat ((N.ch.step 1).upper.obj X) i').1.down⟩ from rfl,
      (N.ch.step 1).upper.face] at hiv
    have hmem : Fin.last 1 ∈ CubeScheme.layerFace true
        ((N.ch.C 1).markData.dat ((N.ch.step 1).upper.obj X) i').1.down :=
      Set.mem_insert _ _
    rw [hiv] at hmem
    exact absurd (hmem : (Fin.last 1 : Fin 2) = 0) (by decide)
  · exfalso
    change ((N.ch.C 2).markData.dat X _).1.down = _ at hiv
    rw [CubeChain.dat_axis, (N.ch.step 1).upper.upper_root] at hiv
    have hmem : Fin.last 1 ∈ ({Fin.last 1} : Set (Fin 2)) := rfl
    rw [hiv] at hmem
    exact absurd (hmem : (Fin.last 1 : Fin 2) = 0) (by decide)

end NamedChainAt

end
end AEC
end

/-! ### From infra_10_9_chain_points -/
section
/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:510-516
- step: By induction on n, using the projections of Theorem 9.3 and downward absoluteness of P, the
  P-points in the top of every $ C_{n} $ object are precisely those in its root.
- note: the induction (`points`). The top of a `C_{n+1}` object `A` is the top of its upper layer,
  so a P-point of `A` lies in the root of the upper layer (induction hypothesis), i.e. in the
  last-axis face of `A`. That face is the top of the one-axis object retaining the last axis
  (Theorem 9.3, `infra_9_3_retained_objects`). The point is a P-point there by downward
  absoluteness (`infra_10_10_inPoint_down`), hence in its root by the one-step claim
  (`points_one`), which is the root of `A`.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

namespace NamedChainAt

variable [CategoricalInUnboundedlyMany K] {D : MinimalTypeData K} {lam : Cardinal.{u}}
  (N : NamedChainAt K D lam)

/-- The copy of `M₀`, read in the top vertex. -/
abbrev topCopy {n : ℕ} (X : N.Obj n) :
    Language.Embedding K.τ D.M0.carrier ((N.faces X).obj Set.univ).carrier :=
  ((N.faces X).incl (Set.empty_subset _)).comp (N.rootCopyAt n X)

theorem topCopy_strong {n : ℕ} (X : N.Obj n) : K.Strong (N.topCopy X) :=
  K.strong_trans _ _ (N.rootCopyAt_strong n X) ((N.faces X).incl_strong _)

theorem topCopy_delta {n : ℕ} (X : N.Obj n) :
    D.Delta ((N.faces X).obj Set.univ) (N.topCopy X) :=
  D.Delta_strong _ _ _ _ ((N.faces X).inK ∅) ((N.faces X).inK Set.univ)
    ((N.faces X).incl_strong _) (N.rootCopyAt_delta n X)

/-- The top of a `C_n` object at `λ` with its copy of `M₀`. -/
abbrev topPointed {n : ℕ} (X : N.Obj n) : PointedModel K D :=
  ⟨(N.faces X).obj Set.univ, N.topCopy X, N.topCopy_strong X, N.topCopy_delta X⟩

/-- **One axis.** The top of a one-axis object is the root of its upper layer, the target of a
one-step all-dominated increment; it has no new P-points. -/
theorem points_one (Y : N.Obj 1) (y : ((N.faces Y).obj Set.univ).carrier)
    (hy : InPointSet D ((N.faces Y).obj Set.univ) (N.topCopy Y) y) :
    ∃ z, (N.faces Y).incl (Set.empty_subset _) z = y := by
  have hroot : ((N.ch.step 0).upper.vmap ⟨∅⟩).down = Set.univ := by
    rw [(N.ch.step 0).upper.upper_root]
    exact Set.eq_univ_of_forall fun i => Set.mem_singleton_iff.2 (Fin.ext (Nat.lt_one_iff.1 i.isLt))
  let Ψ := ((N.faces Y).incl (Set.subset_univ ((N.ch.step 0).upper.vmap ⟨∅⟩).down)).comp
    ((N.ch.step 0).upper.iso Y ⟨∅⟩).symm.toEmbedding
  have hΨ : Function.Bijective Ψ :=
    (FaceFamily.incl_bijective_of_eq _ _ hroot).comp (Language.Equiv.bijective _)
  have hc : Ψ.comp (N.copy ((N.ch.step 0).upper.obj Y)) = N.topCopy Y :=
    Language.Embedding.ext fun a => (N.top_root_pull 0 Y a).symm
  obtain ⟨x, rfl, hx⟩ := inPointSet_reflect D ((N.faces Y).inK Set.univ) Ψ hΨ hc hy
  obtain ⟨z, rfl⟩ := N.one_step ((N.ch.step 0).axis Y).pair rfl x hx
  refine ⟨(N.faces Y).incl (N.ch.step 0).lower.lower_root.subset
    (((N.ch.step 0).lower.iso Y ⟨∅⟩).symm z), ?_⟩
  exact (FaceFamily.top_incl _ _ _).trans (((N.ch.step 0).axis Y).top_pullOcc ⟨⟨∅⟩, z⟩)

/-- **The P-points in the top of every `C_n` object are those in its root.** -/
theorem points (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) :
    ∀ (n : ℕ) (X : N.Obj n) (y : ((N.faces X).obj Set.univ).carrier),
      InPointSet D ((N.faces X).obj Set.univ) (N.topCopy X) y →
      ∃ z, (N.faces X).incl (Set.empty_subset _) z = y
  | 0, X, y, _ =>
    (FaceFamily.incl_bijective_of_eq (N.faces X) (Set.empty_subset _)
      (Set.eq_univ_of_forall fun i => i.elim0)).2 y
  | n + 1, A, y, hy => by
    let Φ := ((N.faces A).incl (Set.subset_univ ((N.ch.step n).upper.vmap ⟨Set.univ⟩).down)).comp
      ((N.ch.step n).upper.iso A ⟨Set.univ⟩).symm.toEmbedding
    have hΦ : Function.Bijective Φ :=
      (FaceFamily.incl_bijective_of_eq _ _ (N.ch.step n).upper.upper_top).comp
        (Language.Equiv.bijective _)
    have hc : Φ.comp (N.topCopy ((N.ch.step n).upper.obj A)) = N.topCopy A :=
      Language.Embedding.ext fun a => (N.top_root_upper n A a).symm
    obtain ⟨x, rfl, hx⟩ := inPointSet_reflect D ((N.faces A).inK Set.univ) Φ hΦ hc hy
    obtain ⟨w, rfl⟩ := points hD hls0 n ((N.ch.step n).upper.obj A) x hx
    have hy1 : Φ ((N.faces ((N.ch.step n).upper.obj A)).incl (Set.empty_subset _) w) =
        (N.faces A).top ⟨((N.ch.step n).upper.vmap ⟨∅⟩).down,
          ((N.ch.step n).upper.iso A ⟨∅⟩).symm w⟩ :=
      ((N.ch.step n).upper.top_pullOcc A ⟨⟨∅⟩, w⟩).symm
    let u : Fin 1 ↪o Fin (n + 1) := OrderEmbedding.ofStrictMono (fun _ => Fin.last n)
      fun a b h => absurd (Subsingleton.elim a b) (ne_of_lt h)
    obtain ⟨hμ', Y, ι, hι1, -⟩ := infra_9_3_retained_objects N.ch u A
    let ψ := ((N.faces A).incl (Set.subset_univ (u '' Set.univ))).comp (ι.on Set.univ)
    have hψ : K.Strong ψ := K.strong_trans _ _ (ι.strong _) ((N.faces A).incl_strong _)
    have hcψ : ψ.comp (N.topCopy Y) = N.topCopy A := by
      refine Language.Embedding.ext fun a => ?_
      obtain ⟨i, hk, hd⟩ := N.rootCopyAt_mark 1 Y a
      obtain ⟨j, hkj, hj⟩ := hι1 i
      rw [hd] at hj
      have hv : ((N.ch.C (n + 1)).markData.dat A j).1 = ⟨∅⟩ :=
        ULift.ext ((congrArg Sigma.fst hj).trans (Set.image_empty u))
      rw [N.dat_root_eq A j a (hkj.trans hk) hv] at hj
      calc ψ (N.topCopy Y a)
          = (N.faces A).incl (Set.subset_univ _)
              (((N.faces A).restrict u).top ⟨∅, ι.on ∅ (N.rootCopyAt 1 Y a)⟩) :=
            (congrArg ((N.faces A).incl (Set.subset_univ _)) (ι.top_on ∅ _)).symm
        _ = (N.faces A).top ⟨u '' ∅, ι.on ∅ (N.rootCopyAt 1 Y a)⟩ :=
            FaceFamily.restrict_top _ _ _ _
        _ = N.topCopy A a := (congrArg (N.faces A).top hj).symm
    have hlast : ((N.ch.step n).upper.vmap ⟨∅⟩).down = u '' Set.univ := by
      rw [(N.ch.step n).upper.upper_root]
      ext i
      constructor
      · rintro rfl
        exact ⟨0, trivial, rfl⟩
      · rintro ⟨_, _, rfl⟩
        rfl
    obtain ⟨v', hv'⟩ := (ι.bij Set.univ).2
      ((N.faces A).incl hlast.subset (((N.ch.step n).upper.iso A ⟨∅⟩).symm w))
    have hyψ : ψ v' = Φ ((N.faces ((N.ch.step n).upper.obj A)).incl (Set.empty_subset _) w) := by
      rw [hy1]
      show (N.faces A).incl _ (ι.on Set.univ v') = _
      rw [hv']
      exact FaceFamily.top_incl _ _ _
    obtain ⟨x', hx'ψ, hx'⟩ := infra_10_10_inPoint_down hD hls0 (A := N.topPointed Y)
      (B := N.topPointed A) ψ hψ hcψ hy ⟨v', hyψ⟩
    obtain ⟨z, rfl⟩ := N.points_one Y x' hx'
    refine ⟨(N.faces A).incl (Set.image_empty u).subset (ι.on ∅ z), ?_⟩
    rw [← hx'ψ]
    calc (N.faces A).incl _ ((N.faces A).incl _ (ι.on ∅ z))
        = (N.faces A).top ⟨u '' ∅, ι.on ∅ z⟩ := FaceFamily.top_incl _ _ _
      _ = (N.faces A).incl (Set.subset_univ _) (((N.faces A).restrict u).top ⟨∅, ι.on ∅ z⟩) :=
          (FaceFamily.restrict_top _ _ _ _).symm
      _ = ψ ((N.faces Y).incl (Set.empty_subset _) z) :=
          congrArg ((N.faces A).incl (Set.subset_univ _)) (ι.top_on ∅ z)

end NamedChainAt

end
end AEC
end

/-! ### From infra_10_9_cube_level_of_chain -/
section
/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:492-494
- step: For each n < ω choose an object $ J_{n} ∈ C_{n}. $ ...
- note: the marked constructions `C_n` at `λ` (`CubeLevel`), read off the named chain
  (`NamedChainAt`). Each field is proved from the chain:
  * `extend`: Theorem 9.8 at `λ` (`NamedChainAt.extend`);
  * `restrict`: Theorem 9.3, retained axes (`infra_9_3_retained_objects`);
  * `rootCopy`: the named copy of `M₀`, carried along the lower layers (`rootCopyAt`);
  * `points`: the induction on `n` (`NamedChainAt.points`);
  * `axis_mark`, `axis_distinct`: the nonalgebraic component (`chain_axis`).
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

namespace NamedChainAt

variable [CategoricalInUnboundedlyMany K] {D : MinimalTypeData K} {lam : Cardinal.{u}}

/-- **The marked constructions at `λ`, read off the named chain (Theorem 10.9).** -/
def toCubeLevel (N : NamedChainAt K D lam) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) :
    CubeLevel K D lam where
  Obj := N.Obj
  faces X := N.faces X
  nonempty n := (N.ch.marked n).nonempty lam (N.mem n)
  card_top := card_top (N := N)
  Kind := N.ch.Kind
  idx X := N.idx X
  occ X i := N.occ X i
  kind X i := N.kind X i
  mark_ext := mark_ext (N := N)
  extend := extend (N := N)
  restrict X u := by
    obtain ⟨_, Y, ι, h1, h2⟩ := infra_9_3_retained_objects N.ch u X
    exact ⟨Y, ι, h1, h2⟩
  nameKind a := Sum.inl (N.nameLabel a)
  rootCopy X := N.rootCopyAt _ X
  rootCopy_strong X := N.rootCopyAt_strong _ X
  rootCopy_delta X := N.rootCopyAt_delta _ X
  rootCopy_mark X a := by
    obtain ⟨i, hk, hd⟩ := N.rootCopyAt_mark _ X a
    exact ⟨i, hk, congrArg CubeScheme.occOf hd⟩
  points X := N.points hD hls0 _ X
  axisKind := N.axisKind
  axis_mark := N.axis_mark
  axis_distinct := axis_distinct (N := N)

end NamedChainAt

end
end AEC
end

/-! ### From infra_10_9_cube_level_exists -/
section
/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:415-418
- step: Choose λ at a common level for all finite marked constructions for these descriptors. ...
  It follows by induction that the P-points in the top of every $ C_{n} $ object are precisely
  those in its root.
- excerpt: Take the set of anchored descriptors from Lemma 10.8. Choose λ at a common level for all
  finite marked constructions for these descriptors, using Theorem 13.5. Require also all the
  relevant single-model and pointed bounds, and $ λ > λ_{0} + $ β. This is a choice uniform in the
  possible descriptor. In particular the choice does not depend on a pair that might later be
  assumed to exist. Suppose toward a contradiction that $ A <_{K} B $ is such a pair, and choose
  $a \in B \setminus A$. Apply Lemma 10.8 to r = tp(a/A) and name its list c. ... Every one-step
  all-dominated increment of this scheme has no new P-points. ... It follows by induction that the
  P-points in the top of every $ C_{n} $ object are precisely those in its root.
- note: the cube part of the proof of Theorem 10.9 (text.md 132–150): the uniform choice of `λ` and
  the marked constructions `C_n` at `λ`, packaged as a `CubeLevel`. Assembly: the named chain
  (`infra_10_9_named_chain`) and the reading of its `CubeLevel` (`NamedChainAt.toCubeLevel`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The marked constructions at a uniform level (Theorem 10.9).** There is `λ > λ₀`, chosen
uniformly before any pair, such that every proper strong pointed pair of size `λ` with unchanged
points yields the marked constructions `C_n` at `λ` (`CubeLevel`). -/
theorem infra_10_9_cube_level_exists (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ lsNumber K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        ¬ Function.Surjective f →
        Nonempty (CubeLevel K D lam) := by
  obtain ⟨lam, h1, h2, h3⟩ := infra_10_9_named_chain K D hD hD0
  exact ⟨lam, h1, h2, fun A B f hf hc hA hB hP hs =>
    let ⟨N⟩ := h3 A B f hf hc hA hB hP hs
    ⟨N.toCubeLevel hD hD0.closedLevel.ls_lt.le⟩⟩

end
end AEC
end

/-! ### From infra_10_9_coherent -/
section
/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:415-418
- step: Choose λ at a common level for all finite marked constructions for these descriptors. ...
  We next construct coherent finite systems.
- excerpt: Take the set of anchored descriptors from Lemma 10.8. Choose λ at a common level for all
  finite marked constructions for these descriptors, using Theorem 13.5. Require also all the
  relevant single-model and pointed bounds, and $ λ > λ_{0} + $ β. This is a choice uniform in the
  possible descriptor. In particular the choice does not depend on a pair that might later be
  assumed to exist. Suppose toward a contradiction that $ A <_{K} B $ is such a pair, and choose
  $a \in B \setminus A$. Apply Lemma 10.8 to r = tp(a/A) and name its list c. ... Every one-step
  all-dominated increment of this scheme has no new P-points. ... It follows by induction that the
  P-points in the top of every $ C_{n} $ object are precisely those in its root. ... We next
  construct coherent finite systems. ... This constructs every $ e_{n,s} $ with the asserted
  commutation.
- note: the cube part of the proof of Theorem 10.9 (text.md 132–154), from the uniform choice of
  `λ` to the coherent finite systems, read at the top vertices (`PointedFaceSystem`). Assembled from
  the marked constructions at `λ` (`infra_10_9_cube_level_exists`) and the construction of the
  coherent systems from them (`infra_10_9_faces`).
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **The coherent finite systems (Theorem 10.9).** There is `λ > λ₀`, chosen uniformly before any
pair, such that every proper strong pointed pair of size `λ` with unchanged points yields coherent
finite marked systems whose top vertices have size at most `λ`. -/
theorem infra_10_9_coherent (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ lsNumber K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        ¬ Function.Surjective f →
        ∃ F : PointedFaceSystem K D, ∀ n, Model.card (F.obj n).M ≤ lam := by
  obtain ⟨lam, hlam, hls, hcube⟩ := infra_10_9_cube_level_exists K D hD hD0
  refine ⟨lam, hlam, hls, fun A B f hf hcopy hA hB hP hns => ?_⟩
  obtain ⟨C⟩ := hcube A B f hf hcopy hA hB hP hns
  exact infra_10_9_faces C

end
end AEC
end

/-! ### From infra_10_9_colimit -/
section
/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:492-494
- step: The colimit of the coherent finite marked systems is a pointed model of size µ whose
  point set is that of its root, of size at most λ.
- excerpt: Take I of cardinality µ > λ, where µ is a sufficiently closed single-model pointed
  level. The ordinary directed colimit in the AEC exists ... Thus the colimit N has size exactly
  µ. Every element of N comes from one finite vertex. Preservation and reflection of P give
  P (N) $ = P (J_{0}), $ |P (N)| ≤ λ.
- note: the main construction of Theorem 10.9 (text.md 132–167). Given a bad pair at `λ`, it
  produces a sufficiently closed level `µ > λ` and a pointed model of size `µ` with at most `λ`
  points: the coherent finite systems (`infra_10_9_coherent`) and their colimit over the finite
  subsets of a set of size `µ` (`infra_10_9_direct_limit`). The last paragraph of the proof (the
  tower, `infra_10_9_tower`, and pointed categoricity, `infra_10_9_compare`) turns this into the
  contradiction.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The colimit (Theorem 10.9, main construction).** There is `λ > λ₀` such that every proper
strong pointed pair of size `λ` with unchanged points yields, at some sufficiently closed level
`µ > λ`, a pointed model of size `µ` whose point set has at most `λ` elements. -/
theorem infra_10_9_colimit (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ lsNumber K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        ¬ Function.Surjective f →
        ∃ μ : Cardinal.{u}, lam < μ ∧ LamClosedLevel K μ ∧
          ∃ N : PointedModel K D, Model.card N.M = μ ∧
            #{x | InPointSet D N.M N.copy x} ≤ lam := by
  obtain ⟨lam, hlam, hls, hsys⟩ := infra_10_9_coherent K D hD hD0
  refine ⟨lam, hlam, hls, ?_⟩
  intro A B f hf hfc hA hB hP hns
  obtain ⟨F, hF⟩ := hsys A B f hf hfc hA hB hP hns
  obtain ⟨μ, hμ, hμc⟩ := exists_lamClosedLevel K (Order.succ lam)
  have hlamμ : lam < μ := Order.succ_le_iff.mp hμ
  have hlam0 : ℵ₀ ≤ lam := hD0.1.le.trans hlam.le
  obtain ⟨N, hN, hNP⟩ := infra_10_9_direct_limit hD hD0.closedLevel.ls_lt.le F hlam0 hF
    μ.ord.ToType (by rw [Cardinal.mk_ord_toType]; exact hlamμ)
  exact ⟨μ, hlamμ, hμc, N, by rw [hN, Cardinal.mk_ord_toType], hNP⟩

end
end AEC
end

/-! ### From infra_10_9_bad_pair -/
section
/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:427-434
- step: There is a sufficiently large cardinal $ λ > λ_{0} $ such that there is no proper strong inclusion $ A <_{K} B $ of pointed models of size λ with P (A) = P (B).
- excerpt: There is a sufficiently large cardinal $ λ > λ_{0} $ such that there is no proper strong inclusion $ A <_{K} B $ of pointed models of size λ with P (A) = P (B).
- note: assembly of the three parts of the proof: the colimit `N` of size µ with at most λ
  points (`infra_10_9_colimit`), the tower over `N` with more than λ points
  (`infra_10_9_tower`), and pointed categoricity at µ identifying the two over `M₀`
  (`infra_10_9_compare`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_10_9_remaining -/
section
/-!
# Theorem 10.9

A bad pair produces two pointed models of equal size whose point-set cardinals disagree, while
any isomorphism over `M₀` preserves that cardinal.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_10_9_assemble`. -/
theorem infra_10_9_remaining (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ lsNumber K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        Function.Surjective f := by
  have infra_10_9_bad_pair (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
      ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ lsNumber K ≤ lam ∧
        ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
          K.Strong f → f.comp A.copy = B.copy →
          Model.card A.M = lam → Model.card B.M = lam →
          (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
          ¬ Function.Surjective f →
          ∃ (N M : PointedModel K D) (e : N.M.carrier ≃[K.τ] M.M.carrier),
            K.Strong e.toEmbedding ∧ e.toEmbedding.comp N.copy = M.copy ∧
            #{x | InPointSet D N.M N.copy x} ≤ lam ∧
            lam < #{x | InPointSet D M.M M.copy x} := by
    obtain ⟨lam, hlam, hls, hcol⟩ := infra_10_9_colimit K D hD hD0
    refine ⟨lam, hlam, hls, ?_⟩
    intro A B f hf hfc hA hB hP hns
    obtain ⟨μ, hlamμ, hμ, N, hN, hNP⟩ := hcol A B f hf hfc hA hB hP hns
    obtain ⟨M, g, hg, hgc, hM, hMP⟩ := infra_10_9_tower K D hD hD0 hlam hμ hlamμ N hN
    obtain ⟨e, he, hec⟩ :=
      infra_10_9_compare K D hμ.mem_eligible (hlam.trans hlamμ) N M hN hM g hg hgc
    exact ⟨N, M, e, he, hec, hNP, hMP⟩
  obtain ⟨lam, hlam, hls, hbad⟩ := infra_10_9_bad_pair K D hD hD0
  refine ⟨lam, hlam, hls, fun A B f hf hcopy hA hB hP => ?_⟩
  by_contra hsurj
  obtain ⟨N, M, e, hS, hcopy', hle, hgt⟩ := hbad A B f hf hcopy hA hB hP hsurj
  have heq := infra_10_9_iso_preserves_points K D N M e hS hcopy'
  exact (not_lt_of_ge (heq ▸ hle)) hgt

end
end AEC
end
