module

public import AEC.Section4.UniformTesting
public import AEC.Section8.MarkedPair
public import AEC.Section8.ReflectGeneral
public import AEC.Section7.Infra_79s_s0_a
public import AEC.Section8.Infra_84_Part1
public import AEC.Section8.Infra_82_s1
public import AEC.Section8.Lemma85SmallPair
public import AEC.Section8.infra_85_core
public import AEC.Section8.MarkedPairScheme
public import AEC.Section8.Lemma82StepsSupport
public import AEC.Section8.Infra_82_s0
public import AEC.Section5.NamedWorkingScheme

@[expose] public section
/-! ### From infra_86_order -/
section
namespace AEC
section

universe u

/-- Lower sets of a well-order are indexed, in order, by their first missing
point, with a top index for the whole order. -/
noncomputable def lowerSetIndex {X : Type u} [LinearOrder X] [WellFoundedLT X]
    (s : LowerSet X) : WithTop X := by
  classical
  by_cases h : s.carrier = Set.univ
  · exact ⊤
  · exact ↑(Classical.choose (s.lower'.eq_univ_or_Iio.resolve_left h) : X)

theorem lowerSetIndex_strictMono {X : Type u} [LinearOrder X] [WellFoundedLT X] :
    StrictMono (lowerSetIndex (X := X)) := by
  classical
  intro s t hst
  have hsub : s.carrier ⊆ t.carrier := le_of_lt hst
  by_cases ht : t.carrier = Set.univ
  · have hs : s.carrier ≠ Set.univ := by
      intro hs
      have : s = t := LowerSet.ext (hs.trans ht.symm)
      exact (ne_of_lt hst) this
    simp only [lowerSetIndex, dite_eq_right hs, dite_eq_left ht, WithTop.coe_lt_top]
  · have hs : s.carrier ≠ Set.univ := by
      intro hs
      apply ht
      exact Set.eq_univ_of_forall (fun x => hsub (hs.symm ▸ Set.mem_univ x))
    let a : X := Classical.choose (s.lower'.eq_univ_or_Iio.resolve_left hs)
    let b : X := Classical.choose (t.lower'.eq_univ_or_Iio.resolve_left ht)
    have ha : s.carrier = Set.Iio a :=
      Classical.choose_spec (s.lower'.eq_univ_or_Iio.resolve_left hs)
    have hb : t.carrier = Set.Iio b :=
      Classical.choose_spec (t.lower'.eq_univ_or_Iio.resolve_left ht)
    have hlt : a < b := by
      by_contra hn
      have hba : b ≤ a := le_of_not_gt hn
      have hts : t.carrier ⊆ s.carrier := by
        rw [ha, hb]
        exact Set.Iio_subset_Iio hba
      have : s = t := LowerSet.ext (Set.Subset.antisymm hsub hts)
      exact (ne_of_lt hst) this
    simpa only [lowerSetIndex, dite_eq_right hs, dite_eq_right ht, WithTop.coe_lt_coe] using hlt

instance lowerSetWellFoundedLT {X : Type u} [LinearOrder X] [WellFoundedLT X] :
    WellFoundedLT (LowerSet X) := by
  exact Subrelation.wf (fun h => lowerSetIndex_strictMono h)
    (InvImage.wf lowerSetIndex wellFounded_lt)

/-- Two well-orders admit a well-ordered amalgam over any common suborder. -/
theorem exists_wellOrder_amalgam {X I J : Type u} [LinearOrder X] [LinearOrder I]
    [LinearOrder J] [WellFoundedLT X] [WellFoundedLT I] [WellFoundedLT J]
    (e : X ↪o I) (f : X ↪o J) :
    ∃ (L : Type u) (_ : LinearOrder L) (_ : WellFoundedLT L)
      (F : I ↪o L) (H : J ↪o L), ∀ x, F (e x) = H (f x) := by
  refine ⟨LowerSet X ×ₗ WithTop (I ⊕ₗ J), inferInstance, inferInstance,
    OrderEmbedding.ofStrictMono (OrderAmalgam.place e Sum.inlₗ)
      (OrderAmalgam.place_strictMono e _ fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h),
    OrderEmbedding.ofStrictMono (OrderAmalgam.place f Sum.inrₗ)
      (OrderAmalgam.place_strictMono f _ fun _ _ h => Sum.Lex.inr_lt_inr_iff.mpr h),
    fun x => ?_⟩
  simp only [OrderEmbedding.coe_ofStrictMono]
  rw [OrderAmalgam.place_apply, OrderAmalgam.place_apply]

end
end AEC
end

/-! ### From infra_86_pair_system -/
section
namespace AEC
section

universe u

open FirstOrder

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}

/-- The two components and inclusion of a marked pair as a doubled system. -/
def MarkedPair.asDoubled (M : MarkedPair K S W P) : SystemObject K S.doubled where
  obj
    | Sum.inl v => (W.asSystem M.hμ M.X).obj v
    | Sum.inr v => (W.asSystem M.hμ M.Y).obj v
  inK
    | Sum.inl v => (W.asSystem M.hμ M.X).inK v
    | Sum.inr v => (W.asSystem M.hμ M.Y).inK v
  edge {i j} h :=
    match i, j, h with
    | Sum.inl i, Sum.inr j, h => by
        have : i = j := h
        subst this
        exact M.incl.onVertex i
    | Sum.inl _, Sum.inl _, h => (W.asSystem M.hμ M.X).edge h
    | Sum.inr _, Sum.inr _, h => (W.asSystem M.hμ M.Y).edge h
    | Sum.inr _, Sum.inl _, h => False.elim h
  edge_strong {i j} h :=
    match i, j, h with
    | Sum.inl i, Sum.inr j, h => by
        have : i = j := h
        subst this
        exact M.incl.onVertex_strong i
    | Sum.inl _, Sum.inl _, h => (W.asSystem M.hμ M.X).edge_strong h
    | Sum.inr _, Sum.inr _, h => (W.asSystem M.hμ M.Y).edge_strong h
    | Sum.inr _, Sum.inl _, h => False.elim h

/-- A marked arrow acts on both copies of the doubled system. -/
def MarkedArrow.asDoubled {M N : MarkedPair K S W P} (f : MarkedArrow K S W P M N) :
    SystemArrow K S.doubled M.asDoubled N.asDoubled where
  onVertex
    | Sum.inl v => f.onX.onVertex v
    | Sum.inr v => f.onY.onVertex v
  onVertex_strong
    | Sum.inl v => f.onX.onVertex_strong v
    | Sum.inr v => f.onY.onVertex_strong v
  comm {i j} h :=
    match i, j, h with
    | Sum.inl i, Sum.inr j, h => by
        have : i = j := h
        subst this
        exact congrArg (fun a => a.onVertex i) f.comm
    | Sum.inl _, Sum.inl _, h => f.onX.comm h
    | Sum.inr _, Sum.inr _, h => f.onY.comm h
    | Sum.inr _, Sum.inl _, h => False.elim h

/-- The lower component of an arrow of doubled systems. -/
def MarkedPair.lowerArrow {M N : MarkedPair K S W P}
    (f : SystemArrow K S.doubled M.asDoubled N.asDoubled) :
    SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X) where
  onVertex v := f.onVertex (Sum.inl v)
  onVertex_strong v := f.onVertex_strong (Sum.inl v)
  comm {i j} h := f.comm (i := Sum.inl i) (j := Sum.inl j) h

/-- The upper component of an arrow of doubled systems. -/
def MarkedPair.upperArrow {M N : MarkedPair K S W P}
    (f : SystemArrow K S.doubled M.asDoubled N.asDoubled) :
    SystemArrow K S (W.asSystem M.hμ M.Y) (W.asSystem N.hμ N.Y) where
  onVertex v := f.onVertex (Sum.inr v)
  onVertex_strong v := f.onVertex_strong (Sum.inr v)
  comm {i j} h := f.comm (i := Sum.inr i) (j := Sum.inr j) h

/-- An arrow of doubled systems is the doubled form of a marked arrow once its
components are permitted and it carries the marks. -/
def MarkedPair.markedArrow {M N : MarkedPair K S W P}
    (f : SystemArrow K S.doubled M.asDoubled N.asDoubled)
    (hX : W.permitted (X := M.X) (Y := N.X) (MarkedPair.lowerArrow f))
    (hY : W.permitted (X := M.Y) (Y := N.Y) (MarkedPair.upperArrow f))
    (σ : M.bIdx ≃ N.bIdx)
    (hmark : ∀ i, (MarkedPair.upperArrow f).mapOcc (M.b i) = N.b (σ i)) :
    MarkedArrow K S W P M N where
  onX := MarkedPair.lowerArrow f
  onY := MarkedPair.upperArrow f
  onX_arrow := hX
  onY_arrow := hY
  comm := by
    apply SystemArrow.ext
    intro v
    ext x
    exact DFunLike.congr_fun (f.comm (i := Sum.inl v) (j := Sum.inr v) rfl) x
  markMap := σ
  preserves_mark := hmark

theorem MarkedPair.markedArrow_asDoubled {M N : MarkedPair K S W P}
    (f : SystemArrow K S.doubled M.asDoubled N.asDoubled)
    (hX : W.permitted (X := M.X) (Y := N.X) (MarkedPair.lowerArrow f))
    (hY : W.permitted (X := M.Y) (Y := N.Y) (MarkedPair.upperArrow f))
    (σ : M.bIdx ≃ N.bIdx)
    (hmark : ∀ i, (MarkedPair.upperArrow f).mapOcc (M.b i) = N.b (σ i)) :
    (MarkedPair.markedArrow f hX hY σ hmark).asDoubled = f := by
  apply SystemArrow.ext
  intro v
  cases v <;> rfl

theorem MarkedArrow.asDoubled_comp {M N Q : MarkedPair K S W P}
    (f : MarkedArrow K S W P M N) (g : MarkedArrow K S W P N Q) :
    (infra_82_markedComp_general f g).asDoubled = SystemArrow.comp f.asDoubled g.asDoubled := by
  apply SystemArrow.ext
  intro v
  cases v <;> rfl

/-- A doubled system arrow is permitted exactly when it comes from a marked arrow. -/
def MarkedPair.doubledPermitted {M N : MarkedPair K S W P}
    (f : SystemArrow K S.doubled M.asDoubled N.asDoubled) : Prop :=
  ∃ a : MarkedArrow K S W P M N, a.asDoubled = f

theorem MarkedPair.doubledPermitted_refl (M : MarkedPair K S W P) :
    MarkedPair.doubledPermitted (SystemArrow.refl M.asDoubled) := by
  let f : MarkedArrow K S W P M M :=
    ⟨SystemArrow.refl _, SystemArrow.refl _, W.structural_iso _ _ _ (W.isStructIso_refl _),
      W.structural_iso _ _ _ (W.isStructIso_refl _), by
        apply SystemArrow.ext
        intro v
        ext x
        rfl, Equiv.refl _, fun _ => rfl⟩
  refine ⟨f, ?_⟩
  apply SystemArrow.ext
  intro v
  cases v <;> rfl

theorem MarkedPair.doubledPermitted_comp {M N Q : MarkedPair K S W P}
    {f : SystemArrow K S.doubled M.asDoubled N.asDoubled}
    {g : SystemArrow K S.doubled N.asDoubled Q.asDoubled}
    (hf : MarkedPair.doubledPermitted f) (hg : MarkedPair.doubledPermitted g) :
    MarkedPair.doubledPermitted (SystemArrow.comp f g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨infra_82_markedComp_general a b, MarkedArrow.asDoubled_comp a b⟩

theorem MarkedPair.doubledPermitted_coherent {M N Q : MarkedPair K S W P}
    (xy : SystemArrow K S.doubled M.asDoubled N.asDoubled)
    (xz : SystemArrow K S.doubled M.asDoubled Q.asDoubled)
    (yz : SystemArrow K S.doubled N.asDoubled Q.asDoubled)
    (hxz : MarkedPair.doubledPermitted xz) (hyz : MarkedPair.doubledPermitted yz)
    (h : ∀ v, (yz.onVertex v).comp (xy.onVertex v) = xz.onVertex v) :
    MarkedPair.doubledPermitted xy := by
  obtain ⟨a, rfl⟩ := hxz
  obtain ⟨b, rfl⟩ := hyz
  have hX : W.permitted (X := M.X) (Y := N.X) (MarkedPair.lowerArrow xy) :=
    W.coherent (MarkedPair.lowerArrow xy) a.onX b.onX a.onX_arrow b.onX_arrow
      (fun v => h (Sum.inl v))
  have hY : W.permitted (X := M.Y) (Y := N.Y) (MarkedPair.upperArrow xy) :=
    W.coherent (MarkedPair.upperArrow xy) a.onY b.onY a.onY_arrow b.onY_arrow
      (fun v => h (Sum.inr v))
  let σ := a.markMap.trans b.markMap.symm
  have hmark : ∀ i, (MarkedPair.upperArrow xy).mapOcc (M.b i) = N.b (σ i) := by
    intro i
    apply b.onY.mapOcc_injective
    have hc : b.onY.mapOcc ((MarkedPair.upperArrow xy).mapOcc (M.b i)) =
        a.onY.mapOcc (M.b i) :=
      SystemArrow.mapOcc_of_comp_eq (MarkedPair.upperArrow xy) a.onY b.onY
        (fun v => h (Sum.inr v)) (M.b i)
    have ha : a.onY.mapOcc (M.b i) = Q.b (a.markMap i) := a.preserves_mark i
    have hb : b.onY.mapOcc (N.b (σ i)) = Q.b (b.markMap (σ i)) :=
      b.preserves_mark (σ i)
    rw [hc, ha, hb]
    simp [σ]
  exact ⟨MarkedPair.markedArrow xy hX hY σ hmark,
    MarkedPair.markedArrow_asDoubled xy hX hY σ hmark⟩

/-- The inverse of a vertexwise bijective marked arrow is again a marked arrow. -/
noncomputable def MarkedArrow.inverse {M N : MarkedPair K S W P}
    (f : MarkedArrow K S W P M N)
    (hX : ∀ v, Function.Bijective (f.onX.onVertex v))
    (hY : ∀ v, Function.Bijective (f.onY.onVertex v)) : MarkedArrow K S W P N M where
  onX := infra_79s_invArrow f.onX hX
  onY := infra_79s_invArrow f.onY hY
  onX_arrow := by
    apply W.coherent _ (SystemArrow.refl _) f.onX
      (W.structural_iso _ _ _ (W.isStructIso_refl _)) f.onX_arrow
    intro v
    ext x
    exact infra_79s_invArrow_right f.onX hX v x
  onY_arrow := by
    apply W.coherent _ (SystemArrow.refl _) f.onY
      (W.structural_iso _ _ _ (W.isStructIso_refl _)) f.onY_arrow
    intro v
    ext x
    exact infra_79s_invArrow_right f.onY hY v x
  comm := by
    apply SystemArrow.ext
    intro v
    ext x
    apply (hY v).injective
    have hc := DFunLike.congr_fun (congrArg (fun a => a.onVertex v) f.comm)
      ((infra_79s_invArrow f.onX hX).onVertex v x)
    change f.onY.onVertex v (M.incl.onVertex v
      ((infra_79s_invArrow f.onX hX).onVertex v x)) =
      N.incl.onVertex v (f.onX.onVertex v ((infra_79s_invArrow f.onX hX).onVertex v x)) at hc
    rw [infra_79s_invArrow_right] at hc
    change f.onY.onVertex v ((infra_79s_invArrow f.onY hY).onVertex v (N.incl.onVertex v x)) =
      f.onY.onVertex v (M.incl.onVertex v ((infra_79s_invArrow f.onX hX).onVertex v x))
    rw [infra_79s_invArrow_right]
    exact hc.symm
  markMap := f.markMap.symm
  preserves_mark i := by
    have h := f.preserves_mark (f.markMap.symm i)
    rw [Equiv.apply_symm_apply] at h
    rw [← h]
    rcases M.b (f.markMap.symm i) with ⟨v, x⟩
    change (⟨v, (infra_79s_invArrow f.onY hY).onVertex v (f.onY.onVertex v x)⟩ :
      Occurrence K S (W.asSystem M.hμ M.Y)) = ⟨v, x⟩
    rw [infra_79s_invArrow_left]

theorem MarkedArrow.inverse_mapOcc_left {M N : MarkedPair K S W P}
    (f : MarkedArrow K S W P M N)
    (hX : ∀ v, Function.Bijective (f.onX.onVertex v))
    (hY : ∀ v, Function.Bijective (f.onY.onVertex v))
    (x : Occurrence K S.doubled M.asDoubled) :
    (f.inverse hX hY).asDoubled.mapOcc (f.asDoubled.mapOcc x) = x := by
  rcases x with ⟨v, x⟩
  cases v with
  | inl v =>
    exact congrArg (Sigma.mk (Sum.inl v)) (infra_79s_invArrow_left f.onX hX v x)
  | inr v =>
    exact congrArg (Sigma.mk (Sum.inr v)) (infra_79s_invArrow_left f.onY hY v x)

/-- Read a doubled occurrence in the upper component; the original vertex tag must
be kept separately when comparing doubled lists. -/
def MarkedPair.toUpper (M : MarkedPair K S W P) :
    Occurrence K S.doubled M.asDoubled → Occurrence K S (W.asSystem M.hμ M.Y)
  | ⟨Sum.inl v, x⟩ => ⟨v, M.incl.onVertex v x⟩
  | ⟨Sum.inr v, x⟩ => ⟨v, x⟩

theorem MarkedArrow.toUpper_map {M N : MarkedPair K S W P} (f : MarkedArrow K S W P M N)
    (x : Occurrence K S.doubled M.asDoubled) :
    N.toUpper (f.asDoubled.mapOcc x) = f.onY.mapOcc (M.toUpper x) := by
  rcases x with ⟨v, x⟩
  cases v with
  | inl v =>
    have h := DFunLike.congr_fun (congrArg (fun a => a.onVertex v) f.comm) x
    change (⟨v, N.incl.onVertex v (f.onX.onVertex v x)⟩ :
      Occurrence K S (W.asSystem N.hμ N.Y)) =
      ⟨v, f.onY.onVertex v (M.incl.onVertex v x)⟩
    exact congrArg (Sigma.mk v) h.symm
  | inr _ => rfl

/-- The upper image together with the original doubled vertex determines an occurrence. -/
theorem MarkedPair.toUpper_injective_on_tag (M : MarkedPair K S W P)
    {x y : Occurrence K S.doubled M.asDoubled}
    (htag : x.1 = y.1) (hupper : M.toUpper x = M.toUpper y) : x = y := by
  rcases x with ⟨v, x⟩
  rcases y with ⟨w, y⟩
  cases htag
  cases v with
  | inl v =>
    have h : M.incl.onVertex v x = M.incl.onVertex v y :=
      eq_of_heq (Sigma.mk.inj_iff.mp hupper).2
    rw [(M.incl.onVertex v).injective h]
  | inr v =>
    have h : x = y := eq_of_heq (Sigma.mk.inj_iff.mp hupper).2
    rw [h]

/-- A doubled orbit retains lower/upper tags while comparing the upper images and marks. -/
def DoubledPairOrbitEq (M N : MarkedPair K S W P) {ι : Type u}
    (xs : ι → Occurrence K S.doubled M.asDoubled)
    (ys : ι → Occurrence K S.doubled N.asDoubled) : Prop :=
  (∀ i, (xs i).1 = (ys i).1) ∧
    ∃ σ : M.bIdx ≃ N.bIdx, PairOrbitEq M N σ (fun i => M.toUpper (xs i))
      (fun i => N.toUpper (ys i))

/-- The doubled orbit is exactly an isomorphism of marked pairs matching the lists. -/
theorem doubledPairOrbitEq_iff_iso (M N : MarkedPair K S W P) {ι : Type u}
    (xs : ι → Occurrence K S.doubled M.asDoubled)
    (ys : ι → Occurrence K S.doubled N.asDoubled) :
    DoubledPairOrbitEq M N xs ys ↔
      ∃ f : MarkedArrow K S W P M N,
        (∀ v, Function.Bijective (f.onX.onVertex v)) ∧
        (∀ v, Function.Bijective (f.onY.onVertex v)) ∧
        ∀ i, f.asDoubled.mapOcc (xs i) = ys i := by
  constructor
  · rintro ⟨htag, σ, f, _, hX, hY, hupper⟩
    refine ⟨f, hX, hY, fun i => N.toUpper_injective_on_tag (htag i) ?_⟩
    rw [f.toUpper_map]
    exact hupper i
  · rintro ⟨f, hX, hY, hmap⟩
    refine ⟨fun i => ?_, f.markMap, f, rfl, hX, hY, fun i => ?_⟩
    · exact congrArg Sigma.fst (hmap i)
    · rw [← f.toUpper_map, hmap i]

theorem DoubledPairOrbitEq.refl (M : MarkedPair K S W P) {ι : Type u}
    (xs : ι → Occurrence K S.doubled M.asDoubled) : DoubledPairOrbitEq M M xs xs := by
  let f : MarkedArrow K S W P M M :=
    ⟨SystemArrow.refl _, SystemArrow.refl _, W.structural_iso _ _ _ (W.isStructIso_refl _),
      W.structural_iso _ _ _ (W.isStructIso_refl _), by
        apply SystemArrow.ext
        intro v
        ext x
        rfl, Equiv.refl _, fun _ => rfl⟩
  apply (doubledPairOrbitEq_iff_iso M M xs xs).mpr
  refine ⟨f, fun _ => Function.bijective_id, fun _ => Function.bijective_id, ?_⟩
  intro i
  rcases xs i with ⟨v, x⟩
  cases v <;> rfl

theorem DoubledPairOrbitEq.symm {M N : MarkedPair K S W P} {ι : Type u}
    {xs : ι → Occurrence K S.doubled M.asDoubled}
    {ys : ι → Occurrence K S.doubled N.asDoubled} (h : DoubledPairOrbitEq M N xs ys) :
    DoubledPairOrbitEq N M ys xs := by
  obtain ⟨f, hX, hY, hmap⟩ := (doubledPairOrbitEq_iff_iso M N xs ys).mp h
  apply (doubledPairOrbitEq_iff_iso N M ys xs).mpr
  refine ⟨f.inverse hX hY, fun v => (infra_79s_vertexEquiv f.onX hX v).symm.bijective,
    fun v => (infra_79s_vertexEquiv f.onY hY v).symm.bijective, ?_⟩
  intro i
  rw [← hmap i]
  rcases xs i with ⟨v, x⟩
  cases v with
  | inl v =>
    change (⟨Sum.inl v, (infra_79s_invArrow f.onX hX).onVertex v (f.onX.onVertex v x)⟩ :
      Occurrence K S.doubled M.asDoubled) = ⟨Sum.inl v, x⟩
    exact congrArg (Sigma.mk (Sum.inl v)) (infra_79s_invArrow_left f.onX hX v x)
  | inr v =>
    change (⟨Sum.inr v, (infra_79s_invArrow f.onY hY).onVertex v (f.onY.onVertex v x)⟩ :
      Occurrence K S.doubled M.asDoubled) = ⟨Sum.inr v, x⟩
    exact congrArg (Sigma.mk (Sum.inr v)) (infra_79s_invArrow_left f.onY hY v x)

theorem DoubledPairOrbitEq.trans {M N Q : MarkedPair K S W P} {ι : Type u}
    {xs : ι → Occurrence K S.doubled M.asDoubled}
    {ys : ι → Occurrence K S.doubled N.asDoubled}
    {zs : ι → Occurrence K S.doubled Q.asDoubled}
    (hxy : DoubledPairOrbitEq M N xs ys) (hyz : DoubledPairOrbitEq N Q ys zs) :
    DoubledPairOrbitEq M Q xs zs := by
  obtain ⟨f, fX, fY, hf⟩ := (doubledPairOrbitEq_iff_iso M N xs ys).mp hxy
  obtain ⟨g, gX, gY, hg⟩ := (doubledPairOrbitEq_iff_iso N Q ys zs).mp hyz
  apply (doubledPairOrbitEq_iff_iso M Q xs zs).mpr
  refine ⟨infra_82_markedComp_general f g, fun v => (gX v).comp (fX v),
    fun v => (gY v).comp (fY v), ?_⟩
  intro i
  rw [MarkedArrow.asDoubled_comp, SystemArrow.mapOcc_comp, hf i, hg i]

theorem DoubledPairOrbitEq.reindex {M N : MarkedPair K S W P} {ι κ : Type u}
    (e : ι ≃ κ) (xs : ι → Occurrence K S.doubled M.asDoubled)
    (ys : ι → Occurrence K S.doubled N.asDoubled) :
    DoubledPairOrbitEq M N xs ys ↔
      DoubledPairOrbitEq M N (fun i => xs (e.symm i)) (fun i => ys (e.symm i)) := by
  simp only [doubledPairOrbitEq_iff_iso]
  constructor
  · rintro ⟨f, hX, hY, h⟩
    exact ⟨f, hX, hY, fun i => h (e.symm i)⟩
  · rintro ⟨f, hX, hY, h⟩
    refine ⟨f, hX, hY, fun i => ?_⟩
    simpa using h (e i)

theorem DoubledPairOrbitEq.restrict {M N : MarkedPair K S W P} {ι κ : Type u}
    (xs : ι → Occurrence K S.doubled M.asDoubled)
    (ys : ι → Occurrence K S.doubled N.asDoubled)
    (xs' : κ → Occurrence K S.doubled M.asDoubled)
    (ys' : κ → Occurrence K S.doubled N.asDoubled)
    (h : DoubledPairOrbitEq M N (Sum.elim xs xs') (Sum.elim ys ys')) :
    DoubledPairOrbitEq M N xs ys ∧ DoubledPairOrbitEq M N xs' ys' := by
  obtain ⟨f, hX, hY, hmap⟩ := (doubledPairOrbitEq_iff_iso M N _ _).mp h
  exact ⟨(doubledPairOrbitEq_iff_iso M N xs ys).mpr ⟨f, hX, hY, fun i => hmap (Sum.inl i)⟩,
    (doubledPairOrbitEq_iff_iso M N xs' ys').mpr ⟨f, hX, hY, fun i => hmap (Sum.inr i)⟩⟩

end
end AEC
end

/-! ### From infra_86_ready -/
section
namespace AEC
section

universe u

open FirstOrder Cardinal

/-- The common levels and comparison properties used to construct the marked scheme.
The template source is retained so its finite support and pair presentations remain aligned. -/
structure Infra86Ready {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    {DD : DistinguishedData W} (source : Infra84TailData W P DD)
    (R T : Set Cardinal.{u}) : Prop where
  subclass : EligibleSubclass R T
  template_levels : T ⊆ source.source.data.T
  orbit_comparison :
    ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
      (f₂ : MarkedArrow K S W P M₂ N₂),
      M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
      ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
        (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
        ∀ σ : M₁.bIdx ≃ M₂.bIdx,
          PairOrbitEq M₁ M₂ σ t₁ t₂ ↔
          PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
            (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i))
  small_cover :
    ∀ {ν : Cardinal.{u}} (hν : ν ∈ W.eligible) (M : MarkedPair K S W P),
      ν ∈ T → M.μ ∈ T → ν ≤ M.μ →
      ∀ (s : Set (Occurrence K S (W.asSystem M.hμ M.X)))
        (t : Set (Occurrence K S (W.asSystem M.hμ M.Y))), #s ≤ ν → #t ≤ ν →
        ∃ (N : MarkedPair K S W P) (m : MarkedArrow K S W P N M),
          N.μ = ν ∧ s ⊆ Set.range m.onX.mapOcc ∧ t ⊆ Set.range m.onY.mapOcc
  unions :
    ∀ μ, μ ∈ T → ∀ (I : Type u) [LinearOrder I] [Nonempty I]
      (C : MarkedChain85 W P μ I), C.HasUnion

/-- Forgetting the particular mark-position equivalence is compatible with mixed
comparison. This is the form needed when structural isomorphisms may permute the mark. -/
theorem Infra86Ready.orbit_comparison_exists
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (M₁ M₂ N₁ N₂ : MarkedPair K S W P)
    (f₁ : MarkedArrow K S W P M₁ N₁) (f₂ : MarkedArrow K S W P M₂ N₂)
    (hM : M₁.μ ∈ T) (hMM : M₁.μ = M₂.μ) (hN : N₁.μ ∈ T)
    (hNN : N₁.μ = N₂.μ) (hMN : M₁.μ < N₁.μ)
    {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
    (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)) (hι : #ι < M₁.μ) :
    (∃ σ : M₁.bIdx ≃ M₂.bIdx, PairOrbitEq M₁ M₂ σ t₁ t₂) ↔
      ∃ τ : N₁.bIdx ≃ N₂.bIdx,
        PairOrbitEq N₁ N₂ τ (fun i => f₁.onY.mapOcc (t₁ i))
          (fun i => f₂.onY.mapOcc (t₂ i)) := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨_, (ready.orbit_comparison M₁ M₂ N₁ N₂ f₁ f₂ hM hMM hN hNN hMN
      t₁ t₂ hι σ).mp hσ⟩
  · rintro ⟨τ, hτ⟩
    let σ := f₁.markMap.trans (τ.trans f₂.markMap.symm)
    refine ⟨σ, (ready.orbit_comparison M₁ M₂ N₁ N₂ f₁ f₂ hM hMM hN hNN hMN
      t₁ t₂ hι σ).mpr ?_⟩
    have heq : f₁.markMap.symm.trans (σ.trans f₂.markMap) = τ := by
      ext i
      simp [σ]
    rw [heq]
    exact hτ

/-- Mixed comparison also holds for doubled lists: the component tags are not
discarded when the entries are read in the upper pair components. -/
theorem Infra86Ready.doubled_orbit_comparison
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (M₁ M₂ N₁ N₂ : MarkedPair K S W P)
    (f₁ : MarkedArrow K S W P M₁ N₁) (f₂ : MarkedArrow K S W P M₂ N₂)
    (hM : M₁.μ ∈ T) (hMM : M₁.μ = M₂.μ) (hN : N₁.μ ∈ T)
    (hNN : N₁.μ = N₂.μ) (hMN : M₁.μ < N₁.μ)
    {ι : Type u} (xs : ι → Occurrence K S.doubled M₁.asDoubled)
    (ys : ι → Occurrence K S.doubled M₂.asDoubled) (hι : #ι < M₁.μ) :
    DoubledPairOrbitEq M₁ M₂ xs ys ↔
      DoubledPairOrbitEq N₁ N₂ (fun i => f₁.asDoubled.mapOcc (xs i))
        (fun i => f₂.asDoubled.mapOcc (ys i)) := by
  have hcmp := ready.orbit_comparison_exists M₁ M₂ N₁ N₂ f₁ f₂ hM hMM hN hNN hMN
    (fun i => M₁.toUpper (xs i)) (fun i => M₂.toUpper (ys i)) hι
  constructor
  · rintro ⟨htag, horb⟩
    refine ⟨htag, ?_⟩
    simpa only [MarkedArrow.toUpper_map] using hcmp.mp horb
  · rintro ⟨htag, horb⟩
    refine ⟨htag, ?_⟩
    apply hcmp.mpr
    simpa only [MarkedArrow.toUpper_map] using horb

theorem Infra86Ready.canonicalIndex_nonempty
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) {μ : Cardinal.{u}} (hμ : μ ∈ T) :
    Nonempty μ.ord.ToType := by
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ (hR.1 (ready.subclass.1 hμ))
  rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]
  exact (Cardinal.aleph0_pos.trans_le hinf).ne'

/-- A small object fiber can use this single template value as its representative. -/
noncomputable def Infra86Ready.canonicalPair
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) {μ : Cardinal.{u}} (hμ : μ ∈ T) :
    MarkedPair K S W P := by
  haveI : Nonempty μ.ord.ToType := ready.canonicalIndex_nonempty hR hμ
  exact source.source.data.val source.source.vertexLS source.source.boundedArity
    source.source.allDominated μ.ord.ToType (by
      rw [Cardinal.mk_ord_toType]
      exact ready.template_levels hμ)

theorem Infra86Ready.canonicalPair_level
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) {μ : Cardinal.{u}} (hμ : μ ∈ T) :
    (ready.canonicalPair hR hμ).μ = μ := by
  simp [canonicalPair, Template83G.val, Cardinal.mk_ord_toType]

/-- Every marked pair on the selected levels is represented up to marked isomorphism. -/
theorem Infra86Ready.canonicalPair_covers
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) (M : MarkedPair K S W P) (hM : M.μ ∈ T) :
    ∃ a : MarkedArrow K S W P M (ready.canonicalPair hR hM),
      (∀ v, Function.Bijective (a.onX.onVertex v)) ∧
      ∀ v, Function.Bijective (a.onY.onVertex v) :=
  source.presentIso M (ready.canonicalPair hR hM) (ready.template_levels hM)
    (ready.canonicalPair_level hR hM).symm

/-- The initial ordinals form a coherent system under cardinal inequalities. -/
noncomputable def infra_86_ordEmbed {μ ν : Cardinal.{u}} (h : μ ≤ ν) :
    μ.ord.ToType ↪o ν.ord.ToType :=
  OrderEmbedding.ofStrictMono
    (fun x => Ordinal.ToType.mk ⟨x.toOrd.1, x.toOrd.2.trans_le (Cardinal.ord_le_ord.mpr h)⟩)
    (fun _ _ hxy => (Ordinal.ToType.mk (o := ν.ord)).strictMono
      ((Ordinal.ToType.mk (o := μ.ord)).symm.strictMono hxy))



/-- The upward arrow acts as template substitution on both components. -/
theorem Infra86Ready.canonicalPair_orderArrow
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
    (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    {μ ν : Cardinal.{u}} [Nonempty μ.ord.ToType] [Nonempty ν.ord.ToType]
    (hμ : μ ∈ T) (hν : ν ∈ T) (hle : μ ≤ ν)
    (hI : #μ.ord.ToType ∈ source.source.data.T)
    (hJ : #ν.ord.ToType ∈ source.source.data.T) :
    ∃ a : MarkedArrow K S W P (ready.canonicalPair hR hμ) (ready.canonicalPair hR hν),
      (∀ v x, a.onX.onVertex v (source.source.data.eX μ.ord.ToType hI v x) =
        source.source.data.eX ν.ord.ToType hJ v
          ((source.source.data.F.onOrder (infra_86_ordEmbed hle)).onVertex (Sum.inl v) x)) ∧
      ∀ v x, a.onY.onVertex v (source.source.data.eY μ.ord.ToType hI v x) =
        source.source.data.eY ν.ord.ToType hJ v
          ((source.source.data.F.onOrder (infra_86_ordEmbed hle)).onVertex (Sum.inr v) x) := by
  let D := source.toLemma83Data hW harr hiso
  exact D.arrows μ.ord.ToType ν.ord.ToType (infra_86_ordEmbed hle) hI hJ

/-- Choose an upward arrow induced by the canonical initial-ordinal embedding. -/
noncomputable def Infra86Ready.canonicalArrow
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
    (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    {μ ν : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T) (hle : μ ≤ ν) :
    MarkedArrow K S W P (ready.canonicalPair hR hμ) (ready.canonicalPair hR hν) := by
  haveI : Nonempty μ.ord.ToType := ready.canonicalIndex_nonempty hR hμ
  haveI : Nonempty ν.ord.ToType := ready.canonicalIndex_nonempty hR hν
  have hI : #μ.ord.ToType ∈ source.source.data.T := by
    rw [Cardinal.mk_ord_toType]
    exact ready.template_levels hμ
  have hJ : #ν.ord.ToType ∈ source.source.data.T := by
    rw [Cardinal.mk_ord_toType]
    exact ready.template_levels hν
  exact Classical.choose (ready.canonicalPair_orderArrow hR hW harr hiso hμ hν hle hI hJ)

/-- The chosen arrows have the pointwise template-substitution laws. -/
theorem Infra86Ready.canonicalArrow_spec
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
    (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    {μ ν : Cardinal.{u}} [Nonempty μ.ord.ToType] [Nonempty ν.ord.ToType]
    (hμ : μ ∈ T) (hν : ν ∈ T) (hle : μ ≤ ν)
    (hI : #μ.ord.ToType ∈ source.source.data.T)
    (hJ : #ν.ord.ToType ∈ source.source.data.T) :
    (∀ v x, (ready.canonicalArrow hR hW harr hiso hμ hν hle).onX.onVertex v
      (source.source.data.eX μ.ord.ToType hI v x) =
        source.source.data.eX ν.ord.ToType hJ v
          ((source.source.data.F.onOrder (infra_86_ordEmbed hle)).onVertex (Sum.inl v) x)) ∧
    (∀ v x, (ready.canonicalArrow hR hW harr hiso hμ hν hle).onY.onVertex v
      (source.source.data.eY μ.ord.ToType hI v x) =
        source.source.data.eY ν.ord.ToType hJ v
          ((source.source.data.F.onOrder (infra_86_ordEmbed hle)).onVertex (Sum.inr v) x)) := by
  exact Classical.choose_spec (ready.canonicalPair_orderArrow hR hW harr hiso hμ hν hle hI hJ)

/-- The selected arrows compose on the actual doubled-system maps. Their mark
index equivalences need not be definitionally equal. -/
theorem Infra86Ready.canonicalArrow_comp
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
    (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    {μ ν ρ : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T) (hρ : ρ ∈ T)
    (hμν : μ ≤ ν) (hνρ : ν ≤ ρ) :
    (ready.canonicalArrow hR hW harr hiso hμ hρ (hμν.trans hνρ)).asDoubled =
      SystemArrow.comp (ready.canonicalArrow hR hW harr hiso hμ hν hμν).asDoubled
        (ready.canonicalArrow hR hW harr hiso hν hρ hνρ).asDoubled := by
  have infra_86_ordEmbed_trans {μ ν ρ : Cardinal.{u}} (hμν : μ ≤ ν) (hνρ : ν ≤ ρ) :
      (infra_86_ordEmbed hμν).trans (infra_86_ordEmbed hνρ) =
        infra_86_ordEmbed (hμν.trans hνρ) := by
    apply RelEmbedding.ext
    intro x
    apply (Ordinal.ToType.mk (o := ρ.ord)).symm.injective
    apply Subtype.ext
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk
      ⟨(Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨x.toOrd.1, _⟩)).1, _⟩)).1 =
        (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨x.toOrd.1, _⟩)).1
    simp
  haveI : Nonempty μ.ord.ToType := ready.canonicalIndex_nonempty hR hμ
  haveI : Nonempty ν.ord.ToType := ready.canonicalIndex_nonempty hR hν
  haveI : Nonempty ρ.ord.ToType := ready.canonicalIndex_nonempty hR hρ
  have hI : #μ.ord.ToType ∈ source.source.data.T := by
    rw [Cardinal.mk_ord_toType]; exact ready.template_levels hμ
  have hJ : #ν.ord.ToType ∈ source.source.data.T := by
    rw [Cardinal.mk_ord_toType]; exact ready.template_levels hν
  have hL : #ρ.ord.ToType ∈ source.source.data.T := by
    rw [Cardinal.mk_ord_toType]; exact ready.template_levels hρ
  have h1 := ready.canonicalArrow_spec hR hW harr hiso hμ hν hμν hI hJ
  have h2 := ready.canonicalArrow_spec hR hW harr hiso hν hρ hνρ hJ hL
  have h3 := ready.canonicalArrow_spec hR hW harr hiso hμ hρ (hμν.trans hνρ) hI hL
  apply SystemArrow.ext
  intro v
  cases v with
  | inl v =>
    ext y
    obtain ⟨x, rfl⟩ := (source.source.data.eX μ.ord.ToType hI v).surjective y
    change (ready.canonicalArrow hR hW harr hiso hμ hρ _).onX.onVertex v
      (source.source.data.eX μ.ord.ToType hI v x) =
        (ready.canonicalArrow hR hW harr hiso hν hρ _).onX.onVertex v
          ((ready.canonicalArrow hR hW harr hiso hμ hν _).onX.onVertex v
            (source.source.data.eX μ.ord.ToType hI v x))
    rw [h3.1, h1.1, h2.1]
    apply congrArg (source.source.data.eX ρ.ord.ToType hL v)
    have hc := source.source.data.F.onOrder_comp (infra_86_ordEmbed hμν)
      (infra_86_ordEmbed hνρ) (Sum.inl v) x
    rw [infra_86_ordEmbed_trans] at hc
    exact hc
  | inr v =>
    ext y
    obtain ⟨x, rfl⟩ := (source.source.data.eY μ.ord.ToType hI v).surjective y
    change (ready.canonicalArrow hR hW harr hiso hμ hρ _).onY.onVertex v
      (source.source.data.eY μ.ord.ToType hI v x) =
        (ready.canonicalArrow hR hW harr hiso hν hρ _).onY.onVertex v
          ((ready.canonicalArrow hR hW harr hiso hμ hν _).onY.onVertex v
            (source.source.data.eY μ.ord.ToType hI v x))
    rw [h3.2, h1.2, h2.2]
    apply congrArg (source.source.data.eY ρ.ord.ToType hL v)
    have hc := source.source.data.F.onOrder_comp (infra_86_ordEmbed hμν)
      (infra_86_ordEmbed hνρ) (Sum.inr v) x
    rw [infra_86_ordEmbed_trans] at hc
    exact hc

theorem Infra86Ready.canonicalArrow_refl
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {source : Infra84TailData W P DD}
    {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
    (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
    (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    {μ : Cardinal.{u}} (hμ : μ ∈ T) :
    (ready.canonicalArrow hR hW harr hiso hμ hμ (le_refl μ)).asDoubled =
      SystemArrow.refl (ready.canonicalPair hR hμ).asDoubled := by
  have infra_86_ordEmbed_refl (μ : Cardinal.{u}) :
      infra_86_ordEmbed (le_refl μ) = (OrderIso.refl μ.ord.ToType).toOrderEmbedding := by
    apply RelEmbedding.ext
    intro x
    change Ordinal.ToType.mk ⟨x.toOrd.1, _⟩ = x
    have hx : (⟨x.toOrd.1, _⟩ : Set.Iio μ.ord) = x.toOrd := Subtype.ext rfl
    rw [hx]
    exact Ordinal.ToType.mk.apply_symm_apply x
  haveI : Nonempty μ.ord.ToType := ready.canonicalIndex_nonempty hR hμ
  have hI : #μ.ord.ToType ∈ source.source.data.T := by
    rw [Cardinal.mk_ord_toType]; exact ready.template_levels hμ
  have hs := ready.canonicalArrow_spec hR hW harr hiso hμ hμ (le_refl μ) hI hI
  apply SystemArrow.ext
  intro v
  cases v with
  | inl v =>
    ext y
    obtain ⟨x, rfl⟩ := (source.source.data.eX μ.ord.ToType hI v).surjective y
    change (ready.canonicalArrow hR hW harr hiso hμ hμ _).onX.onVertex v
      (source.source.data.eX μ.ord.ToType hI v x) = _
    rw [hs.1]
    have hid := source.source.data.F.onOrder_id (I := μ.ord.ToType) (Sum.inl v) x
    rw [← infra_86_ordEmbed_refl μ] at hid
    exact congrArg (source.source.data.eX μ.ord.ToType hI v) hid
  | inr v =>
    ext y
    obtain ⟨x, rfl⟩ := (source.source.data.eY μ.ord.ToType hI v).surjective y
    change (ready.canonicalArrow hR hW harr hiso hμ hμ _).onY.onVertex v
      (source.source.data.eY μ.ord.ToType hI v x) = _
    rw [hs.2]
    have hid := source.source.data.F.onOrder_id (I := μ.ord.ToType) (Sum.inr v) x
    rw [← infra_86_ordEmbed_refl μ] at hid
    exact congrArg (source.source.data.eY μ.ord.ToType hI v) hid

/-- Select all 8.6 prerequisites on one eligible subclass, without changing the
8.3 template from which finite support and the marked-pair presentations come. -/
theorem infra_86_ready {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hW : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ (source : Infra84TailData W P DD) (T : Set Cardinal.{u}), Infra86Ready W P source R T := by
  obtain ⟨source⟩ := infra_84_tail W hW harr hfix hiso hTA hcompIso hElig
  let T0 := source.source.data.T ∩ R
  have h0 : EligibleSubclass W.eligible T0 := source.source.data.hTEligible.inter hR
  obtain ⟨T1, h1, preserve⟩ :=
    infra_82_mixed_preserve_general W P hW harr hiso hTA hcompIso hElig T0 h0
  have h1W : EligibleSubclass W.eligible T1 := h1.trans h0
  obtain ⟨T2, h2, reflect⟩ :=
    infra_82_mixed_reflect_general W P hW harr hiso hTA hcompIso hElig T1 h1W
  have h2W : EligibleSubclass W.eligible T2 := h2.trans h1W
  obtain ⟨T3, h3, cover⟩ :=
    MarkedChain85.RawUnion.infra_85_small_marked_cover hW hTA T2 h2W
  have h3W : EligibleSubclass W.eligible T3 := h3.trans h2W
  obtain ⟨T, hT, union⟩ :=
    infra_85_unions_subclass W P hW harr hfix hiso hTA hcompIso hElig T3 h3W
  have hT3 : T ⊆ T3 := hT.1
  have hT2 : T ⊆ T2 := fun _ hμ => h3.1 (hT3 hμ)
  have hT1 : T ⊆ T1 := fun _ hμ => h2.1 (hT2 hμ)
  have hT0 : T ⊆ T0 := fun _ hμ => h1.1 (hT1 hμ)
  refine ⟨source, T, ⟨⟨fun _ hμ => (hT0 hμ).2, hT.2⟩,
    fun _ hμ => (hT0 hμ).1, ?_, ?_, union⟩⟩
  · intro M₁ M₂ N₁ N₂ f₁ f₂ hM hMM hN hNN hMN ι t₁ t₂ hι σ
    exact ⟨preserve M₁ M₂ N₁ N₂ f₁ f₂ (hT1 hM) hMM (hT1 hN) hNN hMN
        t₁ t₂ hι σ,
      reflect M₁ M₂ N₁ N₂ f₁ f₂ (hT2 hM) hMM (hT2 hN) hNN hMN
        t₁ t₂ hι σ⟩
  · intro ν hν M hνT hMT hle s t hs ht
    exact cover hν M (hT3 hνT) (hT3 hMT) hle s t hs ht

end
end AEC
end

/-! ### From infra_86_diagram -/
section
namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}
  {DD : DistinguishedData W} {source : Infra84TailData W P DD}
  {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
  (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
  (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)

include ready in
/-- A small doubled list lies in the image of a small marked subpair. -/
theorem Infra86Ready.small_cover_doubled
    {ν : Cardinal.{u}} (hν : ν ∈ W.eligible) (M : MarkedPair K S W P)
    (hνT : ν ∈ T) (hMT : M.μ ∈ T) (hνM : ν ≤ M.μ)
    {ι : Type u} (xs : ι → Occurrence K S.doubled M.asDoubled) (hι : #ι ≤ ν) :
    ∃ (N : MarkedPair K S W P) (m : MarkedArrow K S W P N M),
      N.μ = ν ∧ ∀ i, ∃ y : Occurrence K S.doubled N.asDoubled, m.asDoubled.mapOcc y = xs i := by
  classical
  let inX : Occurrence K S (W.asSystem M.hμ M.X) → Occurrence K S.doubled M.asDoubled :=
    fun x => ⟨Sum.inl x.1, x.2⟩
  let inY : Occurrence K S (W.asSystem M.hμ M.Y) → Occurrence K S.doubled M.asDoubled :=
    fun x => ⟨Sum.inr x.1, x.2⟩
  have hinX : Function.Injective inX := by
    rintro ⟨v, x⟩ ⟨w, y⟩ h
    cases h
    rfl
  have hinY : Function.Injective inY := by
    rintro ⟨v, x⟩ ⟨w, y⟩ h
    cases h
    rfl
  let s := inX ⁻¹' Set.range xs
  let t := inY ⁻¹' Set.range xs
  have hs : #s ≤ ν := by
    have h : #s ≤ #(Set.range xs) :=
      mk_le_of_injective (f := fun x : s => (⟨inX x.1, x.2⟩ : Set.range xs))
        (fun a b hab => Subtype.ext (hinX (congrArg Subtype.val hab)))
    exact h.trans (mk_range_le.trans hι)
  have ht : #t ≤ ν := by
    have h : #t ≤ #(Set.range xs) :=
      mk_le_of_injective (f := fun x : t => (⟨inY x.1, x.2⟩ : Set.range xs))
        (fun a b hab => Subtype.ext (hinY (congrArg Subtype.val hab)))
    exact h.trans (mk_range_le.trans hι)
  obtain ⟨N, m, hlevel, hs', ht'⟩ := ready.small_cover hν M hνT hMT hνM s t hs ht
  refine ⟨N, m, hlevel, ?_⟩
  intro i
  cases hxi : xs i with
  | mk v x =>
    cases v with
    | inl v =>
      have hx : (⟨v, x⟩ : Occurrence K S (W.asSystem M.hμ M.X)) ∈ s := ⟨i, hxi⟩
      obtain ⟨⟨w, y⟩, hy⟩ := hs' hx
      refine ⟨⟨Sum.inl w, y⟩, ?_⟩
      exact congrArg inX hy
    | inr v =>
      have hx : (⟨v, x⟩ : Occurrence K S (W.asSystem M.hμ M.Y)) ∈ t := ⟨i, hxi⟩
      obtain ⟨⟨w, y⟩, hy⟩ := ht' hx
      refine ⟨⟨Sum.inr w, y⟩, ?_⟩
      exact congrArg inY hy

/-- Diagrams are compared after lifting to each common eligible level at which
the list is bounded. -/
def Infra86Ready.diagramEq {μ ν : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T)
    {ι : Type u}
    (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hν).asDoubled) : Prop :=
  ∀ ρ (hρ : ρ ∈ T) (hμρ : μ ≤ ρ) (hνρ : ν ≤ ρ), #ι < ρ →
    DoubledPairOrbitEq (ready.canonicalPair hR hρ) (ready.canonicalPair hR hρ)
      (fun i => (ready.canonicalArrow hR hW harr hiso hμ hρ hμρ).asDoubled.mapOcc (xs i))
      (fun i => (ready.canonicalArrow hR hW harr hiso hν hρ hνρ).asDoubled.mapOcc (ys i))

/-- Raising a bounded doubled list along a canonical arrow preserves and reflects its orbit. -/
theorem Infra86Ready.canonicalOrbit_lift {ρ τ : Cardinal.{u}} (hρ : ρ ∈ T) (hτ : τ ∈ T)
    (hρτ : ρ < τ) {ι : Type u}
    (xs ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hρ).asDoubled)
    (hι : #ι < ρ) :
    DoubledPairOrbitEq (ready.canonicalPair hR hρ) (ready.canonicalPair hR hρ) xs ys ↔
      DoubledPairOrbitEq (ready.canonicalPair hR hτ) (ready.canonicalPair hR hτ)
        (fun i => (ready.canonicalArrow hR hW harr hiso hρ hτ hρτ.le).asDoubled.mapOcc (xs i))
        (fun i => (ready.canonicalArrow hR hW harr hiso hρ hτ hρτ.le).asDoubled.mapOcc (ys i)) := by
  have hlρ := ready.canonicalPair_level hR hρ
  have hlτ := ready.canonicalPair_level hR hτ
  exact ready.doubled_orbit_comparison _ _ _ _
    (ready.canonicalArrow hR hW harr hiso hρ hτ hρτ.le)
    (ready.canonicalArrow hR hW harr hiso hρ hτ hρτ.le)
    (hlρ.symm ▸ hρ) rfl (hlτ.symm ▸ hτ) rfl (by rw [hlρ, hlτ]; exact hρτ)
    xs ys (by rw [hlρ]; exact hι)

/-- Raising a common comparison level does not change the orbit of lifted lists. -/
theorem Infra86Ready.canonicalOrbit_compare_levels
    {μ ν ρ τ : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T) (hρ : ρ ∈ T) (hτ : τ ∈ T)
    (hμρ : μ ≤ ρ) (hνρ : ν ≤ ρ) (hρτ : ρ < τ) {ι : Type u}
    (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hν).asDoubled) (hι : #ι < ρ) :
    DoubledPairOrbitEq (ready.canonicalPair hR hρ) (ready.canonicalPair hR hρ)
      (fun i => (ready.canonicalArrow hR hW harr hiso hμ hρ hμρ).asDoubled.mapOcc (xs i))
      (fun i => (ready.canonicalArrow hR hW harr hiso hν hρ hνρ).asDoubled.mapOcc (ys i)) ↔
    DoubledPairOrbitEq (ready.canonicalPair hR hτ) (ready.canonicalPair hR hτ)
      (fun i => (ready.canonicalArrow hR hW harr hiso hμ hτ (hμρ.trans hρτ.le)).asDoubled.mapOcc
        (xs i))
      (fun i => (ready.canonicalArrow hR hW harr hiso hν hτ (hνρ.trans hρτ.le)).asDoubled.mapOcc
        (ys i)) := by
  have h := ready.canonicalOrbit_lift hR hW harr hiso hρ hτ hρτ
    (fun i => (ready.canonicalArrow hR hW harr hiso hμ hρ hμρ).asDoubled.mapOcc (xs i))
    (fun i => (ready.canonicalArrow hR hW harr hiso hν hρ hνρ).asDoubled.mapOcc (ys i)) hι
  simpa only [← SystemArrow.mapOcc_comp, ← ready.canonicalArrow_comp hR hW harr hiso] using h

/-- A single common level suffices to test the canonical diagram relation. -/
theorem Infra86Ready.diagramEq_of_level
    {μ ν ρ : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T) (hρ : ρ ∈ T)
    (hμρ : μ ≤ ρ) (hνρ : ν ≤ ρ) {ι : Type u}
    (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hν).asDoubled) (hι : #ι < ρ)
    (h : DoubledPairOrbitEq (ready.canonicalPair hR hρ) (ready.canonicalPair hR hρ)
      (fun i => (ready.canonicalArrow hR hW harr hiso hμ hρ hμρ).asDoubled.mapOcc (xs i))
      (fun i => (ready.canonicalArrow hR hW harr hiso hν hρ hνρ).asDoubled.mapOcc (ys i))) :
    ready.diagramEq hR hW harr hiso hμ hν xs ys := by
  intro τ hτ hμτ hντ hιτ
  rcases lt_trichotomy ρ τ with hlt | heq | hgt
  · exact (ready.canonicalOrbit_compare_levels hR hW harr hiso hμ hν hρ hτ hμρ hνρ hlt
      xs ys hι).mp h
  · subst τ
    exact h
  · exact (ready.canonicalOrbit_compare_levels hR hW harr hiso hμ hν hτ hρ hμτ hντ hgt
      xs ys hιτ).mpr h

theorem Infra86Ready.diagramEq_refl {μ : Cardinal.{u}} (hμ : μ ∈ T)
    {ι : Type u} (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled) :
    ready.diagramEq hR hW harr hiso hμ hμ xs xs := by
  intro ρ hρ hμρ _ _
  exact DoubledPairOrbitEq.refl _ _

/-- Canonical lifts preserve diagrams even when the list is not bounded at the source. -/
theorem Infra86Ready.diagramEq_canonical_lift {μ ν : Cardinal.{u}}
    (hμ : μ ∈ T) (hν : ν ∈ T) (hμν : μ ≤ ν) {ι : Type u}
    (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled) :
    ready.diagramEq hR hW harr hiso hμ hν xs
      (fun i => (ready.canonicalArrow hR hW harr hiso hμ hν hμν).asDoubled.mapOcc (xs i)) := by
  intro ρ hρ hμρ hνρ _
  simpa only [← SystemArrow.mapOcc_comp, ← ready.canonicalArrow_comp hR hW harr hiso] using
    DoubledPairOrbitEq.refl (ready.canonicalPair hR hρ)
      (fun i => (ready.canonicalArrow hR hW harr hiso hμ hρ hμρ).asDoubled.mapOcc (xs i))

theorem Infra86Ready.diagramEq_empty {μ ν : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T) :
    ready.diagramEq hR hW harr hiso hμ hν
      (fun i : PEmpty.{u + 1} => i.elim) (fun i => i.elim) := by
  intro ρ hρ hμρ hνρ _
  have heq : (fun i : PEmpty.{u + 1} =>
      (ready.canonicalArrow hR hW harr hiso hμ hρ hμρ).asDoubled.mapOcc i.elim) =
    (fun i : PEmpty.{u + 1} =>
      (ready.canonicalArrow hR hW harr hiso hν hρ hνρ).asDoubled.mapOcc i.elim) := by
    funext i
    exact i.elim
  rw [← heq]
  exact DoubledPairOrbitEq.refl _ _

theorem Infra86Ready.diagramEq_symm {μ ν : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T)
    {ι : Type u}
    (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hν).asDoubled)
    (h : ready.diagramEq hR hW harr hiso hμ hν xs ys) :
    ready.diagramEq hR hW harr hiso hν hμ ys xs := by
  intro ρ hρ hνρ hμρ hι
  exact (h ρ hρ hμρ hνρ hι).symm

theorem Infra86Ready.diagramEq_trans
    {μ ν κ : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T) (hκ : κ ∈ T) {ι : Type u}
    (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hν).asDoubled)
    (zs : ι → Occurrence K S.doubled (ready.canonicalPair hR hκ).asDoubled)
    (hxy : ready.diagramEq hR hW harr hiso hμ hν xs ys)
    (hyz : ready.diagramEq hR hW harr hiso hν hκ ys zs) :
    ready.diagramEq hR hW harr hiso hμ hκ xs zs := by
  intro τ hτ hμτ hκτ hιτ
  obtain ⟨ρ, hbound, hρ⟩ := ready.subclass.2.1 (τ ⊔ ν)
  have hτρ : τ ≤ ρ := le_sup_left.trans hbound
  have hνρ : ν ≤ ρ := le_sup_right.trans hbound
  have hμρ : μ ≤ ρ := hμτ.trans hτρ
  have hκρ : κ ≤ ρ := hκτ.trans hτρ
  have hιρ : #ι < ρ := hιτ.trans_le hτρ
  have h := (hxy ρ hρ hμρ hνρ hιρ).trans (hyz ρ hρ hνρ hκρ hιρ)
  exact ready.diagramEq_of_level hR hW harr hiso hμ hκ hρ hμρ hκρ xs zs hιρ h
    τ hτ hμτ hκτ hιτ

/-- At the same level, bounded diagram equality is the marked-pair orbit. -/
theorem Infra86Ready.diagramEq_iff_orbit {μ : Cardinal.{u}} (hμ : μ ∈ T) {ι : Type u}
    (xs ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (hι : #ι < μ) :
    ready.diagramEq hR hW harr hiso hμ hμ xs ys ↔
      DoubledPairOrbitEq (ready.canonicalPair hR hμ) (ready.canonicalPair hR hμ) xs ys := by
  have hmap := ready.canonicalArrow_refl hR hW harr hiso hμ
  constructor
  · intro h
    simpa only [hmap, SystemArrow.mapOcc_refl] using h μ hμ le_rfl le_rfl hι
  · intro h
    apply ready.diagramEq_of_level hR hW harr hiso hμ hμ hμ le_rfl le_rfl xs ys hι
    simpa only [hmap, SystemArrow.mapOcc_refl] using h

include hW harr hiso in
theorem Infra86Ready.canonicalOrbit_endomorphism {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (f : MarkedArrow K S W P (ready.canonicalPair hR hμ) (ready.canonicalPair hR hμ))
    {ι : Type u} (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (hι : #ι < μ) :
    DoubledPairOrbitEq (ready.canonicalPair hR hμ) (ready.canonicalPair hR hμ) xs
      (fun i => f.asDoubled.mapOcc (xs i)) := by
  obtain ⟨τ, hbound, hτ⟩ := ready.subclass.2.1 (Order.succ μ)
  have hμτ : μ < τ := (Order.lt_succ μ).trans_le hbound
  let g := ready.canonicalArrow hR hW harr hiso hμ hτ hμτ.le
  have hlμ := ready.canonicalPair_level hR hμ
  have hlτ := ready.canonicalPair_level hR hτ
  have hcmp := ready.doubled_orbit_comparison _ _ _ _ g (infra_82_markedComp_general f g)
    (hlμ.symm ▸ hμ) rfl (hlτ.symm ▸ hτ) rfl (by rw [hlμ, hlτ]; exact hμτ)
    xs xs (by rw [hlμ]; exact hι)
  apply (ready.canonicalOrbit_lift hR hW harr hiso hμ hτ hμτ xs
    (fun i => f.asDoubled.mapOcc (xs i)) hι).mpr
  simpa only [MarkedArrow.asDoubled_comp, SystemArrow.mapOcc_comp] using
    hcmp.mp (DoubledPairOrbitEq.refl _ xs)

/-- Every marked arrow preserves the diagrams of lists bounded at both levels. -/
theorem Infra86Ready.diagramEq_preserved
    {μ ν : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T)
    (f : MarkedArrow K S W P (ready.canonicalPair hR hμ) (ready.canonicalPair hR hν))
    {ι : Type u} (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (hιμ : #ι < μ) (hιν : #ι < ν) :
    ready.diagramEq hR hW harr hiso hμ hν xs (fun i => f.asDoubled.mapOcc (xs i)) := by
  rcases le_total μ ν with hle | hle
  · by_cases hlt : μ < ν
    · let g := ready.canonicalArrow hR hW harr hiso hμ hν hle
      have hlμ := ready.canonicalPair_level hR hμ
      have hlν := ready.canonicalPair_level hR hν
      have hcmp := ready.doubled_orbit_comparison _ _ _ _ g f
        (hlμ.symm ▸ hμ) rfl (hlν.symm ▸ hν) rfl (by rw [hlμ, hlν]; exact hlt)
        xs xs (by rw [hlμ]; exact hιμ)
      apply ready.diagramEq_of_level hR hW harr hiso hμ hν hν hle le_rfl
        xs (fun i => f.asDoubled.mapOcc (xs i)) hιν
      simpa only [ready.canonicalArrow_refl hR hW harr hiso hν, SystemArrow.mapOcc_refl]
        using hcmp.mp (DoubledPairOrbitEq.refl _ xs)
    · have heq : μ = ν := le_antisymm hle (le_of_not_gt hlt)
      subst ν
      exact (ready.diagramEq_iff_orbit hR hW harr hiso hμ xs
        (fun i => f.asDoubled.mapOcc (xs i)) hιμ).mpr
          (ready.canonicalOrbit_endomorphism hR hW harr hiso hμ f xs hιμ)
  · let g := ready.canonicalArrow hR hW harr hiso hν hμ hle
    have horb := ready.canonicalOrbit_endomorphism hR hW harr hiso hμ
      (infra_82_markedComp_general f g) xs hιμ
    apply ready.diagramEq_of_level hR hW harr hiso hμ hν hμ le_rfl hle
      xs (fun i => f.asDoubled.mapOcc (xs i)) hιμ
    simpa only [ready.canonicalArrow_refl hR hW harr hiso hμ, SystemArrow.mapOcc_refl,
      MarkedArrow.asDoubled_comp, SystemArrow.mapOcc_comp] using horb

/-- Every bounded diagram is represented at any other sufficiently large selected level. -/
theorem Infra86Ready.diagramEq_represented
    {μ ρ : Cardinal.{u}} (hμ : μ ∈ T) (hρ : ρ ∈ T) {ι : Type u}
    (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (hιμ : #ι < μ) (hιρ : #ι < ρ) :
    ∃ ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hρ).asDoubled,
      ready.diagramEq hR hW harr hiso hμ hρ xs ys := by
  classical
  rcases le_total μ ρ with hle | hle
  · let f := ready.canonicalArrow hR hW harr hiso hμ hρ hle
    exact ⟨fun i => f.asDoubled.mapOcc (xs i),
      ready.diagramEq_preserved hR hW harr hiso hμ hρ f xs hιμ hιρ⟩
  · obtain ⟨N, m, hlevel, hcover⟩ :=
      ready.small_cover_doubled (hR.1 (ready.subclass.1 hρ)) (ready.canonicalPair hR hμ)
        hρ (by rw [ready.canonicalPair_level hR hμ]; exact hμ)
        (by rw [ready.canonicalPair_level hR hμ]; exact hle) xs hιρ.le
    subst ρ
    obtain ⟨a, haX, haY⟩ := ready.canonicalPair_covers hR N hρ
    let ysN : ι → Occurrence K S.doubled N.asDoubled := fun i => Classical.choose (hcover i)
    let ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hρ).asDoubled :=
      fun i => a.asDoubled.mapOcc (ysN i)
    let f := infra_82_markedComp_general (a.inverse haX haY) m
    have hmap : ∀ i, f.asDoubled.mapOcc (ys i) = xs i := by
      intro i
      rw [MarkedArrow.asDoubled_comp, SystemArrow.mapOcc_comp]
      change m.asDoubled.mapOcc
        ((a.inverse haX haY).asDoubled.mapOcc (a.asDoubled.mapOcc (ysN i))) = xs i
      rw [a.inverse_mapOcc_left haX haY]
      exact Classical.choose_spec (hcover i)
    refine ⟨ys, ready.diagramEq_symm hR hW harr hiso hρ hμ
      ys xs ?_⟩
    have h := ready.diagramEq_preserved hR hW harr hiso hρ hμ f ys hιρ hιμ
    simpa only [hmap] using h

/-- The number of bounded diagrams of a fixed arity is independent of the level. -/
theorem Infra86Ready.diagram_count_bound (α : Type u) :
    ∃ B : Cardinal.{u}, ∀ {ι : Type u} (μ : ι → Cardinal.{u}) (hμ : ∀ i, μ i ∈ T)
      (xs : ∀ i, α → Occurrence K S.doubled (ready.canonicalPair hR (hμ i)).asDoubled),
      (∀ i, #α < μ i) →
      (∀ i j, i ≠ j → ¬ ready.diagramEq hR hW harr hiso (hμ i) (hμ j) (xs i) (xs j)) →
      #ι ≤ B := by
  classical
  obtain ⟨ρ, hbound, hρ⟩ := ready.subclass.2.1 (Order.succ #α)
  have hαρ : #α < ρ := (Order.lt_succ #α).trans_le hbound
  refine ⟨#(α → Occurrence K S.doubled (ready.canonicalPair hR hρ).asDoubled), ?_⟩
  intro ι μ hμ xs hα hdistinct
  let rep : ∀ i, α → Occurrence K S.doubled (ready.canonicalPair hR hρ).asDoubled :=
    fun i => Classical.choose (ready.diagramEq_represented hR hW harr hiso (hμ i) hρ
      (xs i) (hα i) hαρ)
  have hrep : ∀ i, ready.diagramEq hR hW harr hiso (hμ i) hρ (xs i) (rep i) :=
    fun i => Classical.choose_spec (ready.diagramEq_represented hR hW harr hiso (hμ i) hρ
      (xs i) (hα i) hαρ)
  apply mk_le_of_injective (f := rep)
  intro i j hij
  by_contra hne
  apply hdistinct i j hne
  apply ready.diagramEq_trans hR hW harr hiso (hμ i) hρ (hμ j) (xs i) (rep i) (xs j)
    (hrep i)
  rw [hij]
  exact ready.diagramEq_symm hR hW harr hiso (hμ j) hρ (xs j) (rep j) (hrep j)

theorem Infra86Ready.diagramEq_reindex {μ ν : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T)
    {ι κ : Type u} (e : ι ≃ κ)
    (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hν).asDoubled) :
    ready.diagramEq hR hW harr hiso hμ hν xs ys ↔
      ready.diagramEq hR hW harr hiso hμ hν (fun i => xs (e.symm i))
        (fun i => ys (e.symm i)) := by
  have hcard : #ι = #κ := Cardinal.mk_congr e
  constructor
  · intro h ρ hρ hμρ hνρ hκ
    exact (DoubledPairOrbitEq.reindex e _ _).mp (h ρ hρ hμρ hνρ (hcard ▸ hκ))
  · intro h ρ hρ hμρ hνρ hι
    exact (DoubledPairOrbitEq.reindex e _ _).mpr (h ρ hρ hμρ hνρ (hcard ▸ hι))

theorem Infra86Ready.diagramEq_restrict {μ ν : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T)
    {ι κ : Type u}
    (xs : ι → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (ys : ι → Occurrence K S.doubled (ready.canonicalPair hR hν).asDoubled)
    (xs' : κ → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled)
    (ys' : κ → Occurrence K S.doubled (ready.canonicalPair hR hν).asDoubled)
    (h : ready.diagramEq hR hW harr hiso hμ hν (Sum.elim xs xs') (Sum.elim ys ys')) :
    ready.diagramEq hR hW harr hiso hμ hν xs ys ∧
      ready.diagramEq hR hW harr hiso hμ hν xs' ys' := by
  obtain ⟨ρ, hbound, hρ⟩ := ready.subclass.2.1 (Order.succ ((μ ⊔ ν) ⊔ #(ι ⊕ κ)))
  have hsmall : (μ ⊔ ν) ⊔ #(ι ⊕ κ) < ρ := (Order.lt_succ _).trans_le hbound
  have hμρ : μ ≤ ρ := le_of_lt (le_sup_left.trans_lt (le_sup_left.trans_lt hsmall))
  have hνρ : ν ≤ ρ := le_of_lt (le_sup_right.trans_lt (le_sup_left.trans_lt hsmall))
  have hsum : #(ι ⊕ κ) < ρ := le_sup_right.trans_lt hsmall
  have hι : #ι < ρ := (mk_le_of_injective (Sum.inl_injective (β := κ))).trans_lt hsum
  have hκ : #κ < ρ := (mk_le_of_injective (Sum.inr_injective (α := ι))).trans_lt hsum
  let a := (ready.canonicalArrow hR hW harr hiso hμ hρ hμρ).asDoubled
  let b := (ready.canonicalArrow hR hW harr hiso hν hρ hνρ).asDoubled
  have hboth : DoubledPairOrbitEq _ _
      (Sum.elim (fun i => a.mapOcc (xs i)) (fun i => a.mapOcc (xs' i)))
      (Sum.elim (fun i => b.mapOcc (ys i)) (fun i => b.mapOcc (ys' i))) := by
    convert h ρ hρ hμρ hνρ hsum using 1 <;> funext i <;> cases i <;> rfl
  obtain ⟨hleft, hright⟩ := DoubledPairOrbitEq.restrict _ _ _ _ hboth
  exact ⟨ready.diagramEq_of_level hR hW harr hiso hμ hν hρ hμρ hνρ xs ys hι hleft,
    ready.diagramEq_of_level hR hW harr hiso hμ hν hρ hμρ hνρ xs' ys' hκ hright⟩

end
end AEC
end

/-! ### From infra_86_working -/
section
namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}
  {DD : DistinguishedData W} {source : Infra84TailData W P DD}
  {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
  (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
  (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)

/-- The scheme with one canonical marked pair at each selected level. -/
noncomputable def Infra86Ready.workingScheme : WorkingScheme K S.doubled where
  eligible := T
  eligible_unbounded := ready.subclass.2.1
  eligible_infinite := fun μ hμ => W.eligible_infinite μ (hR.1 (ready.subclass.1 hμ))
  Object := fun _ _ => PUnit.{u + 1}
  asSystem := fun hμ _ => (ready.canonicalPair hR hμ).asDoubled
  vertex_card := by
    intro μ hμ _ v
    cases v with
    | inl v =>
      exact (W.vertex_card _ _ v).trans (ready.canonicalPair_level hR hμ)
    | inr v =>
      exact (W.vertex_card _ _ v).trans (ready.canonicalPair_level hR hμ)
  template := source.source.data.F
  permitted := fun _ _ f => MarkedPair.doubledPermitted f
  IsStructIso := fun _ _ f => MarkedPair.doubledPermitted f ∧
    ∀ v, Function.Bijective (f.onVertex v)
  isStructIso_bijective := fun _ _ _ h => h.2
  isStructIso_refl := by
    intro μ hμ X
    exact ⟨MarkedPair.doubledPermitted_refl _, fun _ => Function.bijective_id⟩
  structural_iso := fun _ _ _ h => h.1
  comp := fun f g hf hg => MarkedPair.doubledPermitted_comp hf hg
  coherent := fun xy xz yz hxz hyz h => MarkedPair.doubledPermitted_coherent xy xz yz hxz hyz h
  DiagramEq := fun {α μ ν} {hμ hν} _ _ xs ys =>
    ready.diagramEq hR hW harr hiso hμ hν xs ys
  diagram_refl := fun {α μ} {hμ} _ xs => ready.diagramEq_refl hR hW harr hiso hμ xs
  diagram_symm := fun {α μ ν} {hμ hν} _ _ xs ys h =>
    ready.diagramEq_symm hR hW harr hiso hμ hν xs ys h
  diagram_trans := fun {α μ ν ρ} {hμ hν hρ} _ _ _ xs ys zs hxy hyz =>
    ready.diagramEq_trans hR hW harr hiso hμ hν hρ xs ys zs hxy hyz
  diagram_empty := fun {μ ν} {hμ hν} _ _ => ready.diagramEq_empty hR hW harr hiso hμ hν
  diagram_preserved := by
    intro α μ ν hμ hν X Y f hf xs hαμ hαν
    obtain ⟨a, rfl⟩ := hf
    exact ready.diagramEq_preserved hR hW harr hiso hμ hν a xs hαμ hαν
  diagram_reindex := fun {α β μ ν} {hμ hν} _ _ e xs ys =>
    ready.diagramEq_reindex hR hW harr hiso hμ hν e xs ys
  diagram_restrict := fun {α β μ ν} {hμ hν} _ _ xs ys xs' ys' h =>
    ready.diagramEq_restrict hR hW harr hiso hμ hν xs ys xs' ys' h
  diagram_iso := by
    intro α μ hμ X Y xs ys hα
    rw [ready.diagramEq_iff_orbit hR hW harr hiso hμ xs ys hα,
      doubledPairOrbitEq_iff_iso]
    constructor
    · rintro ⟨f, hX, hY, hmatch⟩
      refine ⟨f.asDoubled, ⟨⟨f, rfl⟩, ?_⟩, fun i => (hmatch i).symm⟩
      intro v
      cases v with
      | inl v => exact hX v
      | inr v => exact hY v
    · rintro ⟨f, ⟨⟨a, rfl⟩, hbij⟩, hmatch⟩
      refine ⟨a, fun v => hbij (Sum.inl v), fun v => hbij (Sum.inr v), ?_⟩
      exact fun i => (hmatch i).symm
  diagram_count_bound := by
    intro α
    obtain ⟨B, hB⟩ := ready.diagram_count_bound hR hW harr hiso α
    refine ⟨B, ?_⟩
    intro ι μ hμ X xs hα hdistinct
    exact hB μ hμ xs hα hdistinct

/-- The canonical scheme presents exactly the marked pairs and their arrows. -/
noncomputable def Infra86Ready.markedScheme : MarkedPairScheme W P where
  componentwiseIso := fun _ _ _ => Iff.rfl
  scheme := ready.workingScheme hR hW harr hiso
  pres := fun {μ} {hμ} _ => ready.canonicalPair hR hμ
  pres_level := fun {μ} {hμ} _ => ready.canonicalPair_level hR hμ
  isoX := fun {μ} {hμ} _ v =>
    Language.Equiv.refl K.τ ((W.asSystem (ready.canonicalPair hR hμ).hμ
      (ready.canonicalPair hR hμ).X).obj v).carrier
  isoY := fun {μ} {hμ} _ v =>
    Language.Equiv.refl K.τ ((W.asSystem (ready.canonicalPair hR hμ).hμ
      (ready.canonicalPair hR hμ).Y).obj v).carrier
  isoX_edge := by intros; rfl
  isoY_edge := by intros; rfl
  isoIncl := fun _ _ _ => rfl
  covers := by
    intro M hM
    obtain ⟨a, hX, hY⟩ := ready.canonicalPair_covers hR M hM
    exact ⟨PUnit.unit, a, hX, hY⟩
  permitted_iff := by
    intro μ ν hμ hν X Y f
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, fun _ _ => rfl, fun _ _ => rfl⟩
    · rintro ⟨a, hX, hY⟩
      refine ⟨a, ?_⟩
      apply SystemArrow.ext
      intro v
      cases v with
      | inl v =>
        ext x
        exact hX v x
      | inr v =>
        ext x
        exact hY v x

theorem Infra86Ready.hasMixedDownward :
    HasMixedDownward (ready.workingScheme hR hW harr hiso) := by
  classical
  constructor
  intro μ ν hμ hν X ι occ hle hsize
  obtain ⟨N, m, hlevel, hcover⟩ :=
    ready.small_cover_doubled (hR.1 (ready.subclass.1 hν)) (ready.canonicalPair hR hμ)
      hν (by rw [ready.canonicalPair_level hR hμ]; exact hμ)
      (by rw [ready.canonicalPair_level hR hμ]; exact hle) occ hsize
  subst ν
  obtain ⟨a, haX, haY⟩ := ready.canonicalPair_covers hR N hν
  let f := infra_82_markedComp_general (a.inverse haX haY) m
  refine ⟨PUnit.unit, f.asDoubled, ⟨f, rfl⟩, ?_⟩
  intro i
  obtain ⟨y, hy⟩ := hcover i
  refine ⟨a.asDoubled.mapOcc y, ?_⟩
  change occ i = f.asDoubled.mapOcc (a.asDoubled.mapOcc y)
  rw [MarkedArrow.asDoubled_comp, SystemArrow.mapOcc_comp]
  change occ i = m.asDoubled.mapOcc
    ((a.inverse haX haY).asDoubled.mapOcc (a.asDoubled.mapOcc y))
  rw [a.inverse_mapOcc_left haX haY, hy]

theorem Infra86Ready.isSaturated :
    IsSaturated (ready.workingScheme hR hW harr hiso) := by
  classical
  constructor
  intro μ ν hμ hν α β X Y xs base ext hα hβ hext hdiag
  have hsum : #(α ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ (hR.1 (ready.subclass.1 hμ))) hα hβ
  obtain ⟨τ, hbound, hτ⟩ := ready.subclass.2.1 (μ ⊔ ν)
  have hμτ : μ ≤ τ := le_sup_left.trans hbound
  have hντ : ν ≤ τ := le_sup_right.trans hbound
  let g := (ready.canonicalArrow hR hW harr hiso hν hτ hντ).asDoubled
  let ext' : α ⊕ β → Occurrence K S.doubled (ready.canonicalPair hR hτ).asDoubled :=
    fun i => g.mapOcc (ext i)
  obtain ⟨zs, hzs⟩ := ready.diagramEq_represented hR hW harr hiso hτ hμ ext'
    (hsum.trans_le hμτ) hsum
  have hleft : ready.diagramEq hR hW harr hiso hτ hμ
      (fun i => ext' (Sum.inl i)) (fun i => zs (Sum.inl i)) := by
    apply (ready.diagramEq_restrict hR hW harr hiso hτ hμ
      (fun i => ext' (Sum.inl i)) (fun i => zs (Sum.inl i))
      (fun i => ext' (Sum.inr i)) (fun i => zs (Sum.inr i)) ?_).1
    convert hzs using 1 <;> funext i <;> cases i <;> rfl
  have hbase : ready.diagramEq hR hW harr hiso hμ hμ xs (fun i => zs (Sum.inl i)) := by
    have hlift := ready.diagramEq_canonical_lift hR hW harr hiso hν hτ hντ base
    have hlift' : ready.diagramEq hR hW harr hiso hν hτ base
        (fun i => ext' (Sum.inl i)) := by
      convert hlift using 1
      funext i
      exact congrArg g.mapOcc (hext i)
    exact ready.diagramEq_trans hR hW harr hiso hμ hτ hμ xs
      (fun i => ext' (Sum.inl i)) (fun i => zs (Sum.inl i))
      (ready.diagramEq_trans hR hW harr hiso hμ hν hτ xs base
        (fun i => ext' (Sum.inl i)) hdiag hlift') hleft
  have horb := (ready.diagramEq_iff_orbit hR hW harr hiso hμ xs
    (fun i => zs (Sum.inl i)) hα).mp hbase
  obtain ⟨f, _, _, hf⟩ := (doubledPairOrbitEq_iff_iso _ _ _ _).mp horb
  refine ⟨PUnit.unit, f.asDoubled, zs, ⟨f, rfl⟩, ?_, ?_⟩
  · intro i
    exact (hf i).symm
  · have hlift := ready.diagramEq_canonical_lift hR hW harr hiso hν hτ hντ ext
    exact ready.diagramEq_trans hR hW harr hiso hμ hτ hν zs ext' ext
      (ready.diagramEq_symm hR hW harr hiso hτ hμ ext' zs hzs)
      (ready.diagramEq_symm hR hW harr hiso hν hτ ext ext' hlift)

theorem Infra86Ready.hasChainUnions :
    HasChainUnions (ready.workingScheme hR hW harr hiso) := by
  classical
  constructor
  intro μ hμ I _ _ obj le hle hid hcomp hsize
  let M := ready.canonicalPair hR hμ
  let step : ∀ i j, i ≤ j → MarkedArrow K S W P M M :=
    fun i j h => Classical.choose (hle i j h)
  have hstep : ∀ i j h, (step i j h).asDoubled = le i j h :=
    fun i j h => Classical.choose_spec (hle i j h)
  let C : MarkedChain85 W P μ I := {
    pair := fun _ => M
    level := fun _ => ready.canonicalPair_level hR hμ
    step := step
    id := by
      intro i
      constructor <;> apply SystemArrow.ext <;> intro v
      · exact congrArg (fun f => f.onVertex (Sum.inl v)) ((hstep i i le_rfl).trans (hid i))
      · exact congrArg (fun f => f.onVertex (Sum.inr v)) ((hstep i i le_rfl).trans (hid i))
    comp := by
      intro i j k hij hjk
      have h := (congrArg₂ SystemArrow.comp (hstep i j hij) (hstep j k hjk)).trans
        ((hcomp i j k hij hjk).trans (hstep i k (hij.trans hjk)).symm)
      constructor <;> apply SystemArrow.ext <;> intro v
      · exact congrArg (fun f => f.onVertex (Sum.inl v)) h
      · exact congrArg (fun f => f.onVertex (Sum.inr v)) h
    sizeX := by
      intro v
      obtain ⟨A, hA, hcover⟩ := hsize (Sum.inl v)
      refine ⟨A, hA, ?_⟩
      intro i x
      obtain ⟨p, hp, k, hik, hpk, heq⟩ := hcover i x
      refine ⟨p, hp, k, hik, hpk, ?_⟩
      rw [← hstep, ← hstep] at heq
      exact heq
    sizeY := by
      intro v
      obtain ⟨A, hA, hcover⟩ := hsize (Sum.inr v)
      refine ⟨A, hA, ?_⟩
      intro i x
      obtain ⟨p, hp, k, hik, hpk, heq⟩ := hcover i x
      refine ⟨p, hp, k, hik, hpk, ?_⟩
      rw [← hstep, ← hstep] at heq
      exact heq
  }
  obtain ⟨U, hU, legs, hlegs, hcovX, hcovY, hfac⟩ := ready.unions μ hμ I C
  have hUT : U.μ ∈ T := hU.symm ▸ hμ
  obtain ⟨a, haX, haY⟩ := ready.canonicalPair_covers hR U hUT
  subst μ
  refine ⟨PUnit.unit, (fun i => (infra_82_markedComp_general (legs i) a).asDoubled),
    (fun i => ⟨_, rfl⟩), ?_, ?_, ?_⟩
  · intro i j hij
    apply SystemArrow.ext
    intro v
    cases v with
    | inl v =>
      have h := congrArg (fun f => f.onVertex v) (hlegs i j hij).1
      ext x
      change a.onX.onVertex v ((legs j).onX.onVertex v
        ((le i j hij).onVertex (Sum.inl v) x)) =
          a.onX.onVertex v ((legs i).onX.onVertex v x)
      rw [← hstep i j hij]
      exact congrArg (a.onX.onVertex v) (DFunLike.congr_fun h x)
    | inr v =>
      have h := congrArg (fun f => f.onVertex v) (hlegs i j hij).2
      ext x
      change a.onY.onVertex v ((legs j).onY.onVertex v
        ((le i j hij).onVertex (Sum.inr v) x)) =
          a.onY.onVertex v ((legs i).onY.onVertex v x)
      rw [← hstep i j hij]
      exact congrArg (a.onY.onVertex v) (DFunLike.congr_fun h x)
  · intro v x
    cases v with
    | inl v =>
      obtain ⟨y, rfl⟩ := (haX v).surjective x
      obtain ⟨i, z, rfl⟩ := hcovX v y
      exact ⟨i, z, rfl⟩
    | inr v =>
      obtain ⟨y, rfl⟩ := (haY v).surjective x
      obtain ⟨i, z, rfl⟩ := hcovY v y
      exact ⟨i, z, rfl⟩
  · intro ν hν Z toZ htoZ hcompat hμν
    let b : ∀ i, MarkedArrow K S W P M (ready.canonicalPair hR hν) :=
      fun i => Classical.choose (htoZ i)
    have hb : ∀ i, (b i).asDoubled = toZ i := fun i => Classical.choose_spec (htoZ i)
    have hbcomp : ∀ i j (h : i ≤ j),
        SystemArrow.comp (C.step i j h).onX (b j).onX = (b i).onX ∧
        SystemArrow.comp (C.step i j h).onY (b j).onY = (b i).onY := by
      intro i j h
      have hc := (congrArg₂ SystemArrow.comp (hstep i j h) (hb j)).trans
        ((hcompat i j h).trans (hb i).symm)
      constructor <;> apply SystemArrow.ext <;> intro v
      · exact congrArg (fun f => f.onVertex (Sum.inl v)) hc
      · exact congrArg (fun f => f.onVertex (Sum.inr v)) hc
    obtain ⟨q, hq⟩ := hfac (ready.canonicalPair hR hν) (ready.canonicalPair hR hν).hμ
      (by rw [ready.canonicalPair_level hR hν]; exact hμν) b hbcomp
    let z := infra_82_markedComp_general (a.inverse haX haY) q
    refine ⟨z.asDoubled, ⟨z, rfl⟩, ?_⟩
    intro i
    apply SystemArrow.ext
    intro v
    cases v with
    | inl v =>
      ext x
      have heq := DFunLike.congr_fun (congrArg (fun f => f.onVertex v) (hq i).1) x
      change q.onX.onVertex v ((a.inverse haX haY).onX.onVertex v
        (a.onX.onVertex v ((legs i).onX.onVertex v x))) =
        (toZ i).onVertex (Sum.inl v) x
      exact (congrArg (q.onX.onVertex v) (infra_79s_invArrow_left a.onX haX v _)).trans
        (heq.trans (DFunLike.congr_fun (congrArg (fun f => f.onVertex (Sum.inl v)) (hb i)) x))
    | inr v =>
      ext x
      have heq := DFunLike.congr_fun (congrArg (fun f => f.onVertex v) (hq i).2) x
      change q.onY.onVertex v ((a.inverse haX haY).onY.onVertex v
        (a.onY.onVertex v ((legs i).onY.onVertex v x))) =
        (toZ i).onVertex (Sum.inr v) x
      exact (congrArg (q.onY.onVertex v) (infra_79s_invArrow_left a.onY haY v _)).trans
        (heq.trans (DFunLike.congr_fun (congrArg (fun f => f.onVertex (Sum.inr v)) (hb i)) x))

/-- Exhausting a doubled system by bounded orbit matches exhausts either component. -/
theorem MarkedPair.exhaust_component
    (M : MarkedPair K S W P) (hW : IsWorkingPackage W)
    (B : W.Object M.μ M.hμ)
    (embed : Occurrence K S (W.asSystem M.hμ B) → Occurrence K S.doubled M.asDoubled)
    (hembed : Function.Injective embed)
    (f : SystemArrow K S.doubled M.asDoubled M.asDoubled)
    (partf : SystemArrow K S (W.asSystem M.hμ B) (W.asSystem M.hμ B))
    (part : MarkedArrow K S W P M M →
      SystemArrow K S (W.asSystem M.hμ B) (W.asSystem M.hμ B))
    (hpart : ∀ a, W.permitted (X := B) (Y := B) (part a))
    (hfembed : ∀ x, f.mapOcc (embed x) = embed (partf.mapOcc x))
    (haembed : ∀ a x, a.asDoubled.mapOcc (embed x) = embed ((part a).mapOcc x))
    {α : ℕ → Type u} (xs : ∀ n, α n → Occurrence K S.doubled M.asDoubled)
    (hα : ∀ n, #(α n) < M.μ)
    (hmono : ∀ n, ∃ e : α n → α (n + 1), ∀ i, xs (n + 1) (e i) = xs n i)
    (hcov : ∀ x, ∃ n i, xs n i = x)
    (hmatch : ∀ n, ∃ a : MarkedArrow K S W P M M,
      ∀ i, a.asDoubled.mapOcc (xs n i) = f.mapOcc (xs n i)) :
    W.permitted (X := B) (Y := B) partf := by
  classical
  let idx (n : ℕ) := {i : α n // ∃ x, xs n i = embed x}
  let entries (n : ℕ) (i : idx n) : Occurrence K S (W.asSystem M.hμ B) :=
    Classical.choose i.2
  have hentry : ∀ n (i : idx n), xs n i.1 = embed (entries n i) :=
    fun _ i => Classical.choose_spec i.2
  apply hW.2.2.2.1.exhaustion B B partf entries
  · intro n
    exact (mk_subtype_le _).trans_lt (hα n)
  · intro n
    obtain ⟨e, he⟩ := hmono n
    refine ⟨fun i => ⟨e i.1, ?_⟩, ?_⟩
    · obtain ⟨x, hx⟩ := i.2
      exact ⟨x, (he i.1).trans hx⟩
    · intro i
      apply hembed
      rw [← hentry, ← hentry, he]
  · intro x
    obtain ⟨n, i, hi⟩ := hcov (embed x)
    let j : idx n := ⟨i, x, hi⟩
    refine ⟨n, j, hembed ?_⟩
    exact (hentry n j).symm.trans hi
  · intro n
    obtain ⟨a, ha⟩ := hmatch n
    have hd := W.diagram_preserved B B (part a) (hpart a) (entries n)
      ((mk_subtype_le _).trans_lt (hα n)) ((mk_subtype_le _).trans_lt (hα n))
    have heq : ∀ i : idx n, (part a).mapOcc (entries n i) = partf.mapOcc (entries n i) := by
      intro i
      apply hembed
      rw [← haembed, ← hfembed, ← hentry, ha]
    convert hd using 1
    funext i
    exact (heq i).symm

theorem Infra86Ready.satisfiesExhaustion :
    SatisfiesExhaustion (ready.workingScheme hR hW harr hiso) := by
  classical
  constructor
  intro μ hμ X Y f α xs hα hmono hcov hdiag
  let M := ready.canonicalPair hR hμ
  let inX : Occurrence K S (W.asSystem M.hμ M.X) → Occurrence K S.doubled M.asDoubled :=
    fun x => ⟨Sum.inl x.1, x.2⟩
  let inY : Occurrence K S (W.asSystem M.hμ M.Y) → Occurrence K S.doubled M.asDoubled :=
    fun x => ⟨Sum.inr x.1, x.2⟩
  have hinX : Function.Injective inX := by
    rintro ⟨v, x⟩ ⟨w, y⟩ h
    cases h
    rfl
  have hinY : Function.Injective inY := by
    rintro ⟨v, x⟩ ⟨w, y⟩ h
    cases h
    rfl
  have hαM : ∀ n, #(α n) < M.μ := by
    intro n
    rw [ready.canonicalPair_level hR hμ]
    exact hα n
  have hmatch : ∀ n, ∃ a : MarkedArrow K S W P M M,
      ∀ i, a.asDoubled.mapOcc (xs n i) = f.mapOcc (xs n i) := by
    intro n
    have horb := (ready.diagramEq_iff_orbit hR hW harr hiso hμ (xs n)
      (fun i => f.mapOcc (xs n i)) (hα n)).mp (hdiag n)
    obtain ⟨a, _, _, ha⟩ := (doubledPairOrbitEq_iff_iso _ _ _ _).mp horb
    exact ⟨a, ha⟩
  have hX : W.permitted (X := M.X) (Y := M.X) (MarkedPair.lowerArrow f) :=
    M.exhaust_component hW M.X inX hinX f (MarkedPair.lowerArrow f) (fun a => a.onX)
      (fun a => a.onX_arrow) (fun _ => rfl) (fun _ _ => rfl) xs hαM hmono hcov hmatch
  have hY : W.permitted (X := M.Y) (Y := M.Y) (MarkedPair.upperArrow f) :=
    M.exhaust_component hW M.Y inY hinY f (MarkedPair.upperArrow f) (fun a => a.onY)
      (fun a => a.onY_arrow) (fun _ => rfl) (fun _ _ => rfl) xs hαM hmono hcov hmatch
  have hgrow : ∀ n k, n ≤ k → ∀ i : α n, ∃ j : α k, xs k j = xs n i := by
    intro n k h
    induction h with
    | refl => exact fun i => ⟨i, rfl⟩
    | @step k h ih =>
      intro i
      obtain ⟨j, hj⟩ := ih i
      obtain ⟨e, he⟩ := hmono k
      exact ⟨e j, (he j).trans hj⟩
  haveI : Finite M.bIdx := Finite.of_equiv _ (M.realEq.trans (P.arity _ _)).symm
  letI : Fintype M.bIdx := Fintype.ofFinite _
  let first (i : M.bIdx) := Classical.choose (hcov (inY (M.b i)))
  let firstIdx (i : M.bIdx) := Classical.choose (Classical.choose_spec (hcov (inY (M.b i))))
  have hfirst : ∀ i, xs (first i) (firstIdx i) = inY (M.b i) :=
    fun i => Classical.choose_spec (Classical.choose_spec (hcov (inY (M.b i))))
  let n := Finset.univ.sup first
  have hle : ∀ i, first i ≤ n := fun i => Finset.le_sup (Finset.mem_univ i)
  let markIdx (i : M.bIdx) := Classical.choose (hgrow (first i) n (hle i) (firstIdx i))
  have hmarkIdx : ∀ i, xs n (markIdx i) = inY (M.b i) := fun i =>
    (Classical.choose_spec (hgrow (first i) n (hle i) (firstIdx i))).trans (hfirst i)
  obtain ⟨a, ha⟩ := hmatch n
  have hmarks : ∀ i, (MarkedPair.upperArrow f).mapOcc (M.b i) = M.b (a.markMap i) := by
    intro i
    apply hinY
    have h := ha (markIdx i)
    rw [hmarkIdx] at h
    have hamark : a.onY.mapOcc (M.b i) = M.b (a.markMap i) := a.preserves_mark i
    change f.mapOcc (inY (M.b i)) = inY (M.b (a.markMap i))
    exact h.symm.trans (congrArg inY hamark)
  exact ⟨MarkedPair.markedArrow f hX hY a.markMap hmarks,
    MarkedPair.markedArrow_asDoubled f hX hY a.markMap hmarks⟩

end
end AEC
end

/-! ### From infra_86_positional_coverage -/
section
namespace AEC
section

universe u

open FirstOrder Cardinal

/-- On a common refinement extend the *given* base isomorphism with the exact mark
positions. Replacing it by some other base isomorphism could lose the bounded lower
tuple matched in the diagram-reflection step of Theorem 9.3. -/
theorem infra_82_positional_iso_extension
    {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K]
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} {T : Set Cardinal.{u}}
    (hready : EligibleSubclass W.eligible T) (hW : IsWorkingPackage W)
    (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ (Tpoint Tamalg : Set Cardinal.{u})
      (_hpoint : EligibleSubclass W.eligible Tpoint)
      (_hamalg : EligibleSubclass W.eligible Tamalg),
      Tpoint ⊆ T ∧ Tamalg ⊆ T ∧
      (∀ μ, μ ∈ Tamalg → ∀ hμ : μ ∈ W.eligible, General.AmalgamationAt W hμ) ∧
      (∀ (M N : MarkedPair K S W P), M.μ ∈ Tpoint ∩ Tamalg → M.μ = N.μ →
        ∀ (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
        W.permitted M.X N.X e → (∀ v, Function.Bijective (e.onVertex v)) →
        ∃ a : MarkedArrow K S W P M N, a.onX = e ∧
          a.markMap = M.realEq.trans
            (((P.arity M.hμ M.X).trans (P.arity N.hμ N.X).symm).trans N.realEq.symm) ∧
          ∀ v, Function.Bijective (a.onY.onVertex v)) := by
  obtain ⟨U, hU, pointed⟩ := infra_82_pointed_eligible W P hW harr hiso hcompIso hElig
  obtain ⟨V, hV, hsub, amalg⟩ := infra_82_amalgam_eligible W hW T hready
  refine ⟨U ∩ T, V, hU.inter hready, hV, Set.inter_subset_right, hsub,
    fun μ hμ _ => amalg μ hμ, ?_⟩
  intro M N hμ hl e he hb
  let σ := M.realEq.trans
    (((P.arity M.hμ M.X).trans (P.arity N.hμ N.X).symm).trans N.realEq.symm)
  obtain ⟨ρ, hρ, Z, f, g, hf, hg, sq, vals⟩ :=
    infra_82_mark_type_iso_general hW P hiso M N hl (amalg M.μ hμ.2) e he hb
  have hmark : SameGaloisType (asTuple M.incl M.incl_arrow M.b)
      (infra_82_markOverIso M N e he σ) (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨ρ, hρ, Z, f, g, hf, hg, sq, fun i => ?_⟩
    have hv := vals (σ i)
    change f.mapOcc (M.b (σ.symm (σ i))) = g.mapOcc (N.b (σ i)) at hv
    rw [show σ.symm (σ i) = i from σ.symm_apply_apply i] at hv
    exact hv
  have hι : #(PEmpty.{u + 1}) < M.μ := by
    rw [mk_eq_zero]
    exact aleph0_pos.trans_le (W.eligible_infinite M.μ M.hμ)
  have test := pointed M N e hμ.1.1 (hl ▸ hμ.1.1) hb he σ
    (fun i : PEmpty.{u + 1} => i.elim) (fun i : PEmpty.{u + 1} => i.elim) hι
  obtain ⟨a, haX, haσ, haY, _⟩ := test.mpr
    ⟨fun i => i.elim, infra_82_sgt_pempty_of_marks e he σ hmark⟩
  exact ⟨a, haX, haσ, haY⟩


end
end AEC
end

/-! ### From infra_86_presentation -/
section
namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}
  {DD : DistinguishedData W} {source : Infra84TailData W P DD}
  {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
  (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
  (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)

/-- The retained template value on a well-order of a selected size. -/
noncomputable def Infra86Ready.presentationPair {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I = μ) :
    MarkedPair K S W P :=
  source.source.data.val source.source.vertexLS source.source.boundedArity
    source.source.allDominated I (hI ▸ ready.template_levels hμ)

theorem Infra86Ready.presentationPair_level {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I = μ) :
    (ready.presentationPair hμ I hI).μ = μ := by
  simpa [presentationPair, Template83G.val] using hI

theorem Infra86Ready.presentationIso_exists {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I = μ) :
    ∃ a : MarkedArrow K S W P (ready.presentationPair hμ I hI) (ready.canonicalPair hR hμ),
      (∀ v, Function.Bijective (a.onX.onVertex v)) ∧
      ∀ v, Function.Bijective (a.onY.onVertex v) := by
  apply source.presentIso
  · rw [ready.presentationPair_level hμ I hI]
    exact ready.template_levels hμ
  · rw [ready.presentationPair_level hμ I hI, ready.canonicalPair_level hR hμ]

noncomputable def Infra86Ready.presentationIso {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I = μ) :
    MarkedArrow K S W P (ready.presentationPair hμ I hI) (ready.canonicalPair hR hμ) :=
  Classical.choose (ready.presentationIso_exists hR hμ I hI)

theorem Infra86Ready.presentationIso_bijective {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I = μ) :
    (∀ v, Function.Bijective ((ready.presentationIso hR hμ I hI).onX.onVertex v)) ∧
    (∀ v, Function.Bijective ((ready.presentationIso hR hμ I hI).onY.onVertex v)) :=
  Classical.choose_spec (ready.presentationIso_exists hR hμ I hI)

/-- Identify each value of the retained term template with the canonical pair. -/
noncomputable def Infra86Ready.presentationEquiv {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I = μ)
    (v : S.doubled.Vertex) :
    ((source.source.data.F.present I).obj v).carrier ≃[K.τ]
      ((ready.canonicalPair hR hμ).asDoubled.obj v).carrier := by
  let a := ready.presentationIso hR hμ I hI
  have ha := ready.presentationIso_bijective hR hμ I hI
  cases v with
  | inl v =>
    have e : ((source.source.data.F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
        ((W.asSystem (ready.presentationPair hμ I hI).hμ
          (ready.presentationPair hμ I hI).X).obj v).carrier := by
      exact source.source.data.eX I (hI ▸ ready.template_levels hμ) v
    exact (MarkedPairScheme.equivOfBijective (a.onX.onVertex v) (ha.1 v)).comp e
  | inr v =>
    have e : ((source.source.data.F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
        ((W.asSystem (ready.presentationPair hμ I hI).hμ
          (ready.presentationPair hμ I hI).Y).obj v).carrier := by
      exact source.source.data.eY I (hI ▸ ready.template_levels hμ) v
    exact (MarkedPairScheme.equivOfBijective (a.onY.onVertex v) (ha.2 v)).comp e

theorem Infra86Ready.presentationEquiv_edge {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I = μ)
    {i j : S.doubled.Vertex} (h : S.doubled.specified i j)
    (x : ((source.source.data.F.present I).obj i).carrier) :
    (ready.canonicalPair hR hμ).asDoubled.edge h (ready.presentationEquiv hR hμ I hI i x) =
      ready.presentationEquiv hR hμ I hI j ((source.source.data.F.present I).edge h x) := by
  let a := ready.presentationIso hR hμ I hI
  have hp := source.source.data.hpres I (hI ▸ ready.template_levels hμ)
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change (ready.canonicalPair hR hμ).asDoubled.edge h
          (a.onX.onVertex i (source.source.data.eX I _ i x)) =
        a.onX.onVertex j (source.source.data.eX I _ j ((source.source.data.F.present I).edge h x))
      rw [← hp.2.1 i j h x]
      exact (DFunLike.congr_fun (a.onX.comm h) _).symm
    | inr j =>
      have hij : i = j := h
      subst j
      change (ready.canonicalPair hR hμ).incl.onVertex i
          (a.onX.onVertex i (source.source.data.eX I _ i x)) =
        a.onY.onVertex i (source.source.data.eY I _ i ((source.source.data.F.present I).edge
          (i := Sum.inl i) (j := Sum.inr i) rfl x))
      rw [← hp.1 i x]
      exact (DFunLike.congr_fun (congrArg (fun f => f.onVertex i) a.comm)
        (source.source.data.eX I _ i x)).symm
  | inr i =>
    cases j with
    | inl j => exact False.elim h
    | inr j =>
      change (ready.canonicalPair hR hμ).asDoubled.edge h
          (a.onY.onVertex i (source.source.data.eY I _ i x)) =
        a.onY.onVertex j (source.source.data.eY I _ j ((source.source.data.F.present I).edge h x))
      rw [← hp.2.2 i j h x]
      exact (DFunLike.congr_fun (a.onY.comm h) _).symm

include hW harr hiso in
/-- Substitution along an order embedding is a marked arrow between presentations. -/
theorem Infra86Ready.presentation_arrow
    {μ ν : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T)
    (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I = μ) (hJ : #J = ν)
    (f : I ↪o J) :
    ∃ a : MarkedArrow K S W P (ready.canonicalPair hR hμ) (ready.canonicalPair hR hν),
      ∀ v x, a.asDoubled.onVertex v (ready.presentationEquiv hR hμ I hI v x) =
        ready.presentationEquiv hR hν J hJ v ((source.source.data.F.onOrder f).onVertex v x) := by
  let aI := ready.presentationIso hR hμ I hI
  let aJ := ready.presentationIso hR hν J hJ
  have hbij := ready.presentationIso_bijective hR hμ I hI
  let D := source.toLemma83Data hW harr hiso
  obtain ⟨b, hbX, hbY⟩ :=
    D.arrows I J f (hI ▸ ready.template_levels hμ) (hJ ▸ ready.template_levels hν)
  let a := infra_82_markedComp_general (infra_82_markedComp_general
    (aI.inverse hbij.1 hbij.2) b) aJ
  refine ⟨a, ?_⟩
  intro v x
  cases v with
  | inl v =>
    change aJ.onX.onVertex v (b.onX.onVertex v
        ((aI.inverse hbij.1 hbij.2).onX.onVertex v
          (aI.onX.onVertex v (source.source.data.eX I _ v x)))) =
      aJ.onX.onVertex v (source.source.data.eX J _ v ((source.source.data.F.onOrder f).onVertex _ x))
    have hinv := infra_79s_invArrow_left aI.onX hbij.1 v (source.source.data.eX I _ v x)
    exact congrArg (aJ.onX.onVertex v) ((congrArg (b.onX.onVertex v) hinv).trans (hbX v x))
  | inr v =>
    change aJ.onY.onVertex v (b.onY.onVertex v
        ((aI.inverse hbij.1 hbij.2).onY.onVertex v
          (aI.onY.onVertex v (source.source.data.eY I _ v x)))) =
      aJ.onY.onVertex v (source.source.data.eY J _ v ((source.source.data.F.onOrder f).onVertex _ x))
    have hinv := infra_79s_invArrow_left aI.onY hbij.2 v (source.source.data.eY I _ v x)
    exact congrArg (aJ.onY.onVertex v) ((congrArg (b.onY.onVertex v) hinv).trans (hbY v x))

/-- Term diagrams are natural: amalgamate the two well-orders over the support. -/
theorem Infra86Ready.presentation_natural
    (fs : source.source.data.F.FiniteSupport)
    {μ ν : Cardinal.{u}} (hμ : μ ∈ T) (hν : ν ∈ T)
    (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I = μ) (hJ : #J = ν)
    {α : Type u} (hαμ : #α < μ) (hαν : #α < ν) (v : α → S.doubled.Vertex)
    (t : ∀ i, EMTerm (fs.Lab (v i)) (fs.arity (v i)) I) (U : Set I)
    (hU : ∀ i a, (t i).pos a ∈ U) (ρ : ↥U ↪o J) :
    ready.diagramEq hR hW harr hiso hμ hν
      (fun i => ⟨v i, ready.presentationEquiv hR hμ I hI (v i) (fs.realize (v i) (t i))⟩)
      (fun i => ⟨v i, ready.presentationEquiv hR hν J hJ (v i) (fs.realize (v i)
        ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          fun _ _ h => ρ.strictMono ((t i).increasing h)⟩)⟩) := by
  classical
  obtain ⟨L₀, _, _, F, H, hFH⟩ :=
    exists_wellOrder_amalgam (OrderEmbedding.subtype (fun x : I => x ∈ U)) ρ
  obtain ⟨κ, hbound, hκ⟩ := ready.subclass.2.1 (max #L₀ ℵ₀)
  let L : Type u := L₀ ⊕ₗ κ.ord.ToType
  haveI : Nonempty L := ⟨toLex (Sum.inl (F (Classical.arbitrary I)))⟩
  have hL : #L = κ := by
    change #(L₀ ⊕ κ.ord.ToType) = κ
    rw [mk_sum, lift_id, lift_id, mk_ord_toType]
    exact Cardinal.add_eq_right ((le_max_right _ _).trans hbound)
      ((le_max_left _ _).trans hbound)
  let incl : L₀ ↪o L := OrderEmbedding.ofStrictMono (fun x => toLex (Sum.inl x))
    (fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h)
  let fI := F.trans incl
  let fJ := H.trans incl
  have hμκ : μ ≤ κ := by
    rw [← hI, ← hL]
    exact Cardinal.mk_le_of_injective fI.injective
  have hνκ : ν ≤ κ := by
    rw [← hJ, ← hL]
    exact Cardinal.mk_le_of_injective fJ.injective
  obtain ⟨aI, haI⟩ := ready.presentation_arrow hR hW harr hiso hμ hκ I L hI hL fI
  obtain ⟨aJ, haJ⟩ := ready.presentation_arrow hR hW harr hiso hν hκ J L hJ hL fJ
  let xs : α → Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled :=
    fun i => ⟨v i, ready.presentationEquiv hR hμ I hI (v i) (fs.realize (v i) (t i))⟩
  let ys : α → Occurrence K S.doubled (ready.canonicalPair hR hν).asDoubled :=
    fun i => ⟨v i, ready.presentationEquiv hR hν J hJ (v i) (fs.realize (v i)
      ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
        fun _ _ h => ρ.strictMono ((t i).increasing h)⟩)⟩
  have dI := ready.diagramEq_preserved hR hW harr hiso hμ hκ aI xs hαμ (hαμ.trans_le hμκ)
  have dJ := ready.diagramEq_preserved hR hW harr hiso hν hκ aJ ys hαν (hαν.trans_le hνκ)
  have hmid : (fun i => aI.asDoubled.mapOcc (xs i)) =
      (fun i => aJ.asDoubled.mapOcc (ys i)) := by
    funext i
    change (⟨v i, aI.asDoubled.onVertex (v i)
      (ready.presentationEquiv hR hμ I hI (v i) (fs.realize (v i) (t i)))⟩ :
      Occurrence K S.doubled (ready.canonicalPair hR hκ).asDoubled) =
      ⟨v i, aJ.asDoubled.onVertex (v i) (ready.presentationEquiv hR hν J hJ (v i)
        (fs.realize (v i) ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          fun _ _ h => ρ.strictMono ((t i).increasing h)⟩))⟩
    rw [haI, haJ, fs.realize_map, fs.realize_map]
    congr 3
    refine EMTerm.ext_of_label_eq rfl (fun a => ?_)
    exact congrArg incl (hFH ⟨(t i).pos a, hU i a⟩)
  exact ready.diagramEq_trans hR hW harr hiso hμ hκ hν xs
    (fun i => aI.asDoubled.mapOcc (xs i)) ys dI
    (hmid.symm ▸ ready.diagramEq_symm hR hW harr hiso hν hκ ys
      (fun i => aJ.asDoubled.mapOcc (ys i)) dJ)

theorem Infra86Ready.hasTermPresentations :
    HasTermPresentations (ready.workingScheme hR hW harr hiso) := by
  obtain ⟨fs, _⟩ := infra_84_source_strip_finite_support source hW harr hiso
  constructor
  · exact ⟨fs⟩
  · refine ⟨fs, (fun {μ} hμ I [LinearOrder I] [WellFoundedLT I] [Nonempty I] hI => PUnit.unit),
      (fun {μ} hμ I [LinearOrder I] [WellFoundedLT I] [Nonempty I] hI v =>
        ready.presentationEquiv hR hμ I hI v), ?_, ?_, ?_, ?_⟩
    · intro μ hμ I _ _ _ hI i j h x
      exact ready.presentationEquiv_edge hR hμ I hI h x
    · intro μ ν hμ hν I J _ _ _ _ _ _ hI hJ f
      obtain ⟨a, ha⟩ := ready.presentation_arrow hR hW harr hiso hμ hν I J hI hJ f
      exact ⟨a.asDoubled, ⟨a, rfl⟩, ha⟩
    · intro μ hμ X
      haveI : Nonempty μ.ord.ToType := ready.canonicalIndex_nonempty hR hμ
      refine ⟨μ.ord.ToType, inferInstance, inferInstance, inferInstance, Cardinal.mk_ord_toType μ,
        SystemArrow.refl _, ?_⟩
      exact ⟨MarkedPair.doubledPermitted_refl _, fun _ => Function.bijective_id⟩
    · intro μ ν hμ hν I J _ _ _ _ _ _ hI hJ α hαμ hαν v t U hU ρ
      exact ready.presentation_natural hR hW harr hiso fs hμ hν I J hI hJ
        hαμ hαν v t U hU ρ

end
end AEC
end

/-! ### From infra_86_named_coordinates -/
section
namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}
  {DD : DistinguishedData W} {source : Infra84TailData W P DD}
  {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
  (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
  (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)

/-- The mark coordinates of a canonical pair, read in the order of the assigned tuple. -/
noncomputable def Infra86Ready.canonicalCoordinates {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (i : ULift.{u} (Fin P.n)) : Occurrence K S (W.asSystem (ready.canonicalPair hR hμ).hμ
      (ready.canonicalPair hR hμ).Y) :=
  (ready.canonicalPair hR hμ).b
    (( (ready.canonicalPair hR hμ).realEq.trans
        (P.arity (ready.canonicalPair hR hμ).hμ (ready.canonicalPair hR hμ).X)).symm i.down)

/-- Regard a canonical mark coordinate as an occurrence of the upper copy in the doubled pair. -/
noncomputable def Infra86Ready.doubledCanonicalCoordinate {μ : Cardinal.{u}} (hμ : μ ∈ T)
    (i : ULift.{u} (Fin P.n)) :
    Occurrence K S.doubled (ready.canonicalPair hR hμ).asDoubled :=
  let x := ready.canonicalCoordinates hR hμ i
  ⟨Sum.inr x.1, x.2⟩

/-- A carried canonical tuple and the target's positional tuple are one Galois type over the
target base, with the index equivalence made explicit. -/
private theorem infra86_carried_positional_type
    (M N : MarkedPair K S W P)
    (f : MarkedArrow K S W P M N) (σ : M.bIdx ≃ N.bIdx)
    (h : SameGaloisType
      (asTuple N.incl N.incl_arrow (fun i => N.b (f.markMap i)))
      (asTuple N.incl N.incl_arrow N.b) (Equiv.refl _) σ.symm) :
    SameGaloisType
      (asTuple N.incl N.incl_arrow (fun i => N.b (f.markMap i)))
      (asTuple N.incl N.incl_arrow N.b) σ (Equiv.refl _) := by
  have h' := infra_82_sgt_uncommon_iso_general h
  simpa [asTuple, Equiv.refl_trans, Equiv.symm_symm] using h'

/-- On a further eligible refinement, the raw diagrams of canonical mark coordinates agree.
The refinement simultaneously supports the positional type theorem and the pointed
isomorphism test; no equality of arbitrary mark maps is assumed. -/
theorem Infra86Ready.canonicalCoordinates_diagramEq
    [CategoricalInUnboundedlyMany K]
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (hTA : P.TiedAlongGeneral) :
    ∃ Tcoord, ∃ hcoord : EligibleSubclass W.eligible Tcoord,
      ∃ hcoordSub : Tcoord ⊆ T,
      ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ Tcoord) (hν : ν ∈ Tcoord),
        ready.diagramEq hR hW harr hiso
          (ι := ULift.{u} (Fin P.n))
          (hcoordSub hμ) (hcoordSub hν)
          (fun (i : ULift.{u} (Fin P.n)) => ready.doubledCanonicalCoordinate (hR := hR)
            (hμ := hcoordSub hμ) i)
          (fun (i : ULift.{u} (Fin P.n)) => ready.doubledCanonicalCoordinate (hR := hR)
            (hμ := hcoordSub hν) i) := by
  classical
  let hready : EligibleSubclass W.eligible T := ready.subclass.trans hR
  obtain ⟨Tpoint₀, hTpoint₀, hpointed⟩ :=
    infra_82_pointed_eligible W P hW harr hiso hcompIso hElig
  let Tpoint := Tpoint₀ ∩ T
  have hTpoint : EligibleSubclass W.eligible Tpoint := hTpoint₀.inter hready
  have hpointSub : Tpoint ⊆ T := fun _ h => h.2
  obtain ⟨Tamalg, hTamalg, hamalgSub, hap⟩ :=
    infra_82_amalgam_eligible W hW T hready
  obtain ⟨Tpos, hTpos, hpos⟩ :=
    infra_82_mark_positional_general W P hW hTA T hready
  have hposW : EligibleSubclass W.eligible Tpos := hTpos.trans hready
  let Tcoord := Tpos ∩ Tpoint ∩ Tamalg
  have hcoord : EligibleSubclass W.eligible Tcoord :=
    (hposW.inter hTpoint).inter hTamalg
  have hcoordSub : Tcoord ⊆ T := fun _ hμ => hpointSub hμ.1.2
  refine ⟨Tcoord, hcoord, hcoordSub, ?_⟩
  intro μ ν hμ hν
  obtain ⟨ρ, hsup, hρ⟩ := hcoord.2.1 (μ ⊔ ν)
  have hμρ : μ ≤ ρ := le_sup_left.trans hsup
  have hνρ : ν ≤ ρ := le_sup_right.trans hsup
  let hρT : ρ ∈ T := hpointSub hρ.1.2
  have liftCoord : ∀ {θ} (hθ : θ ∈ Tcoord) (hθρ : θ ≤ ρ),
      ready.diagramEq hR hW harr hiso (hcoordSub hθ) hρT
        (fun i => ready.doubledCanonicalCoordinate (hR := hR)
          (hμ := hcoordSub hθ) i)
        (fun i => ready.doubledCanonicalCoordinate (hR := hR)
          (hμ := hρT) i) := by
    intro θ hθ hθρ
    let hθT := hcoordSub hθ
    let A := ready.canonicalPair hR hθT
    let hρptAm : ρ ∈ Tpoint ∩ Tamalg := ⟨hρ.1.2, hρ.2⟩
    let hρT := hpointSub hρptAm.1
    let N := ready.canonicalPair hR hρT
    let f := ready.canonicalArrow hR hW harr hiso hθT hρT hθρ
    let σpos : A.bIdx ≃ N.bIdx :=
      A.realEq.trans
        (((P.arity A.hμ A.X).trans (P.arity N.hμ N.X).symm).trans N.realEq.symm)
    have hApos : A.μ ∈ Tpos := by
      rw [ready.canonicalPair_level hR hθT]
      exact hθ.1.1
    have hNpos : N.μ ∈ Tpos := by
      rw [ready.canonicalPair_level hR hρT]
      exact hρ.1.1
    have hposArrow := hpos A N f hApos hNpos (by
      rw [ready.canonicalPair_level hR hθT, ready.canonicalPair_level hR hρT]
      exact hθρ)
    have hposType := infra86_carried_positional_type A N f σpos hposArrow
    let qcarry := asTuple N.incl N.incl_arrow (fun i => N.b (f.markMap i))
    have hposAligned := infra_82_sgt_reindex_general hposType N.realEq
    have hreal :
        SameGaloisType qcarry (P.assign N.hμ N.X) (σpos.trans N.realEq)
          (Equiv.refl _) :=
        General.isolation_trans hW
          (hap N.μ (by rw [ready.canonicalPair_level hR hρT]; exact hρptAm.2))
          rfl rfl (P.assign_level N.hμ N.X) hposAligned N.realizes
    let qmark := asTuple N.incl N.incl_arrow N.b
    have hcarryMark :
        SameGaloisType qcarry qmark σpos (Equiv.refl _) := by
      have h := General.isolation_trans hW
        (hap N.μ (by rw [ready.canonicalPair_level hR hρT]; exact hρptAm.2))
        rfl (P.assign_level N.hμ N.X) rfl hreal (SameGaloisType.symm N.realizes)
      have h' := infra_82_sgt_uncommon_iso_general h
      have hcomp : (σpos.trans N.realEq).trans N.realEq.symm = σpos := by
        ext i
        simp
      rw [← hcomp]
      exact h'
    let lifted : MarkedPair K S W P := {
      μ := N.μ
      hμ := N.hμ
      X := N.X
      Y := N.Y
      incl := N.incl
      incl_arrow := N.incl_arrow
      bIdx := A.bIdx
      b := fun i => N.b (f.markMap i)
      realEq := σpos.trans N.realEq
      realizes := hreal
      dominated := fun cIdx c hc =>
        infra_82_isolated_reindex_mark_general N.incl N.incl_arrow f.markMap N.b c
          (N.dominated cIdx c hc)
    }
    have hliftρ : lifted.μ = ρ := by
      rw [show lifted.μ = N.μ by rfl, ready.canonicalPair_level hR hρT]
    have hgal :
        SameGaloisType
          (asTuple lifted.incl lifted.incl_arrow
            (Sum.elim (fun i : PEmpty.{u + 1} => i.elim) lifted.b))
          (markedJointOver lifted N (SystemArrow.refl (W.asSystem N.hμ N.X))
            (W.structural_iso N.X N.X (SystemArrow.refl (W.asSystem N.hμ N.X))
              (W.isStructIso_refl N.X))
            σpos (fun i : PEmpty.{u + 1} => i.elim))
          (Equiv.refl _) (Equiv.refl _) := by
      rcases hcarryMark with ⟨ρ', hρ', top, g₁, g₂, hg₁, hg₂, hcomm, hvalues⟩
      refine ⟨ρ', hρ', top, g₁, g₂, hg₁, hg₂, hcomm, ?_⟩
      intro i
      cases i with
      | inl z => cases z
      | inr j =>
          have hv := hvalues (σpos j)
          change g₁.mapOcc (N.b (f.markMap (σpos.symm (σpos j)))) =
            g₂.mapOcc (N.b (σpos j)) at hv
          rw [Equiv.symm_apply_apply] at hv
          change g₁.mapOcc (N.b (f.markMap j)) =
            g₂.mapOcc (N.b (σpos j))
          exact hv
    have hbase :
        ∀ i (x : Occurrence K S (W.asSystem lifted.hμ lifted.X)),
          (fun j : PEmpty.{u + 1} => j.elim) i = lifted.incl.mapOcc x →
            (fun j : PEmpty.{u + 1} => j.elim) i =
              N.incl.mapOcc ((SystemArrow.refl _).mapOcc x) := by
      intro i
      exact i.elim
    have hιempty : #(PEmpty.{u + 1}) < lifted.μ := by
      rw [mk_eq_zero]
      exact aleph0_pos.trans_le (W.eligible_infinite lifted.μ lifted.hμ)
    have htest := hpointed lifted N (SystemArrow.refl (W.asSystem N.hμ N.X))
      (by rw [hliftρ]; exact hρptAm.1.1)
      (by rw [ready.canonicalPair_level hR hρT]; exact hρptAm.1.1)
      (fun _ => Function.bijective_id) (W.structural_iso N.X N.X
        (SystemArrow.refl (W.asSystem N.hμ N.X)) (W.isStructIso_refl N.X))
      σpos (fun i : PEmpty.{u + 1} => i.elim) (fun i : PEmpty.{u + 1} => i.elim)
      hιempty
    obtain ⟨a, haXeq, haMap, haY, _⟩ := htest.2 ⟨hbase, hgal⟩
    let g : MarkedArrow K S W P N N := {
      onX := a.onX
      onY := a.onY
      onX_arrow := a.onX_arrow
      onY_arrow := a.onY_arrow
      comm := a.comm
      markMap := f.markMap.symm.trans σpos
      preserves_mark := by
        intro j
        have hv := a.preserves_mark (f.markMap.symm j)
        change a.onY.mapOcc (N.b (f.markMap (f.markMap.symm j))) =
          N.b (a.markMap (f.markMap.symm j)) at hv
        rw [Equiv.apply_symm_apply f.markMap j] at hv
        rw [haMap] at hv
        change a.onY.mapOcc (N.b j) = N.b (σpos (f.markMap.symm j)) at hv
        change a.onY.mapOcc (N.b j) =
          N.b ((f.markMap.symm.trans σpos) j)
        exact hv
    }
    have hσcoord (i : ULift.{u} (Fin P.n)) :
        σpos ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down) =
          (N.realEq.trans (P.arity N.hμ N.X)).symm i.down := by
      simp [σpos, Equiv.trans_assoc]
    have hUpperMap : ∀ i : ULift.{u} (Fin P.n),
        g.onY.mapOcc
            (N.toUpper (f.asDoubled.mapOcc
              (ready.doubledCanonicalCoordinate (hR := hR) (hμ := hθT) i))) =
          N.toUpper
            (ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i) := by
      intro i
      change g.onY.mapOcc
          (N.toUpper (f.asDoubled.mapOcc
            (ready.doubledCanonicalCoordinate (hR := hR) (hμ := hθT) i))) =
        N.toUpper
          (ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i)
      rw [f.toUpper_map]
      change g.onY.mapOcc
          (f.onY.mapOcc (A.b ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down))) =
        N.b ((N.realEq.trans (P.arity N.hμ N.X)).symm i.down)
      have hfmark := f.preserves_mark
        ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down)
      change f.onY.mapOcc
          (A.b ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down)) =
        N.b (f.markMap ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down)) at hfmark
      have hgmark := g.preserves_mark
        (f.markMap ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down))
      change g.onY.mapOcc
          (N.b (f.markMap ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down))) =
        N.b (g.markMap (f.markMap ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down)))
        at hgmark
      calc
        _ = g.onY.mapOcc
            (N.b (f.markMap ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down))) := by
              rw [hfmark]
        _ = N.b (g.markMap (f.markMap
            ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down))) := hgmark
        _ = N.b ((N.realEq.trans (P.arity N.hμ N.X)).symm i.down) := by
              congr 1
              simpa [g, Equiv.trans_apply, Equiv.symm_apply_apply] using hσcoord i
    have hOrbit :
        DoubledPairOrbitEq N N
          (fun i => f.asDoubled.mapOcc
            (ready.doubledCanonicalCoordinate (hR := hR) (hμ := hθT) i))
          (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i) := by
      refine ⟨?_, ⟨g.markMap, g, rfl, ?_, ?_, hUpperMap⟩⟩
      · intro i
        have hv :
            (A.b ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down)).1 =
            (N.b ((N.realEq.trans (P.arity N.hμ N.X)).symm i.down)).1 := by
          have h := hUpperMap i
          rw [f.toUpper_map] at h
          simp only [MarkedPair.toUpper, Infra86Ready.doubledCanonicalCoordinate,
            Infra86Ready.canonicalCoordinates] at h
          simpa only [SystemArrow.mapOcc_fst] using congrArg Sigma.fst h
        change Sum.inr
            (A.b ((A.realEq.trans (P.arity A.hμ A.X)).symm i.down)).1 =
          Sum.inr
            (N.b ((N.realEq.trans (P.arity N.hμ N.X)).symm i.down)).1
        exact congrArg Sum.inr hv
      · intro v
        change Function.Bijective (a.onX.onVertex v)
        rw [haXeq]
        exact Function.bijective_id
      · intro v
        change Function.Bijective (a.onY.onVertex v)
        exact haY v
    have hι : #(ULift.{u} (Fin P.n)) < ρ :=
      (Cardinal.lt_aleph0_of_finite (ULift.{u} (Fin P.n))).trans_le
        (W.eligible_infinite ρ (hR.1 (ready.subclass.1 hρT)))
    have hOrbit' :
        DoubledPairOrbitEq N N
          (fun i => f.asDoubled.mapOcc
            (ready.doubledCanonicalCoordinate (hR := hR) (hμ := hθT) i))
          (fun i => (ready.canonicalArrow hR hW harr hiso hρT hρT le_rfl).asDoubled.mapOcc
            (ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i)) := by
      simpa only [ready.canonicalArrow_refl hR hW harr hiso hρT,
        SystemArrow.mapOcc_refl] using hOrbit
    exact ready.diagramEq_of_level hR hW harr hiso hθT hρT hρT
      (by simpa [ready.canonicalPair_level hR hρT] using hθρ)
      le_rfl
      (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hθT) i)
      (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i) hι hOrbit'
  have hleft := liftCoord hμ hμρ
  have hright := liftCoord hν hνρ
  exact ready.diagramEq_trans hR hW harr hiso
    (hcoordSub hμ) hρT (hcoordSub hν)
    (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hcoordSub hμ) i)
    (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i)
    (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hcoordSub hν) i)
    hleft
    (ready.diagramEq_symm hR hW harr hiso (hcoordSub hν) hρT
      (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hcoordSub hν) i)
      (fun i => ready.doubledCanonicalCoordinate (hR := hR) (hμ := hρT) i)
      hright)

private theorem infra86_coordinate_tail_subclass
   {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
   {W : WorkingScheme K S} {Tcoord T : Set Cardinal.{u}}
   (hcoord : EligibleSubclass W.eligible Tcoord) (hcoordSub : Tcoord ⊆ T)
   (μ0 : Cardinal.{u}) :
   EligibleSubclass T (eligibleTail Tcoord μ0) := by
 let hself : EligibleSubclass Tcoord Tcoord :=
   ⟨fun _ h => h, hcoord.2.1, hcoord.2.2⟩
 have htail := hself.tail μ0
 exact ⟨htail.1.trans hcoordSub, htail.2.1, htail.2.2⟩

/-- Pack the ordered coordinate diagram into Section 5's name-preserving working scheme. -/
noncomputable def Infra86Ready.namedCoordinateScheme
   [CategoricalInUnboundedlyMany K] {Tcoord : Set Cardinal.{u}}
   (hcoord : EligibleSubclass W.eligible Tcoord) {μ0 : Cardinal.{u}}
   (hμ0 : μ0 ∈ Tcoord) (hcoordSub : Tcoord ⊆ T) :
   WorkingScheme K S.doubled :=
 let raw := ready.workingScheme hR hW harr hiso
 let Tnamed := eligibleTail Tcoord μ0
 let hTnamed := infra86_coordinate_tail_subclass hcoord hcoordSub μ0
 let root : raw.Object μ0 (hcoordSub hμ0) := PUnit.unit
 raw.namedWorkingScheme root (ready.doubledCanonicalCoordinate hR (hcoordSub hμ0))
   Tnamed hTnamed
   ((Cardinal.lt_aleph0_of_finite (ULift.{u} (Fin P.n))).trans_le
     (W.eligible_infinite μ0 (hcoord.1 hμ0)))
   (fun μ hμ => hμ.2)
   (fun μ hμ => raw.eligible_infinite μ (hTnamed.1 hμ))

/-- Every level above the root in the coordinate tail has its canonical named realization. -/
noncomputable def Infra86Ready.namedCanonicalObject
   [CategoricalInUnboundedlyMany K] {Tcoord : Set Cardinal.{u}}
   (hcoord : EligibleSubclass W.eligible Tcoord) {μ0 : Cardinal.{u}}
   (hμ0 : μ0 ∈ Tcoord) (hcoordSub : Tcoord ⊆ T)
   (hcoords :
     ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ Tcoord) (hν : ν ∈ Tcoord),
       ready.diagramEq hR hW harr hiso (hcoordSub hμ) (hcoordSub hν)
         (fun i => ready.doubledCanonicalCoordinate hR (hcoordSub hμ) i)
         (fun i => ready.doubledCanonicalCoordinate hR (hcoordSub hν) i))
   {μ : Cardinal.{u}} (hμ : μ ∈ eligibleTail Tcoord μ0) :
   WorkingScheme.NamedObject (ready.workingScheme hR hW harr hiso)
     PUnit.unit (ready.doubledCanonicalCoordinate hR (hcoordSub hμ0)) μ
     ((infra86_coordinate_tail_subclass hcoord hcoordSub μ0).1 hμ) where
 base := PUnit.unit
 names := fun i =>
   ready.doubledCanonicalCoordinate hR
     (hcoordSub hμ.1) i
 realizes :=
   hcoords hμ0 hμ.1

/-- The positional scheme itself is a working package with the Section 5 fixed-prefix
template. Changing the template does not change its named objects, arrows or diagrams. -/
theorem Infra86Ready.namedCoordinate_package
    [CategoricalInUnboundedlyMany K] {Tcoord : Set Cardinal.{u}}
    (hcoord : EligibleSubclass W.eligible Tcoord) {μ0 : Cardinal.{u}}
    (hμ0 : μ0 ∈ Tcoord) (hsub : Tcoord ⊆ T) :
    let V := ready.namedCoordinateScheme hR hW harr hiso hcoord hμ0 hsub
    ∃ (I₀ : Type u) (_ : LinearOrder I₀) (_ : Nonempty I₀),
      IsWorkingPackage (V.withTemplate (V.template.withFixedSupport I₀)) := by
  intro V
  let raw := ready.workingScheme hR hW harr hiso
  have hw : IsWorkingPackage raw :=
    ⟨ready.hasChainUnions hR hW harr hiso, ready.hasMixedDownward hR hW harr hiso,
      ready.isSaturated hR hW harr hiso, ready.satisfiesExhaustion hR hW harr hiso,
      ready.hasTermPresentations hR hW harr hiso⟩
  let root : raw.Object μ0 (hsub hμ0) := PUnit.unit
  let c := ready.doubledCanonicalCoordinate hR (hsub hμ0)
  let ht := infra86_coordinate_tail_subclass hcoord hsub μ0
  have hb := (Cardinal.lt_aleph0_of_finite (ULift.{u} (Fin P.n))).trans_le
    (W.eligible_infinite μ0 (hcoord.1 hμ0))
  have hinf (μ) (hμ : μ ∈ eligibleTail Tcoord μ0) := raw.eligible_infinite μ (ht.1 hμ)
  obtain ⟨I, lo, ne, pres⟩ := raw.hasTermPresentations_named hw root c _ ht hb
    (fun _ h => h.2) hinf
  have core : IsWorkingPackageCore V := raw.isWorkingPackageCore_namedWorkingScheme hw
    root c _ ht hb (fun _ h => h.2) hinf
  exact ⟨I, lo, ne, isWorkingPackage_of_core (V.isWorkingPackageCore_withTemplate _ core) pres⟩

/-- On the canonical named objects, permission is exactly the existence of a marked arrow
with the prescribed position map. Even with repeated values we can *choose* this map; it
need not be the map of every raw arrow inducing the same doubled system arrow. -/
theorem Infra86Ready.namedCanonical_permitted_iff
    [CategoricalInUnboundedlyMany K] {Tcoord : Set Cardinal.{u}}
    (hcoord : EligibleSubclass W.eligible Tcoord) {μ0 : Cardinal.{u}}
    (hμ0 : μ0 ∈ Tcoord) (hsub : Tcoord ⊆ T)
    (hcoords : ∀ {μ ν} (hμ : μ ∈ Tcoord) (hν : ν ∈ Tcoord),
      ready.diagramEq hR hW harr hiso (hsub hμ) (hsub hν)
        (ready.doubledCanonicalCoordinate hR (hsub hμ))
        (ready.doubledCanonicalCoordinate hR (hsub hν)))
    {μ ν} (hμ : μ ∈ eligibleTail Tcoord μ0) (hν : ν ∈ eligibleTail Tcoord μ0)
    (f : SystemArrow K S.doubled (ready.canonicalPair hR (hsub hμ.1)).asDoubled
      (ready.canonicalPair hR (hsub hν.1)).asDoubled) :
    let M := ready.canonicalPair hR (hsub hμ.1)
    let N := ready.canonicalPair hR (hsub hν.1)
    let obj := fun {κ} (hκ : κ ∈ eligibleTail Tcoord μ0) =>
      ready.namedCanonicalObject hR hW harr hiso hcoord hμ0 hsub hcoords hκ
    WorkingScheme.NamedPermitted (obj hμ) (obj hν) f ↔
      ∃ a : MarkedArrow K S W P M N, a.asDoubled = f ∧
        a.markMap = (M.realEq.trans (P.arity M.hμ M.X)).trans
          (N.realEq.trans (P.arity N.hμ N.X)).symm := by
  intro M N obj
  let eM := M.realEq.trans (P.arity M.hμ M.X)
  let eN := N.realEq.trans (P.arity N.hμ N.X)
  let up (Q : MarkedPair K S W P) (o : Occurrence K S (W.asSystem Q.hμ Q.Y)) :
      Occurrence K S.doubled Q.asDoubled := ⟨Sum.inr o.1, o.2⟩
  constructor
  · rintro ⟨⟨a, rfl⟩, hn⟩
    have hmark (i : M.bIdx) : a.onY.mapOcc (M.b i) = N.b (eN.symm (eM i)) := by
      have h := congrArg N.toUpper (hn ⟨eM i⟩).symm
      change a.onY.mapOcc (M.b (eM.symm (eM i))) = N.b (eN.symm (eM i)) at h
      simpa only [Equiv.symm_apply_apply] using h
    exact ⟨{ a with markMap := eM.trans eN.symm, preserves_mark := hmark }, rfl, rfl⟩
  · rintro ⟨a, rfl, ha⟩
    refine ⟨⟨a, rfl⟩, fun i => ?_⟩
    have h := a.preserves_mark (eM.symm i.down)
    change a.onY.mapOcc (M.b (eM.symm i.down)) = N.b (a.markMap (eM.symm i.down)) at h
    change a.markMap = eM.trans eN.symm at ha
    rw [ha, Equiv.trans_apply, Equiv.apply_symm_apply] at h
    exact congrArg (up N) h.symm

/-- Choose one chart to the canonical pair for each named realization. In these charts,
even mixed permitted arrows are precisely the positional marked arrows. The charts are
chosen before the arrow, so the same chart works for every arrow incident to an object. -/
theorem Infra86Ready.namedCoordinate_charts
    [CategoricalInUnboundedlyMany K] {Tcoord : Set Cardinal.{u}}
    (hcoord : EligibleSubclass W.eligible Tcoord) {μ0 : Cardinal.{u}}
    (hμ0 : μ0 ∈ Tcoord) (hsub : Tcoord ⊆ T)
    (hcoords : ∀ {μ ν} (hμ : μ ∈ Tcoord) (hν : ν ∈ Tcoord),
      ready.diagramEq hR hW harr hiso (hsub hμ) (hsub hν)
        (ready.doubledCanonicalCoordinate hR (hsub hμ))
        (ready.doubledCanonicalCoordinate hR (hsub hν))) :
    let V := ready.namedCoordinateScheme hR hW harr hiso hcoord hμ0 hsub
    let can := fun {μ} (hμ : μ ∈ V.eligible) =>
      ready.namedCanonicalObject hR hW harr hiso hcoord hμ0 hsub hcoords hμ
    ∃ chart : ∀ {μ} (hμ : μ ∈ V.eligible) (X : V.Object μ hμ),
        SystemArrow K S.doubled (V.asSystem hμ X) (V.asSystem hμ (can hμ)),
      (∀ μ (hμ : μ ∈ V.eligible) X, V.IsStructIso X (can hμ) (chart hμ X)) ∧
      ∀ {μ ν} (hμ : μ ∈ V.eligible) (hν : ν ∈ V.eligible)
        (X : V.Object μ hμ) (Y : V.Object ν hν) (f : SystemArrow K _
          (V.asSystem hμ X) (V.asSystem hν Y)),
        let M := ready.canonicalPair hR (hsub hμ.1)
        let N := ready.canonicalPair hR (hsub hν.1)
        V.permitted X Y f ↔ ∃ a : MarkedArrow K S W P M N,
          a.markMap = (M.realEq.trans (P.arity M.hμ M.X)).trans
            (N.realEq.trans (P.arity N.hμ N.X)).symm ∧
          (chart hμ X).comp a.asDoubled = f.comp (chart hν Y) := by
  intro V can
  have charts {μ} (hμ : μ ∈ V.eligible) (X : V.Object μ hμ) :
      ∃ c : SystemArrow K _ (V.asSystem hμ X) (V.asSystem hμ (can hμ)),
        V.IsStructIso X (can hμ) c := by
    have hb := (Cardinal.lt_aleph0_of_finite (ULift.{u} (Fin P.n))).trans_le
      (V.eligible_infinite μ hμ)
    obtain ⟨c, hc, _⟩ := WorkingScheme.exists_namedPermitted_iso X (can hμ) hb
    exact ⟨c, hc⟩
  let chart {μ} (hμ : μ ∈ V.eligible) (X : V.Object μ hμ) := (charts hμ X).choose
  have hc {μ} (hμ : μ ∈ V.eligible) (X : V.Object μ hμ) :
      V.IsStructIso X (can hμ) (chart hμ X) := (charts hμ X).choose_spec
  refine ⟨fun hμ X => chart hμ X, fun _ hμ X => hc hμ X, ?_⟩
  intro μ ν hμ hν X Y f M N
  let c := chart hμ X
  let d := chart hν Y
  have pc := V.structural_iso X (can hμ) c (hc hμ X)
  have pd := V.structural_iso Y (can hν) d (hc hν Y)
  have bc := V.isStructIso_bijective X (can hμ) c (hc hμ X)
  let inv := infra_79s_invArrow c bc
  have pi : V.permitted (can hμ) X inv := by
    apply V.coherent inv (SystemArrow.refl _) c (V.structural_iso _ _ _ (V.isStructIso_refl _)) pc
    intro v
    ext x
    exact infra_79s_invArrow_right c bc v x
  have law := ready.namedCanonical_permitted_iff hR hW harr hiso hcoord hμ0 hsub hcoords hμ hν
  constructor
  · intro hf
    let g := inv.comp (f.comp d)
    obtain ⟨a, ha, he⟩ := (law g).mp (V.comp _ _ pi (V.comp _ _ hf pd))
    refine ⟨a, he, ?_⟩
    rw [ha]
    apply SystemArrow.ext
    intro v
    ext x
    change d.onVertex v (f.onVertex v (inv.onVertex v (c.onVertex v x))) =
      d.onVertex v (f.onVertex v x)
    rw [infra_79s_invArrow_left c bc]
  · rintro ⟨a, he, hs⟩
    have pa : V.permitted (hμ := hμ) (hν := hν) (can hμ) (can hν) a.asDoubled :=
      (law _).mpr ⟨a, rfl, he⟩
    apply V.coherent f (c.comp a.asDoubled) d (V.comp _ _ pc pa) pd
    intro v
    exact congrArg (fun z => z.onVertex v) hs.symm

end
end AEC
end
