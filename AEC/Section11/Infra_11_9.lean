module

public import AEC.Section11.Theorem119
public import AEC.Section11.Infra_11_5_a
public import AEC.Section11.Infra_11_4_b
public import AEC.Section10.Infra_10_5_a
public import AEC.Section11.Claim1112
public import AEC.Section11.Claim1113
public import AEC.Section11.PointedSystem
public import AEC.Section10.Results
public import AEC.Section4.Prop43BAF
public import AEC.Section11.Infra_11_12
public import AEC.Section11.Infra_11_11_b
public import AEC.Section11.Claim1112Bounded
public import AEC.Section11.Claim1110Pos
public import AEC.Section11.Lemma114
public import AEC.Section11.Lemma114Support
public import AEC.Section10.Infra_10_10_s0
public import AEC.Section11.Infra_11_7_Part2
public import AEC.Section11.Infra_11_10_s1
public import AEC.Section11.Infra_11_13
public import AEC.Section11.GLShape
public import AEC.Section11.Lemma115
public import AEC.Section10.Infra_10_6_b
public import AEC.Section2.DirectedLimit

@[expose] public section
/-! ### From infra_11_9_first_step -/
section
/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), first assertion, next axis
- excerpt: aec.tex 4551 "Suppose the second assertion is known for all shapes on fewer axes. For a
  shape with last-axis description L', apply the first assertion for L to its lower layers and then
  the second assertion for L to its upper layers. The pieces added at labels in Q are exactly the
  pieces bearing labels s ∪ {k} in L'. Prescribe their given bijections, and prescribe the empty
  maps at the other labels. This produces the desired isomorphism of the two-layer systems by
  Lemma 11.5. If an auxiliary root basis has been chosen, replace the target root basis by its
  image under the prescribed root isomorphism; Lemma 11.4 permits that replacement without changing
  any prescribed nonroot piece. Thus the first assertion at the next number of axes follows from
  the preceding second assertion."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A system re-pieced by a witnessing partition of the same size is again a pointed system
uniform at `μ` with the same copies (Lemma 11.4). -/
def infra_11_9_repiecePointed {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {Z : GeometricSystem K n L} (PZ : Z.IsPointed D)
    (P : ∀ s, s ∈ L → Set (Z.vertex s).carrier) (hP : Z.IsWitnessingPartition P) :
    (Z.repiece P).IsPointed D where
  copy := PZ.copy
  copy_strong := PZ.copy_strong
  copy_delta := PZ.copy_delta
  root_diagram := PZ.root_diagram
  copy_comm := PZ.copy_comm
  inP_eq t := by
    show PointClosureOf (Z.indep t) _ = _
    rw [← hP.2.2 t, PZ.inP_eq]
    rfl
  indep_eq := PZ.indep_eq
  piece_disjoint := hP.1
  piece_indep F hF hsub := (PZ.indep_eq _ F).mp (hP.2.1 F hF hsub)

/-- Equal sets are equivalent as types. -/
def infra_11_9_setEq {α : Type u} {s t : Set α} (h : s = t) : s ≃ t := h ▸ Equiv.refl _

@[simp] theorem infra_11_9_setEq_apply {α : Type u} {s t : Set α} (h : s = t) (x : s) :
    (infra_11_9_setEq h x).1 = x.1 := by
  subst h; rfl

theorem infra_11_9_first_step (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L Q : Set (Finset (Fin n))} (hL : Admissible n L)
    (hQ : Q ⊆ L) (hup : UpwardClosed L Q) (T : Set Cardinal.{u})
    (hT : EligibleSubclass Set.univ T)
    (h : ∀ μ ∈ T, ClassifyExtend D n L μ ∧ ClassifyAmalgam D n L μ) :
    ∃ T', EligibleSubclass T T' ∧ ∀ μ ∈ T', ClassifyExtend D (n + 1) (extendFamily n L Q) μ := by
  classical
  have hL' : Admissible (n + 1) (extendFamily n L Q) := Admissible.step hL hQ hup
  obtain ⟨θ1, hsplit⟩ := infra_11_5_split K D hD hls0 hL
  obtain ⟨θ2, hrep⟩ := infra_11_4_replace_root K D hD hls0 hL'
  have hTt := hT.tail (θ1 ⊔ θ2 ⊔ D.lam0)
  refine ⟨eligibleTail T (θ1 ⊔ θ2 ⊔ D.lam0), ⟨fun μ hμ => hμ.1, hTt.2.1, hTt.2.2⟩, ?_⟩
  rintro μ ⟨hμT, hμ⟩ Z Z' PZ PZ' hZ hZ' e0 he0 e
  simp only [sup_le_iff] at hμ
  obtain ⟨⟨hμ1, hμ2⟩, hμ0⟩ := hμ
  obtain ⟨hExt, hAm⟩ := h μ hμT
  have hcard' : ∀ t, D.lam0 ≤ Model.card (Z'.vertex t) := infra_11_5_card_vertex hL' hZ' hμ0
  have hcard : ∀ t, D.lam0 ≤ Model.card (Z.vertex t) := infra_11_5_card_vertex hL' hZ hμ0
  have h0L : (∅ : Finset (Fin (n + 1))) ∈ extendFamily n L Q := hL'.empty_mem
  -- Replace the target root basis by the image of the source root basis (aec.tex 4480).
  set B : Set (Z'.vertex ∅).carrier := e0 '' Z.piece ∅ h0L with hB
  have hW := hrep μ hμ2 Z Z' PZ PZ' hZ hZ' e0 he0
  set Z'' := Z'.repiece (Z'.rootReplaced B) with hZ''
  let PZ'' : Z''.IsPointed D := infra_11_9_repiecePointed PZ' _ hW
  have hroot : ∀ (hs : (∅ : Finset (Fin (n + 1))) ∈ extendFamily n L Q),
      Z'.rootReplaced B ∅ hs = B := fun hs => by
    simp [GeometricSystem.rootReplaced]
  have hnonroot : ∀ s (hs : s ∈ extendFamily n L Q), s ≠ ∅ →
      Z'.rootReplaced B s hs = Z'.piece s hs := fun s hs h0 => by
    simp [GeometricSystem.rootReplaced, h0]
  have hZ''u : Z''.UniformAt μ := by
    refine ⟨hZ'.1, fun s hs => ?_⟩
    show #(Z'.rootReplaced B s hs) = μ
    by_cases h0 : s = ∅
    · subst h0
      rw [hroot, hB, Cardinal.mk_image_eq e0.injective, Z.piece_card]; exact hZ.2 _ _
    · rw [hnonroot s hs h0, Z'.piece_card]; exact hZ'.2 _ _
  -- Split both systems into their two layers (Lemma 11.5).
  obtain ⟨PX, PY, hPXc, hPYc, hXu, hYu, f, hf, hfP, hfC, -, -⟩ := hsplit μ hμ1 Q hQ hup Z PZ hZ
  obtain ⟨PX'', PY'', hPXc'', hPYc'', hXu'', hYu'', f'', hf'', hfP'', hfC'', -, -⟩ :=
    hsplit μ hμ1 Q hQ hup Z'' PZ'' hZ''u
  -- First assertion for `L` on the lower layers.
  have hcu0 : ∀ s : Finset (Fin n), s ≠ ∅ → castUp n s ≠ ∅ := fun s hs e' =>
    hs (Finset.map_eq_empty.mp e')
  let eX : ∀ s (hs : s ∈ L), s ≠ ∅ → (Z.lowerLayer hL).piece s hs ≃ (Z''.lowerLayer hL).piece s hs :=
    fun s hs h0 => (e (castUp n s) (castUp_mem_extendFamily hs) (hcu0 s h0)).trans
      (infra_11_9_setEq (hnonroot _ _ (hcu0 s h0)).symm)
  obtain ⟨φ, hφbij, hφ0, hφe⟩ := hExt _ _ PX PX'' hXu hXu'' e0
    (fun a => by rw [hPXc, hPXc'']; exact he0 a) eX
  -- `φ` carries the chosen pieces onto the chosen pieces.
  have hφpiece : ∀ s (hs : s ∈ L),
      φ.onVertex s '' (Z.lowerLayer hL).piece s hs = (Z''.lowerLayer hL).piece s hs := by
    intro s hs
    by_cases h0 : s = ∅
    · subst h0
      show φ.onVertex ∅ '' Z.piece ∅ (castUp_mem_extendFamily hs) =
        Z'.rootReplaced B ∅ (castUp_mem_extendFamily hs)
      refine Eq.trans ?_ (hroot (castUp_mem_extendFamily hs)).symm
      exact Set.image_congr (fun x _ => hφ0 x)
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hφe s hs h0 ⟨x, hx⟩]; exact (eX s hs h0 ⟨x, hx⟩).2
      · intro hy
        obtain ⟨x, hx⟩ := (eX s hs h0).surjective ⟨y, hy⟩
        refine ⟨x.1, x.2, ?_⟩
        rw [hφe s hs h0 x, hx]
  have hφindep : ∀ t (S : Set ((Z.lowerLayer hL).vertex t).carrier),
      (Z.lowerLayer hL).indep t S ↔ (Z''.lowerLayer hL).indep t (φ.onVertex t '' S) := by
    intro t S
    rw [PX.indep_eq, PX''.indep_eq]
    exact pointIndep_map_iff K D hD _ _ _ _ (φ.onVertex t) ((Z.lowerLayer hL).inK t)
      ((Z''.lowerLayer hL).inK t) (PX.copy_strong t) (φ.onVertex_strong t) (φ.pointed t)
      (hcard _) hls0 S
  let φG : GeometricArrow K (Z.lowerLayer hL) (Z''.lowerLayer hL) :=
    { onVertex := φ.onVertex
      onVertex_strong := φ.onVertex_strong
      comm := φ.comm
      extends_piece := fun s hs => (hφpiece s hs).subset
      indep_image := hφindep }
  obtain ⟨fZ, hfZ⟩ := GeometricArrow.exists_comp K _ _ _ φG f''
  have hfZP : fZ.IsPointed PX PY'' := by
    intro t
    ext a
    rw [hfZ]
    simp only [Language.Embedding.comp_apply]
    have h1 := DFunLike.congr_fun (φ.pointed t) a
    have h2 := DFunLike.congr_fun (hfP'' t) a
    simp only [Language.Embedding.comp_apply] at h1 h2
    show f''.onVertex t (φ.onVertex t (PX.copy t a)) = PY''.copy t a
    rw [h1, h2]
  have hfZC : IsPieceExtension fZ (fun s hs => Z''.upperComplement s hs) := by
    intro s hs
    have himg : fZ.onVertex s '' (Z.lowerLayer hL).piece s hs =
        f''.onVertex s '' (Z''.lowerLayer hL).piece s hs := by
      rw [← hφpiece s hs, Set.image_image]
      exact Set.image_congr (fun x _ => by rw [hfZ]; rfl)
    rw [himg]; exact hfC'' s hs
  -- Prescribed bijections of the complementary pieces.
  have hwl0 : ∀ s : Finset (Fin n), withLast n s ≠ ∅ := fun s e' =>
    by simpa [e'] using last_mem_withLast n s
  let eC : ∀ s (hs : s ∈ L), Z.upperComplement s hs ≃ Z''.upperComplement s hs := fun s hs =>
    if hq : s ∈ Q then
      (infra_11_9_setEq (by ext y; exact ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨hq, hy⟩⟩)).trans
        ((e (withLast n s) (withLast_mem_extendFamily hq) (hwl0 s)).trans
          (infra_11_9_setEq (by
            ext y
            constructor
            · intro hy
              exact ⟨hq, by
                show y ∈ Z'.rootReplaced B _ _
                rw [hnonroot _ _ (hwl0 s)]; exact hy⟩
            · rintro ⟨hq', hy⟩
              have hy' : y ∈ Z'.rootReplaced B _ _ := hy
              rw [hnonroot _ _ (hwl0 s)] at hy'
              exact hy')))
    else
      { toFun := fun x => absurd x.2.1 hq
        invFun := fun x => absurd x.2.1 hq
        left_inv := fun x => absurd x.2.1 hq
        right_inv := fun x => absurd x.2.1 hq }
  obtain ⟨g, hgP, hgbij, hgf, hge⟩ := hAm _ _ _ PX PY PY'' hXu hYu hYu'' f fZ hfP hfZP
    (fun s hs => Z.upperComplement s hs) (fun s hs => Z''.upperComplement s hs) hfC hfZC eC
  -- Glue the two layers (Lemma 11.5 on maps).
  obtain ⟨hG, hGc, hGw⟩ := infra_11_5_maps K hL hQ Z Z'' φG g
    (by
      intro s
      ext x
      have := hgf s x
      rw [hf s, hfZ s, Language.Embedding.comp_apply, hf'' s] at this
      exact this)
    (by
      rintro s hs _ ⟨y, hy, rfl⟩
      rw [hge s hs ⟨y, hy⟩]; exact (eC s hs ⟨y, hy⟩).2)
  -- The glued map is an isomorphism of `G_{L'}` (Definition 11.1 arrow, aec.tex 4338).
  have hpt : ∀ t, (hG.onVertex t).comp (PZ.copy t) = PZ'.copy t := by
    intro t
    rcases infra_11_5_label_rep t with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · ext c
      have e2 := DFunLike.congr_fun (φ.pointed a) c
      rw [hPXc, hPXc''] at e2
      exact (DFunLike.congr_fun (hGc a) _).trans e2
    · ext c
      have e2 := DFunLike.congr_fun (hgP a) c
      rw [hPYc, hPYc''] at e2
      exact (DFunLike.congr_fun (hGw a) _).trans e2
  refine ⟨{
    onVertex := hG.onVertex
    onVertex_strong := hG.onVertex_strong
    comm := hG.comm
    pointed := hpt
    extends_witness := ⟨Z.piece, Z'.rootReplaced B, PZ.piece_witnessing, hW,
      fun s hs => hG.extends_piece s hs⟩ }, ?_, ?_, ?_⟩
  · intro t
    rcases infra_11_5_label_rep t with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · show Function.Bijective (hG.onVertex (castUp n a))
      rw [hGc a]; exact hφbij a
    · show Function.Bijective (hG.onVertex (withLast n a))
      rw [hGw a]; exact hgbij a
  · intro x
    show hG.onVertex (castUp n ∅) x = e0 x
    rw [hGc ∅]; exact hφ0 x
  · intro s hs hs0 x
    rcases infra_11_5_label_rep s with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have ha : a ∈ L := by
        rcases mem_extendFamily.mp hs with ⟨b, hb, e'⟩ | ⟨b, hb, e'⟩
        · rw [← toOld_castUp a, e', toOld_castUp]; exact hb
        · exact absurd (e' ▸ last_mem_withLast n b) (last_not_mem_castUp n a)
      have ha0 : a ≠ ∅ := fun h' => hs0 (by rw [h']; rfl)
      show hG.onVertex (castUp n a) x.1 = _
      rw [hGc a]
      exact (hφe a ha ha0 x).trans (infra_11_9_setEq_apply _ _)
    · have hq : a ∈ Q := by
        rcases mem_extendFamily.mp hs with ⟨b, hb, e'⟩ | ⟨b, hb, e'⟩
        · exact absurd (e' ▸ last_mem_withLast n a) (last_not_mem_castUp n b)
        · rw [← toOld_withLast a, e', toOld_withLast]; exact hb
      show hG.onVertex (withLast n a) x.1 = _
      rw [hGw a]
      refine (hge a (hQ hq) ⟨x.1, hq, x.2⟩).trans ?_
      have haL : a ∈ L := Set.mem_of_subset_of_mem hQ hq
      have hx : infra_11_9_setEq (s := Z.upperComplement a haL)
          (t := Z.piece (withLast n a) (withLast_mem_extendFamily hq))
          (by ext y; exact ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨hq, hy⟩⟩) ⟨x.1, hq, x.2⟩ = x :=
        Subtype.ext (infra_11_9_setEq_apply _ _)
      simp only [eC, hq, dite_true]
      show ((infra_11_9_setEq _) ((e (withLast n a) (withLast_mem_extendFamily hq) (hwl0 a))
        ((infra_11_9_setEq (s := Z.upperComplement a haL)
          (t := Z.piece (withLast n a) (withLast_mem_extendFamily hq)) _)
          ⟨x.1, hq, x.2⟩))).1 = _
      exact (infra_11_9_setEq_apply _ _).trans
        (congrArg (fun y => (e (withLast n a) (withLast_mem_extendFamily hq) (hwl0 a) y).1) hx)

end
end AEC
end

/-! ### From infra_11_9_first_zero -/
section
/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), first assertion, no axes
- excerpt: aec.tex 4549 "On no axes, the first assertion is exactly the assertion that a prescribed
  isomorphism of the root models is an isomorphism of the systems."
- route: the only vertex is `∅`; `e_∅` is the map, the image of the root piece is a witnessing
  basis of `Y_∅` (`pointIndep_map_iff`, `PointClosureOf.image`, above `lam0`: aec.tex 4316 "All
  model sizes exceed the threshold of Corollary 10.10").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Over no axes every label is `∅`. -/
theorem infra_11_9_fin0_eq_empty (t : Finset (Fin 0)) : t = ∅ := Subsingleton.elim _ _

theorem infra_11_9_fin0_sub (t : Finset (Fin 0)) : t ⊆ ∅ := fun a _ => a.elim0

/-- The vertex map at `t` over no axes: through the root by the inclusions, `e_∅` at the root. -/
def infra_11_9_zeroMap {K : AbstractElementaryClass.{u}} {L : Set (Finset (Fin 0))}
    (X Y : GeometricSystem K 0 L) (e0 : (X.vertex ∅).carrier ≃[K.τ] (Y.vertex ∅).carrier)
    (t : Finset (Fin 0)) : Language.Embedding K.τ (X.vertex t).carrier (Y.vertex t).carrier :=
  (Y.le (Finset.empty_subset t)).comp (e0.toEmbedding.comp (X.le (infra_11_9_fin0_sub t)))


theorem infra_11_9_first_zero (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ClassifyExtend D 0 ({∅} : Set (Finset (Fin 0))) μ := by
  have infra_11_9_zeroMap_empty {K : AbstractElementaryClass.{u}} {L : Set (Finset (Fin 0))}
      (X Y : GeometricSystem K 0 L) (e0 : (X.vertex ∅).carrier ≃[K.τ] (Y.vertex ∅).carrier)
      (x : (X.vertex ∅).carrier) : infra_11_9_zeroMap X Y e0 ∅ x = e0 x := by
    have hX : X.le (infra_11_9_fin0_sub ∅) = Language.Embedding.refl K.τ _ := X.le_refl ∅
    have hY : Y.le (Finset.empty_subset (∅ : Finset (Fin 0))) = Language.Embedding.refl K.τ _ :=
      Y.le_refl ∅
    simp [infra_11_9_zeroMap, hX, hY]
  classical
  -- Levels: all `μ ≥ λ₀` (aec.tex 4316 "All model sizes exceed the threshold").
  have hUniv : EligibleSubclass (Set.univ : Set Cardinal.{u}) Set.univ :=
    ⟨subset_rfl, fun κ => ⟨κ, le_rfl, trivial⟩, ⟨fun _ _ _ => trivial⟩⟩
  refine ⟨eligibleTail Set.univ D.lam0, hUniv.tail _, ?_⟩
  rintro μ ⟨-, hμ⟩ X Y PX PY hX hY e0 he0 e
  set f := infra_11_9_zeroMap X Y e0 with hf_def
  have hf0 : ∀ x, f ∅ x = e0 x := fun x => by rw [hf_def]; exact infra_11_9_zeroMap_empty X Y e0 x
  -- Strongness of the root isomorphism.
  have he0s : K.Strong e0.toEmbedding := by
    simpa using K.transport_strong (Language.Embedding.refl K.τ _) e0 (K.strong_refl _ (X.inK ∅))
  have hfs : ∀ t, K.Strong (f t) := fun t =>
    K.strong_trans _ _ (K.strong_trans _ _ (X.le_strong _) he0s) (Y.le_strong _)
  -- Vertex maps are bijective (only the root).
  have hbij : ∀ t, Function.Bijective (f t) := by
    intro t
    obtain rfl := infra_11_9_fin0_eq_empty t
    have : ⇑(f ∅) = ⇑e0 := funext hf0
    rw [this]; exact e0.bijective
  have hcomm : ∀ {s t : Finset (Fin 0)} (h : s ⊆ t),
      (f t).comp (X.le h) = (Y.le h).comp (f s) := by
    intro s t h
    obtain rfl := infra_11_9_fin0_eq_empty s
    obtain rfl := infra_11_9_fin0_eq_empty t
    have hX : X.le h = Language.Embedding.refl K.τ _ := X.le_refl ∅
    have hY : Y.le h = Language.Embedding.refl K.τ _ := Y.le_refl ∅
    rw [hX, hY]; ext x; simp
  have hpt : ∀ t, (f t).comp (PX.copy t) = PY.copy t := by
    intro t
    obtain rfl := infra_11_9_fin0_eq_empty t
    ext a
    simp only [Language.Embedding.comp_apply]
    rw [hf0]; exact he0 a
  -- Every vertex has size at least `λ₀`: it contains the root piece of size `μ`.
  have hcardX : ∀ t, D.lam0 ≤ Model.card (X.vertex t) := by
    intro t
    obtain rfl := infra_11_9_fin0_eq_empty t
    have h1 : #(X.piece ∅ (Set.mem_singleton _)) = μ := by
      rw [X.piece_card]; exact hX.2 _ _
    have h2 : #(X.piece ∅ (Set.mem_singleton _)) ≤ Model.card (X.vertex ∅) :=
      Cardinal.mk_set_le _
    exact hμ.trans (h1 ▸ h2)
  -- Independence is preserved and reflected along each vertex map (Theorem 10.5 transfer).
  have hpres : ∀ t (S : Set (X.vertex t).carrier), X.indep t S ↔ Y.indep t (f t '' S) := by
    intro t S
    rw [PX.indep_eq, PY.indep_eq]
    exact pointIndep_map_iff K D hD _ _ _ _ (f t) (X.inK t) (Y.inK t) (PX.copy_strong t)
      (hfs t) (hpt t) (hcardX t) hls0 S
  -- Points are preserved and reflected.
  have hinP : ∀ t, Y.inP t = f t '' X.inP t := by
    intro t
    ext y
    rw [PY.inP_eq, PX.inP_eq]
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := (hbij t).2 y
      refine ⟨x, ?_, rfl⟩
      obtain rfl := infra_11_9_fin0_eq_empty t
      have hinv : (e0.symm.toEmbedding).comp (f ∅) = Language.Embedding.refl K.τ _ := by
        ext z; simp [hf0]
      have hs : K.Strong e0.symm.toEmbedding := by
        simpa using K.transport_strong (Language.Embedding.refl K.τ _) e0.symm
          (K.strong_refl _ (Y.inK ∅))
      have hc : e0.symm.toEmbedding.comp (PY.copy ∅) = PX.copy ∅ := by
        rw [← hpt ∅, ← Language.Embedding.comp_assoc, hinv]; rfl
      have := point_image K D hD _ _ (PY.copy ∅) (PX.copy ∅) e0.symm.toEmbedding (Y.inK ∅)
        (X.inK ∅) (PY.copy_strong ∅) hs hc hy
      simpa [hf0] using this
    · rintro ⟨x, hx, rfl⟩
      exact point_image K D hD _ _ (PX.copy t) (PY.copy t) (f t) (X.inK t) (Y.inK t)
        (PX.copy_strong t) (hfs t) (hpt t) hx
  refine ⟨{
    onVertex := f
    onVertex_strong := hfs
    comm := hcomm
    pointed := hpt
    extends_witness := ⟨X.piece, fun s hs => f s '' X.piece s hs, PX.piece_witnessing, ?_,
      fun s hs => subset_rfl⟩ }, hbij, infra_11_9_zeroMap_empty X Y e0, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro s hs t ht hst
      exact absurd ((Set.mem_singleton_iff.mp hs).trans (Set.mem_singleton_iff.mp ht).symm) hst
    · intro F hF hsub
      have hF' : F = f Finset.univ '' (f Finset.univ ⁻¹' F) :=
        (Set.image_preimage_eq F (hbij _).2).symm
      rw [hF', ← hpres]
      apply PX.indep_eq _ _ |>.mpr
      refine PX.piece_indep _ (hF.preimage ((hbij _).1.injOn)) ?_
      intro x hx
      obtain ⟨s, hs, z, ⟨w, hw, rfl⟩, hz⟩ := hsub hx
      refine ⟨s, hs, w, hw, (hbij _).1 ?_⟩
      have := DFunLike.congr_fun (hcomm (Finset.subset_univ s)) w
      simp only [Language.Embedding.comp_apply] at this
      rw [this, hz]
    · intro t
      have hset : {y | ∃ s, ∃ hs : s ∈ ({∅} : Set (Finset (Fin 0))), ∃ hst : s ⊆ t, ∃ z,
            z ∈ f s '' X.piece s hs ∧ Y.le hst z = y} = f t '' X.lower t := by
        ext y
        constructor
        · rintro ⟨s, hs, hst, z, ⟨w, hw, rfl⟩, rfl⟩
          refine ⟨X.le hst w, ⟨s, hs, hst, w, hw, rfl⟩, ?_⟩
          have := DFunLike.congr_fun (hcomm hst) w
          simpa only [Language.Embedding.comp_apply] using this
        · rintro ⟨x, ⟨s, hs, hst, w, hw, rfl⟩, rfl⟩
          refine ⟨s, hs, hst, f s w, ⟨w, hw, rfl⟩, ?_⟩
          have := DFunLike.congr_fun (hcomm hst) w
          simpa only [Language.Embedding.comp_apply] using this.symm
      rw [hset, hinP, X.span_lower]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact PointClosureOf.image (f t) (hbij t).1 (hpres t) hx
      · intro hy
        obtain ⟨x, rfl⟩ := (hbij t).2 y
        refine ⟨x, ?_, rfl⟩
        -- reflect along the inverse of `e_∅`
        obtain rfl := infra_11_9_fin0_eq_empty t
        have hpres' : ∀ S : Set (Y.vertex ∅).carrier,
            Y.indep ∅ S ↔ X.indep ∅ (e0.symm '' S) := by
          intro S
          rw [hpres ∅ (e0.symm '' S), Set.image_image]
          simp [hf0]
        have := PointClosureOf.image (e0.symm : (Y.vertex ∅).carrier → (X.vertex ∅).carrier)
          e0.symm.injective hpres' hy
        rw [Set.image_image] at this
        simpa [hf0] using this
  · intro s hs hs0
    exact absurd (Set.mem_singleton_iff.mp hs) hs0

end
end AEC
end

/-! ### From infra_11_9_sc_categorical -/
section
/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:548
- step: the first assertion with a root isomorphism gives categoricity of G_L at the level.
- excerpt: aec.tex 4413 "In particular G_L is categorical at these levels."
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15). The chosen nonroot pieces of two systems uniform at μ both have cardinality μ, so bijections between them exist. Proved (Dec 15): apply the first assertion to e_∅ and such bijections.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_9_sc_categorical (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) {n : ℕ} {L : Set (Finset (Fin n))} {μ : Cardinal.{u}}
    (h1 : ClassifyExtend D n L μ)
    (hroot : ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
      X.UniformAt μ → Y.UniformAt μ →
      ∃ e0 : (X.vertex ∅).carrier ≃[K.τ] (Y.vertex ∅).carrier,
        ∀ a, e0 (PX.copy ∅ a) = PY.copy ∅ a) :
    GLCategoricalAt D n L μ := by
  intro X Y PX PY hX hY
  obtain ⟨e0, he0⟩ := hroot X Y PX PY hX hY
  have hcard : ∀ s (hs : s ∈ L), #(X.piece s hs) = #(Y.piece s hs) := fun s hs => by
    rw [X.piece_card, Y.piece_card, hX.2 s hs, hY.2 s hs]
  let e : ∀ s (hs : s ∈ L), s ≠ ∅ → X.piece s hs ≃ Y.piece s hs := fun s hs _ =>
    Classical.choice (Cardinal.eq.mp (hcard s hs))
  obtain ⟨f, hbij, -, -⟩ := h1 X Y PX PY hX hY e0 he0 e
  exact ⟨f, hbij⟩

end
end AEC
end

/-! ### From infra_11_9_sc_defs -/
section
/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:868-875
- step: the definitions of the back-and-forth: the second assertion read on objects of G_L, and its invariant (a common subextension of the two targets).
- excerpt: aec.tex 4492 "Identify the two bases with X, and keep the prescribed bijections of all complementary pieces. ... Construct alternating isomorphisms between subextensions of the two targets. Initially use id_X. Maintain the invariant that the complementary pieces in each current subextension are subsets of the specified target pieces, and that the current isomorphism agrees with their prescribed bijections."
- note: definition, not a hole. REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15). INTERPRETATION: the current isomorphism between subextensions U1 ⊆ Y and U2 ⊆ Z is recorded as one object U of G_L with arrows U → Y and U → Z over X (U2 is the image of U → Z, and the isomorphism is the composite U1 ≅ U ≅ U2); its complementary pieces over X go into the specified pieces CY and CZ, matched by e.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))}

/-- The second assertion of Theorem 11.9 at one level, for objects of the scheme `G_L` with
their own faces (aec.tex 4492 "Identify the two bases with X"). -/
def infra_11_9_SchemeAmalgam (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) : Prop :=
  ∀ (X Y Z : W.Object μ hμ)
    (sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z)),
    W.permitted (X := X) (Y := Y) sfY → W.permitted (X := X) (Y := Z) sfZ →
    ∀ (fY : GeometricArrow K (Gd.G X) (Gd.G Y)) (fZ : GeometricArrow K (Gd.G X) (Gd.G Z)),
      fY.IsPointed (Gd.P X) (Gd.P Y) → fZ.IsPointed (Gd.P X) (Gd.P Z) →
      SchemeFacesAgree fY sfY (Gd.F X) (Gd.F Y) → SchemeFacesAgree fZ sfZ (Gd.F X) (Gd.F Z) →
      ∀ (CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier)
        (CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier),
        IsPieceExtension fY CY → IsPieceExtension fZ CZ →
        ∀ (e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs),
          ∃ g : GeometricArrow K (Gd.G Y) (Gd.G Z), g.IsPointed (Gd.P Y) (Gd.P Z) ∧
            (∀ t, Function.Bijective (g.onVertex t)) ∧
            (∀ t x, g.onVertex t (fY.onVertex t x) = fZ.onVertex t x) ∧
            ∀ s (hs : s ∈ L) (y : CY s hs), g.onVertex s y.1 = (e s hs y).1

/-- A stage of the back-and-forth (aec.tex 4492 "Maintain the invariant"): an object `U` of
`G_L` over `X` with arrows into both targets over `X`; the complementary pieces `C` of `X → U`
go into the specified pieces `CY`, `CZ`, and the two images of each are matched by `e`. -/
structure infra_11_9_Stage (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Z : W.Object μ hμ} (sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z))
    (fY : GeometricArrow K (Gd.G X) (Gd.G Y)) (fZ : GeometricArrow K (Gd.G X) (Gd.G Z))
    (CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier)
    (CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier)
    (e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs) where
  U : W.Object μ hμ
  sxu : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ U)
  hxu : W.permitted (X := X) (Y := U) sxu
  xu : GeometricArrow K (Gd.G X) (Gd.G U)
  xu_pointed : xu.IsPointed (Gd.P X) (Gd.P U)
  xu_faces : SchemeFacesAgree xu sxu (Gd.F X) (Gd.F U)
  suy : SystemArrow K S (W.asSystem hμ U) (W.asSystem hμ Y)
  huy : W.permitted (X := U) (Y := Y) suy
  uy : PointedSystemMap (Gd.P U) (Gd.P Y)
  uy_faces : SchemeFacesAgreeP uy suy (Gd.F U) (Gd.F Y)
  suz : SystemArrow K S (W.asSystem hμ U) (W.asSystem hμ Z)
  huz : W.permitted (X := U) (Y := Z) suz
  uz : PointedSystemMap (Gd.P U) (Gd.P Z)
  uz_faces : SchemeFacesAgreeP uz suz (Gd.F U) (Gd.F Z)
  comp_y : SystemArrow.comp sxu suy = sfY
  comp_z : SystemArrow.comp sxu suz = sfZ
  geo_y : ∀ t x, uy.onVertex t (xu.onVertex t x) = fY.onVertex t x
  geo_z : ∀ t x, uz.onVertex t (xu.onVertex t x) = fZ.onVertex t x
  C : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier
  hC : IsPieceExtension xu C
  C_y : ∀ s (hs : s ∈ L) x, x ∈ C s hs → uy.onVertex s x ∈ CY s hs
  C_z : ∀ s (hs : s ∈ L) x, x ∈ C s hs → uz.onVertex s x ∈ CZ s hs
  C_e : ∀ s (hs : s ∈ L) x (hx : x ∈ C s hs),
    (e s hs ⟨uy.onVertex s x, C_y s hs x hx⟩).1 = uz.onVertex s x

/-- The later stage `B` extends the earlier stage `A`: the coherent isomorphisms agree
(aec.tex 4496 "these countably many coherent isomorphisms"). -/
def infra_11_9_Stage.Le {Gd : GLSchemeData W D n L} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Z : W.Object μ hμ} {sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z)}
    {fY : GeometricArrow K (Gd.G X) (Gd.G Y)} {fZ : GeometricArrow K (Gd.G X) (Gd.G Z)}
    {CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier}
    {CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier}
    {e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs}
    (A B : infra_11_9_Stage Gd sfY sfZ fY fZ CY CZ e) : Prop :=
  ∀ t (a : ((Gd.G A.U).vertex t).carrier), ∃ b : ((Gd.G B.U).vertex t).carrier,
    B.uy.onVertex t b = A.uy.onVertex t a ∧ B.uz.onVertex t b = A.uz.onVertex t a

end
end AEC
end

/-! ### From infra_11_9_sc_root_card -/
section
/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:9-11
- step: the root of a pointed system uniform at a level above the threshold of Corollary 10.10 has size the level.
- excerpt: aec.tex 4316 "All model sizes exceed the threshold of Corollary 10.10. ... At an eligible uniform level µ, all vertices have size µ."; 4146 "for every pointed model M with ‖M‖ > λ, |P(M)| = rk(P(M)) = ‖M‖".
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_sc_root_iso` (Dec 15). The root piece `H_∅` is a basis of `P(X_∅)` (Definition 11.1, equation (12) at t = ∅), of size µ, so the rank clause of Corollary 10.10 gives `‖X_∅‖ = µ` (the `n = 0` case is `infra_11_10_zero_card`). Proved Dec 15.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_11_9_sc_exhaust -/
section
/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:867-870
- step: countable exhaustion of a target by bounded lists.
- excerpt: aec.tex 4492 "Choose countable exhaustions of the two targets by bounded lists; these exist because the eligible level µ has cofinality ω and there are only finitely many vertex sorts."
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15). Every vertex of an object at μ has cardinality μ (WorkingScheme.vertex_card). Proved (Dec 15): the occurrences of the face form a set of size μ (finitely many vertices of size μ), and exists_countable_set_exhaustion (Section 4) splits it into countably many sets of size below μ.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))}

theorem infra_11_9_sc_exhaust (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} (hcof : Ordinal.cof μ.ord = ℵ₀) (Y : W.Object μ hμ) :
    ∃ (ι : ℕ → Type u) (d : ∀ k, ι k → Σ t : Finset (Fin n), ((Gd.G Y).vertex t).carrier),
      (∀ k, #(ι k) < μ) ∧ ∀ t (y : ((Gd.G Y).vertex t).carrier), ∃ k i, d k i = ⟨t, y⟩ := by
  classical
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hv : ∀ t, #((Gd.G Y).vertex t).carrier = μ := by
    intro t
    have h1 := W.vertex_card hμ Y ((Gd.F Y).vertex.symm t)
    have e1 := (Gd.F Y).carrier ((Gd.F Y).vertex.symm t)
    rw [Equiv.apply_symm_apply] at e1
    rw [← Cardinal.mk_congr e1]
    exact h1
  have hX : #(Σ t : Finset (Fin n), ((Gd.G Y).vertex t).carrier) = μ := by
    rw [Cardinal.mk_sigma]
    simp only [hv, Cardinal.sum_const, Cardinal.lift_uzero]
    have hfin : Cardinal.lift.{u} #(Finset (Fin n)) < ℵ₀ := by
      rw [Cardinal.lift_lt_aleph0]
      exact Cardinal.lt_aleph0_of_finite _
    refine Cardinal.mul_eq_right hinf (hfin.le.trans hinf) ?_
    rw [Ne, Cardinal.lift_eq_zero, Cardinal.mk_eq_zero_iff, not_isEmpty_iff]
    exact ⟨∅⟩
  obtain ⟨A, hAk, -, hAc⟩ := exists_countable_set_exhaustion hX hinf hcof
  refine ⟨fun k => ↥(A k), fun k i => i.1, hAk, fun t y => ?_⟩
  obtain ⟨k, hk⟩ := hAc ⟨t, y⟩
  exact ⟨k, ⟨_, hk⟩, rfl⟩

end
end AEC
end

/-! ### From infra_11_9_sc_forth -/
section
/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:877-888
- step: a forth step: the next bounded list of the first target is taken into a larger stage.
- excerpt: aec.tex 4494 "At a forth step, apply Claim 11.12 over the current subextension on the first side to include the next bounded list and to use only remaining specified coordinates. Its new complementary list is bounded. The corresponding coordinates on the second side are jointly fresh over its current subextension. Claim 11.13, transported by the current isomorphism, embeds the enlarged subextension into the second target over that isomorphism and realizes their prescribed matching. Its image is the next subextension there. The span identities show that its complementary pieces are exactly the specified images of the new pieces, so the invariant is preserved."
- note: Proved (Dec 15): Claim 11.12 over the stage object U (Q := CY) gives U' with the next list and new pieces `extra`; their e-images on the Z side are jointly fresh over U (they avoid the image of U's pieces by the stage's matching and the injectivity of e); Claim 11.13 along the stage's arrow U → Z embeds U' into Z matching them; the new stage has pieces g''C ∪ extra. REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))}

theorem infra_11_9_sc_forth
    (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hlam : D.lam0 ≤ μ)
    {X Y Z : W.Object μ hμ} {sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z)}
    {fY : GeometricArrow K (Gd.G X) (Gd.G Y)} {fZ : GeometricArrow K (Gd.G X) (Gd.G Z)}
    {CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier}
    {CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier}
    {e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs}
    (hfY : fY.IsPointed (Gd.P X) (Gd.P Y)) (hfZ : fZ.IsPointed (Gd.P X) (Gd.P Z))
    (hCY : IsPieceExtension fY CY) (hCZ : IsPieceExtension fZ CZ)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T) (hμT : μ ∈ T)
    (hchosen : ChosenRankCost K S W Gd T hT) (hembed : ComplementsEmbed K S W Gd T hT)
    (hω : ℵ₀ < μ)
    (A : infra_11_9_Stage Gd sfY sfZ fY fZ CY CZ e) {ι : Type u}
    (d : ι → Σ t : Finset (Fin n), ((Gd.G Y).vertex t).carrier) (hd : #ι < μ) :
    ∃ B : infra_11_9_Stage Gd sfY sfZ fY fZ CY CZ e, A.Le B ∧
      ∀ i, ∃ x, B.uy.onVertex (d i).1 x = (d i).2 := by
  classical
  -- every vertex of an object at μ has size μ ≥ λ₀
  have hLV : ∀ V : W.Object μ hμ, (Gd.G V).LargeVertices D := by
    intro V t
    have h1 := W.vertex_card hμ V ((Gd.F V).vertex.symm t)
    have e1 := (Gd.F V).carrier ((Gd.F V).vertex.symm t)
    rw [Equiv.apply_symm_apply] at e1
    have h2 : Model.card ((Gd.G V).vertex t) = μ := (Cardinal.mk_congr e1).symm.trans h1
    rw [h2]
    exact hlam
  -- the stage's arrows carry pieces into pieces
  have hpieceY : ∀ s hs, A.uy.onVertex s '' (Gd.G A.U).piece s hs ⊆ (Gd.G Y).piece s hs := by
    rintro s hs _ ⟨y, hy, rfl⟩
    rw [← (A.hC s hs).2] at hy
    rcases hy with ⟨x0, hx0, rfl⟩ | hy
    · rw [A.geo_y]
      exact fY.extends_piece s hs ⟨x0, hx0, rfl⟩
    · rw [← (hCY s hs).2]
      exact Or.inr (A.C_y s hs y hy)
  have hpieceZ : ∀ s hs, A.uz.onVertex s '' (Gd.G A.U).piece s hs ⊆ (Gd.G Z).piece s hs := by
    rintro s hs _ ⟨y, hy, rfl⟩
    rw [← (A.hC s hs).2] at hy
    rcases hy with ⟨x0, hx0, rfl⟩ | hy
    · rw [A.geo_z]
      exact fZ.extends_piece s hs ⟨x0, hx0, rfl⟩
    · rw [← (hCZ s hs).2]
      exact Or.inr (A.C_z s hs y hy)
  -- Claim 11.12 over the current subextension, inside the specified pieces
  obtain ⟨U', sg, hsg, sh, hsh, g, h', extra, ⟨hcomp, hgfaces, hhfaces, hgp, hhg, hext⟩, hcov,
      hsize, hextra⟩ :=
    hchosen μ hμT A.U Y A.suy A.huy A.uy A.uy_faces (Gd.G Y).piece (Gd.P Y).piece_witnessing
      hpieceY d hd
  have hhg' : ∀ t x, h'.onVertex t (g.onVertex t x) = A.uy.onVertex t x := fun t x => by
    rw [← hhg t]; rfl
  -- the new complementary pieces go into the remaining specified pieces of Y
  have hextraCY : ∀ s hs x, x ∈ extra s hs → h'.onVertex s x ∈ CY s hs := by
    intro s hs x hx
    obtain ⟨hxY, hxU⟩ := hextra s hs ⟨x, hx, rfl⟩
    rw [← (hCY s hs).2] at hxY
    rcases hxY with ⟨x0, hx0, hx0e⟩ | hxY
    · exfalso
      refine hxU ⟨A.xu.onVertex s x0, A.xu.extends_piece s hs ⟨x0, hx0, rfl⟩, ?_⟩
      rw [A.geo_y, hx0e]
    · exact hxY
  -- the enumeration of the new complementary pieces
  let ι' := Σ s : {s : Finset (Fin n) // s ∈ L}, ↥(extra s.1 s.2)
  let label : ι' → Finset (Fin n) := fun i => i.1.1
  let active : ∀ i, label i ∈ L := fun i => i.1.2
  let b : ∀ i, ((Gd.G U').vertex (label i)).carrier := fun i => i.2.1
  have hbx : ∀ i, b i ∈ extra (label i) (active i) := fun i => i.2.2
  have hι' : #ι' < μ := lt_of_le_of_lt ((Cardinal.lift_id #ι').symm.trans_le hsize) (max_lt hd hω)
  have hEnum : EnumeratesComplements g label active b := by
    refine ⟨⟨extra, fun s hs => (hext s hs).1, fun s hs => (hext s hs).2, hbx, ?_⟩, ?_⟩
    · intro s hs x hx
      exact ⟨⟨⟨s, hs⟩, ⟨x, hx⟩⟩, rfl, rfl⟩
    · rintro ⟨⟨s, hs⟩, ⟨x, hx⟩⟩ ⟨⟨s', hs'⟩, ⟨x', hx'⟩⟩ heq
      simp only [Sigma.mk.inj_iff] at heq
      obtain ⟨rfl, heq⟩ := heq
      simp only [heq_eq_eq] at heq
      subst heq
      rfl
  -- their prescribed images in Z
  let c : ∀ i, ((Gd.G Z).vertex (label i)).carrier := fun i =>
    (e (label i) (active i) ⟨h'.onVertex (label i) (b i), hextraCY _ _ _ (hbx i)⟩).1
  have hcZ : ∀ i, c i ∈ CZ (label i) (active i) := fun i => (e _ _ _).2
  obtain ⟨uzG, huzGp, huzGv⟩ := PointedSystemMap.exists_geometricArrow hD hls0 A.uz (hLV A.U) hpieceZ
  have huzGfaces : SchemeFacesAgree uzG A.suz (Gd.F A.U) (Gd.F Z) := fun v => by
    obtain ⟨hv, hx⟩ := A.uz_faces v
    exact ⟨hv, fun x => by rw [hx, huzGv]⟩
  -- they are jointly fresh over the current subextension on the Z side
  have hfresh : JointlyFreshIndexed uzG label active c := by
    refine ⟨⟨fun s hs => (Gd.G Z).piece s hs \ uzG.onVertex s '' (Gd.G A.U).piece s hs,
      fun s hs => Set.disjoint_sdiff_right, fun s hs => ?_, fun i => ⟨?_, ?_⟩⟩, ?_⟩
    · refine Set.union_sdiff_cancel ?_
      rw [huzGv]
      exact hpieceZ s hs
    · rw [← (hCZ _ _).2]
      exact Or.inr (hcZ i)
    · rintro ⟨w, hw, hwc⟩
      rw [huzGv] at hwc
      rw [← (A.hC _ _).2] at hw
      rcases hw with ⟨x0, hx0, rfl⟩ | hw
      · rw [A.geo_z] at hwc
        exact Set.disjoint_left.mp ((hCZ _ _).1) ⟨x0, hx0, hwc⟩ (hcZ i)
      · have h1 : (e (label i) (active i) ⟨A.uy.onVertex _ w, A.C_y _ _ w hw⟩).1 = c i :=
          (A.C_e _ _ w hw).trans hwc
        have h2 := Subtype.ext_iff.mp ((e (label i) (active i)).injective (Subtype.ext h1))
        simp only at h2
        rw [← hhg'] at h2
        have h3 := (h'.onVertex _).injective h2
        exact Set.disjoint_left.mp ((hext _ _).1)
          ⟨w, by rw [← (A.hC _ _).2]; exact Or.inr hw, h3⟩ (hbx i)
    · rintro ⟨⟨s, hs⟩, ⟨x, hx⟩⟩ ⟨⟨s', hs'⟩, ⟨x', hx'⟩⟩ hij
      simp only [Sigma.mk.inj_iff] at hij
      obtain ⟨rfl, hij⟩ := hij
      simp only [heq_eq_eq] at hij
      have h2 := Subtype.ext_iff.mp ((e s hs).injective (Subtype.ext hij))
      have h3 := (h'.onVertex s).injective h2
      subst h3
      rfl
  -- Claim 11.13, transported by the current isomorphism
  obtain ⟨sh2, hsh2, hcomp2, hocc⟩ :=
    hembed μ hμT A.U U' sg hsg g hgp hgfaces label active b hι' hEnum Z A.suz A.huz uzG c
      huzGp huzGfaces hfresh
  obtain ⟨uz', huz'faces⟩ := (Gd.permitted_iff μ μ hμ hμ U' Z sh2).mp hsh2
  have huzg : ∀ t x, uz'.onVertex t (g.onVertex t x) = A.uz.onVertex t x := fun t x => by
    have := infra_11_12_fh_faces g uz' A.uz sg sh2 (Gd.F A.U) (Gd.F U') (Gd.F Z) hgfaces
      huz'faces (by rw [hcomp2]; exact A.uz_faces) t
    rw [← this]; rfl
  have hb : ∀ i, uz'.onVertex (label i) (b i) = c i := fun i =>
    fla_occOf_inj (Gd.F Z) _ (by
      rw [fla_face_occ (Gd.F U') (Gd.F Z) sh2 (fun t => uz'.onVertex t) huz'faces]
      exact hocc i)
  -- the next stage
  let xu' := A.xu.compArrow g
  have hxu' : ∀ t x, xu'.onVertex t x = g.onVertex t (A.xu.onVertex t x) := fun t x => by
    rw [GeometricArrow.compArrow_onVertex]; rfl
  have hxu'p : xu'.IsPointed (Gd.P X) (Gd.P U') := fun t => by
    ext a
    rw [Language.Embedding.comp_apply, hxu']
    have h1 := DFunLike.congr_fun (A.xu_pointed t) a
    have h2 := DFunLike.congr_fun (hgp t) a
    simp only [Language.Embedding.comp_apply] at h1 h2
    rw [h1, h2]
  have hxu'faces : SchemeFacesAgree xu' (SystemArrow.comp A.sxu sg) (Gd.F X) (Gd.F U') :=
    fun v => by
      obtain ⟨e1, h1⟩ := A.xu_faces v
      obtain ⟨e2, h2⟩ := hgfaces v
      refine ⟨e1.trans e2, fun x => ?_⟩
      show (Gd.F U').carrier v (sg.onVertex v (A.sxu.onVertex v x)) = _
      rw [h2, h1, GeometricArrow.onVertex_castCarrier, castCarrier_trans, hxu']
  refine ⟨{
    U := U'
    sxu := SystemArrow.comp A.sxu sg
    hxu := W.comp _ _ A.hxu hsg
    xu := xu'
    xu_pointed := hxu'p
    xu_faces := hxu'faces
    suy := sh
    huy := hsh
    uy := h'
    uy_faces := hhfaces
    suz := sh2
    huz := hsh2
    uz := uz'
    uz_faces := huz'faces
    comp_y := by
      refine Eq.trans ?_ A.comp_y
      rw [← hcomp]
      exact SystemArrow.ext fun v => by ext x; rfl
    comp_z := by
      refine Eq.trans ?_ A.comp_z
      rw [← hcomp2]
      exact SystemArrow.ext fun v => by ext x; rfl
    geo_y := fun t x => by rw [hxu', hhg', A.geo_y]
    geo_z := fun t x => by rw [hxu', huzg, A.geo_z]
    C := fun s hs => g.onVertex s '' A.C s hs ∪ extra s hs
    hC := fun s hs => by
      have himg : xu'.onVertex s '' (Gd.G X).piece s hs =
          g.onVertex s '' (A.xu.onVertex s '' (Gd.G X).piece s hs) := by
        rw [Set.image_image]
        exact Set.image_congr fun x _ => hxu' s x
      rw [himg]
      refine ⟨Set.disjoint_union_right.mpr
        ⟨(Set.disjoint_image_iff (g.onVertex s).injective).mpr (A.hC s hs).1, ?_⟩, ?_⟩
      · exact (hext s hs).1.mono_left
          (Set.image_mono fun y hy => by rw [← (A.hC s hs).2]; exact Or.inl hy)
      · rw [← Set.union_assoc, ← Set.image_union, (A.hC s hs).2, (hext s hs).2]
    C_y := fun s hs x hx => by
      rcases hx with ⟨w, hw, rfl⟩ | hx
      · rw [hhg']
        exact A.C_y s hs w hw
      · exact hextraCY s hs x hx
    C_z := fun s hs x hx => by
      rcases hx with ⟨w, hw, rfl⟩ | hx
      · rw [huzg]
        exact A.C_z s hs w hw
      · have h1 : uz'.onVertex s x = c ⟨⟨s, hs⟩, ⟨x, hx⟩⟩ := hb ⟨⟨s, hs⟩, ⟨x, hx⟩⟩
        rw [h1]
        exact hcZ ⟨⟨s, hs⟩, ⟨x, hx⟩⟩
    C_e := fun s hs x hx => by
      rcases hx with ⟨w, hw, rfl⟩ | hx'
      · have key : ∀ p : h'.onVertex s (g.onVertex s w) ∈ CY s hs,
            (e s hs ⟨_, p⟩).1 = uz'.onVertex s (g.onVertex s w) := by
          intro p
          have h1 : (⟨h'.onVertex s (g.onVertex s w), p⟩ : ↥(CY s hs)) =
              ⟨A.uy.onVertex s w, A.C_y s hs w hw⟩ := Subtype.ext (hhg' s w)
          rw [h1, A.C_e s hs w hw, huzg]
        exact key _
      · have key : ∀ p : h'.onVertex s x ∈ CY s hs, (e s hs ⟨_, p⟩).1 = uz'.onVertex s x := by
          intro p
          have h1 : uz'.onVertex s x = c ⟨⟨s, hs⟩, ⟨x, hx'⟩⟩ := hb ⟨⟨s, hs⟩, ⟨x, hx'⟩⟩
          rw [h1]
        exact key _ }, fun t a => ⟨g.onVertex t a, hhg' t a, huzg t a⟩, hcov⟩

end
end AEC
end

/-! ### From infra_11_9_sc_init -/
section
/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:871
- step: the initial stage: X itself, with the identity.
- excerpt: aec.tex 4492 "Initially use id_X."
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15). Proved (Dec 15): U = X with the identity (a structural isomorphism, hence permitted), the given arrows into Y and Z, and no complementary pieces.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))}

theorem infra_11_9_sc_init
    (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hlam : D.lam0 ≤ μ)
    {X Y Z : W.Object μ hμ} {sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z)}
    {fY : GeometricArrow K (Gd.G X) (Gd.G Y)} {fZ : GeometricArrow K (Gd.G X) (Gd.G Z)}
    {CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier}
    {CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier}
    {e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs}
    (hfY : fY.IsPointed (Gd.P X) (Gd.P Y)) (hfZ : fZ.IsPointed (Gd.P X) (Gd.P Z))
    (hCY : IsPieceExtension fY CY) (hCZ : IsPieceExtension fZ CZ)
    (hsfY : W.permitted (X := X) (Y := Y) sfY) (hsfZ : W.permitted (X := X) (Y := Z) sfZ)
    (hfYa : SchemeFacesAgree fY sfY (Gd.F X) (Gd.F Y))
    (hfZa : SchemeFacesAgree fZ sfZ (Gd.F X) (Gd.F Z)) :
    Nonempty (infra_11_9_Stage Gd sfY sfZ fY fZ CY CZ e) := by
  refine ⟨{
    U := X
    sxu := SystemArrow.refl _
    hxu := W.structural_iso X X _ (W.isStructIso_refl X)
    xu := GeometricArrow.idArrow (Gd.G X)
    xu_pointed := fun t => by ext a; rfl
    xu_faces := fun v => ⟨rfl, fun x => rfl⟩
    suy := sfY
    huy := hsfY
    uy := fY.toPointedSystemMap hfY
    uy_faces := fun v => hfYa v
    suz := sfZ
    huz := hsfZ
    uz := fZ.toPointedSystemMap hfZ
    uz_faces := fun v => hfZa v
    comp_y := SystemArrow.ext fun v => by ext x; rfl
    comp_z := SystemArrow.ext fun v => by ext x; rfl
    geo_y := fun t x => rfl
    geo_z := fun t x => rfl
    C := fun _ _ => ∅
    hC := fun s hs => ⟨Set.disjoint_empty _, by
      rw [Set.union_empty]
      ext y
      simp [GeometricArrow.idArrow, Language.Embedding.refl_apply]⟩
    C_y := fun s hs x hx => by simp at hx
    C_z := fun s hs x hx => by simp at hx
    C_e := fun s hs x hx => by simp at hx }⟩

end
end AEC
end

/-! ### From infra_11_9_sc_reflect -/
section
/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:886-887
- step: an arrow of G_L carrying the pieces of U into the pieces of Y reflects them: an element sent into a piece of Y lies in the piece of U with that label.
- excerpt: aec.tex 4494 "The span identities show that its complementary pieces are exactly the specified images of the new pieces"
- note: Proved (Dec 15): the element is a point (Corollary 10.10's descent of points), so it lies in the closure of the lower pieces of U; its image is in the closure of their images, which lie among the lower pieces of Y, an independent set (the pieces of Y are independent at the top, Theorem 10.5 transfers that down); so it is one of them, and disjointness of the pieces at the top fixes its label. REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_11_9_sc_scheme -/
section
/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:585-589
- step: refine the levels: Proposition 11.7 gives G_L as a working package, Claim 11.10 its fresh types, Claims 11.12 and 11.13 their clauses, on levels of countable cofinality.
- excerpt: aec.tex 4424 "Refine the levels using Proposition 11.7. All the one-dimensional calculus and dominated-hull results are then available for G_L. The rest of the proof is given in four claims."; 541 "Eligible working levels have countable cofinality and are strong limits closed under the displayed bounds."
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15). INTERPRETATION: the levels are cut to countable cofinality (aec.tex 541, used at 4492 "these exist because the eligible level µ has cofinality ω") and above ℵ₀ and λ₀. For n ≠ 0 Claim 11.10 uses the second assertion for zero axes (hamal0, aec.tex 4500). Proved (Dec 15): Proposition 11.7 gives W and the faces (GLSchemeBase); Claim 11.10 gives FreshUniqueness on an eligible subclass T10 of W's levels, and W is restricted to T10 (WorkingScheme.restrictEligible; the package clauses restrict level by level) to form GLSchemeData; Claims 11.12/11.13 levels are intersected, cut above max(ℵ₁, λ₀) and to countable cofinality.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Restricting the eligible levels keeps the presentation clause (Definition 5.2(2)-(3)): every
clause is stated level by level. -/
theorem infra_11_9_termPresentations_restrict {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} (h : HasTermPresentations W)
    (T : Set Cardinal.{u}) (hT : T ⊆ W.eligible) (hu : ∀ κ, ∃ μ, κ ≤ μ ∧ μ ∈ T) :
    HasTermPresentations (W.restrictEligible T hT hu) := by
  refine ⟨h.finiteSupport, ?_⟩
  obtain ⟨fs, pres, e, h1, h2, h3, h4⟩ := h.present
  refine ⟨fs, @fun μ hμ I _ _ _ hI => pres (hT hμ) I hI,
    @fun μ hμ I _ _ _ hI v => e (hT hμ) I hI v, ?_, ?_, ?_, ?_⟩
  · intro μ hμ I _ _ _ hI i j hij x
    exact h1 (hT hμ) I hI hij x
  · intro μ ν hμ hν I J _ _ _ _ _ _ hI hJ f
    exact h2 (hT hμ) (hT hν) I J hI hJ f
  · intro μ hμ X
    exact h3 (hT hμ) X
  · intro μ ν hμ hν I J _ _ _ _ _ _ hI hJ α hαμ hαν v t U hU ρ
    exact h4 (hT hμ) (hT hν) I J hI hJ hαμ hαν v t U hU ρ

theorem infra_11_9_sc_scheme (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) (T : Set Cardinal.{u})
    (hT : EligibleSubclass Set.univ T) (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ)
    (h1 : ∀ μ ∈ T, ClassifyExtend D n L μ)
    (hamal0 : n ≠ 0 → ∀ μ ∈ T, ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ) :
    ∃ (S : SystemShape.{u}) (W : WorkingScheme K S) (Gd : GLSchemeData W D n L)
      (T' : Set Cardinal.{u}), EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
        ChosenRankCost K S W Gd T' hT' ∧ ComplementsEmbed K S W Gd T' hT' ∧
        ∀ μ ∈ T', Ordinal.cof μ.ord = ℵ₀ ∧ ℵ₀ < μ ∧ D.lam0 ≤ μ := by
  classical
  -- Proposition 11.7 (aec.tex 4424 "Refine the levels using Proposition 11.7")
  obtain ⟨W, hpack, hTW, -, face, huni, hreal, hperm, harr⟩ :=
    infra_11_7_remaining K D hD hD0 hls0 hL Set.univ T hT hcat
  let Gb : GLSchemeBase W D n L :=
    { face := face, uniform := fun μ hμ X => (huni μ hμ X).1, realize := hreal,
      permitted_iff := hperm, arrow_exists := harr }
  have hWW : EligibleSubclass W.eligible W.eligible := ⟨subset_rfl, hTW.2.1, hTW.2.2⟩
  have hWu : EligibleSubclass Set.univ W.eligible := hTW.trans hT
  -- Claim 11.10 at its levels
  obtain ⟨T10, hsub, hel, hfr⟩ : ∃ T10 : Set Cardinal.{u}, T10 ⊆ W.eligible ∧
      EligibleSubclass W.eligible T10 ∧ ∀ μ ∈ T10, FreshUniqueness K D (n := n) (L := L) μ := by
    by_cases hn : n = 0
    · obtain ⟨Ta, hTa, hfa⟩ := (infra_11_10_remaining K D hD hD0 hls0 hL).1
      have hTau : EligibleSubclass Set.univ Ta := ⟨fun _ _ => trivial, hTa.2.1, hTa.2.2⟩
      have hI := hWu.inter hTau
      exact ⟨W.eligible ∩ Ta, fun μ hμ => hμ.1, ⟨fun μ hμ => hμ.1, hI.2.1, hI.2.2⟩,
        fun μ hμ => hfa μ hμ.2 (hcat μ (hTW.1 hμ.1)) hn⟩
    · obtain ⟨Tb, hTb, hfb⟩ :=
        (infra_11_10_remaining K D hD hD0 hls0 hL).2 (glShape n) W hpack ⟨W.eligible, hWW⟩ Gb hn
      exact ⟨Tb, hTb.1, hTb, fun μ hμ =>
        hfb μ hμ (hcat μ (hTW.1 (hTb.1 hμ))) (h1 μ (hTW.1 (hTb.1 hμ)))
          (hamal0 hn μ (hTW.1 (hTb.1 hμ)))⟩
  -- the scheme G_L on those levels
  let W' := W.restrictEligible T10 hsub hel.2.1
  have hpack' : IsWorkingPackage W' :=
    isWorkingPackage_of_core (hpack.core.restrictEligible T10 hsub hel.2.1)
      (infra_11_9_termPresentations_restrict hpack.presentations T10 hsub hel.2.1)
  let Gd : GLSchemeData W' D n L :=
    { face := fun μ hμ X =>
        { G := (Gb.face μ (hsub hμ) X).G, PG := (Gb.face μ (hsub hμ) X).PG,
          F := { vertex := (Gb.face μ (hsub hμ) X).F.vertex,
                 carrier := (Gb.face μ (hsub hμ) X).F.carrier } }
      uniform := fun μ hμ X => Gb.uniform μ (hsub hμ) X
      realize := fun μ hμ G PG hG => Gb.realize μ (hsub hμ) G PG hG
      permitted_iff := fun μ ν hμ hν X Y sf => Gb.permitted_iff μ ν (hsub hμ) (hsub hν) X Y sf
      arrow_exists := fun μ ν hμ hν X Y f => Gb.arrow_exists μ ν (hsub hμ) (hsub hν) X Y f
      fresh := hfr }
  have hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W'.eligible T5 :=
    ⟨T10, ⟨subset_rfl, hel.2.1, hel.2.2⟩⟩
  -- Claims 11.12 and 11.13 at their levels
  obtain ⟨T12, hT12, hT12t, -, -, hch⟩ := infra_11_12_remaining K (glShape n) W' hpack' Gd hD hls0 hT5
  obtain ⟨T13, hT13, hT13t, -, hemb⟩ :=
    infra_11_13_remaining K (glShape n) W' hpack' Gd hD hD0 hls0 hT5
  -- countable cofinality, above ℵ₀ and λ₀ (aec.tex 541)
  have hI3 := ((hT12.inter hT13).tail (Order.succ ℵ₀ ⊔ D.lam0)).countableCofinality
  have hT10T : EligibleSubclass T T10 := hel.trans hTW
  refine ⟨glShape n, W', Gd, _, hI3.trans hT10T, ⟨hI3.1, hI3.2.1⟩, ?_, ?_, ?_⟩
  · intro μ hμ
    exact hch μ hμ.1.1.1
  · intro μ hμ
    exact hemb μ hμ.1.1.2
  · intro μ hμ
    refine ⟨hμ.2, Order.succ_le_iff.mp (le_sup_left.trans hμ.1.2), le_sup_right.trans hμ.1.2⟩

end
end AEC
end

/-! ### From infra_11_9_sc_transport -/
section
/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:865-867
- step: transport to G_L: the second assertion for arbitrary pointed systems follows from the same assertion for objects of G_L with their faces.
- excerpt: aec.tex 4492 "We finish the second assertion of the theorem. Identify the two bases with X, and keep the prescribed bijections of all complementary pieces."; 4332 "The resulting scheme is denoted G_L"
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15). Each system is realized as an object of G_L by a pointed vertex-bijective arrow carrying pieces onto pieces (GLSchemeBase.realize); the arrows and the prescribed bijections are carried along. Proved (Dec 15): conjugate fY, fZ by the realizing isomorphisms (GeometricArrow.exists_inverse, exists_comp), get scheme arrows by arrow_exists, apply the G_L assertion and conjugate the isomorphism back.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))}

theorem infra_11_9_sc_transport (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms)
    (hls0 : lsNumber K ≤ D.lam0) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hlam : D.lam0 ≤ μ)
    (h : infra_11_9_SchemeAmalgam Gd hμ) : ClassifyAmalgam D n L μ := by
  classical
  have pt : ∀ {A B : GeometricSystem K n L} {PA : A.IsPointed D} {PB : B.IsPointed D}
      (f : GeometricArrow K A B), f.IsPointed PA PB → ∀ t a,
        f.onVertex t (PA.copy t a) = PB.copy t a := fun f hf t a => by
    simpa using DFunLike.congr_fun (hf t) a
  intro X Y Z PX PY PZ hX hY hZ fY fZ hfYp hfZp CY CZ hCY hCZ e
  obtain ⟨X', φX, hφXp, hφXb, hφXo⟩ := Gd.realize μ hμ X PX hX
  obtain ⟨Y', φY, hφYp, hφYb, hφYo⟩ := Gd.realize μ hμ Y PY hY
  obtain ⟨Z', φZ, hφZp, hφZb, hφZo⟩ := Gd.realize μ hμ Z PZ hZ
  obtain ⟨ψX, -, -, hψφX, -⟩ := GeometricArrow.exists_inverse φX hφXb hφXo
  obtain ⟨ψZ, hψZb, -, hψφZ, -⟩ := GeometricArrow.exists_inverse φZ hφZb hφZo
  have hψXp : ∀ t a, ψX.onVertex t ((Gd.P X').copy t a) = PX.copy t a := fun t a => by
    rw [← pt φX hφXp t a, hψφX]
  have hψZp : ∀ t a, ψZ.onVertex t ((Gd.P Z').copy t a) = PZ.copy t a := fun t a => by
    rw [← pt φZ hφZp t a, hψφZ]
  -- the two arrows of G_L
  have conj : ∀ {V : GeometricSystem K n L} {PV : V.IsPointed D} {V' : W.Object μ hμ}
      (φV : GeometricArrow K V (Gd.G V')), φV.IsPointed PV (Gd.P V') →
      (∀ s (hs : s ∈ L), φV.onVertex s '' V.piece s hs = (Gd.G V').piece s hs) →
      ∀ (fV : GeometricArrow K X V), fV.IsPointed PX PV →
      ∀ (CV : ∀ s, s ∈ L → Set (V.vertex s).carrier), IsPieceExtension fV CV →
      ∃ (fV' : GeometricArrow K (Gd.G X') (Gd.G V'))
        (sfV : SystemArrow K S (W.asSystem hμ X') (W.asSystem hμ V')),
        W.permitted (X := X') (Y := V') sfV ∧ fV'.IsPointed (Gd.P X') (Gd.P V') ∧
        SchemeFacesAgree fV' sfV (Gd.F X') (Gd.F V') ∧
        IsPieceExtension fV' (fun s hs => φV.onVertex s '' CV s hs) ∧
        ∀ t x, fV'.onVertex t (φX.onVertex t x) = φV.onVertex t (fV.onVertex t x) := by
    intro V PV V' φV hφVp hφVo fV hfVp CV hCV
    obtain ⟨a1, ha1⟩ := GeometricArrow.exists_comp K _ _ _ ψX fV
    obtain ⟨fV', hfV'⟩ := GeometricArrow.exists_comp K _ _ _ a1 φV
    have hx : ∀ t x, fV'.onVertex t x = φV.onVertex t (fV.onVertex t (ψX.onVertex t x)) :=
      fun t x => by rw [hfV', Language.Embedding.comp_apply, ha1, Language.Embedding.comp_apply]
    have hp : fV'.IsPointed (Gd.P X') (Gd.P V') := fun t => by
      ext a
      rw [Language.Embedding.comp_apply, hx, hψXp, pt fV hfVp, pt φV hφVp]
    obtain ⟨sfV, hsfV⟩ := Gd.arrow_exists μ μ hμ hμ X' V' (fV'.toPointedSystemMap hp)
    have himg : ∀ s (hs : s ∈ L), fV'.onVertex s '' (Gd.G X').piece s hs =
        φV.onVertex s '' (fV.onVertex s '' X.piece s hs) := by
      intro s hs
      rw [← hφXo s hs]
      ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx', rfl⟩, rfl⟩
        exact ⟨fV.onVertex s x, ⟨x, hx', rfl⟩, by rw [hx, hψφX]⟩
      · rintro ⟨_, ⟨x, hx', rfl⟩, rfl⟩
        exact ⟨φX.onVertex s x, ⟨x, hx', rfl⟩, by rw [hx, hψφX]⟩
    refine ⟨fV', sfV, (Gd.permitted_iff μ μ hμ hμ X' V' sfV).mpr ⟨_, hsfV⟩, hp,
      fun v => hsfV v, fun s hs => ⟨?_, ?_⟩, fun t x => by rw [hx, hψφX]⟩
    · rw [himg s hs]
      exact (Set.disjoint_image_iff (φV.onVertex s).injective).mpr (hCV s hs).1
    · rw [himg s hs, ← Set.image_union, (hCV s hs).2, hφVo]
  obtain ⟨fY', sfY', hpY, hfY'p, hfaY, hCY', hfY'x⟩ := conj φY hφYp hφYo fY hfYp CY hCY
  obtain ⟨fZ', sfZ', hpZ, hfZ'p, hfaZ, hCZ', hfZ'x⟩ := conj φZ hφZp hφZo fZ hfZp CZ hCZ
  let e' : ∀ s (hs : s ∈ L), (φY.onVertex s '' CY s hs) ≃ (φZ.onVertex s '' CZ s hs) :=
    fun s hs => ((Equiv.Set.image (φY.onVertex s) (CY s hs) (φY.onVertex s).injective).symm.trans
      (e s hs)).trans (Equiv.Set.image (φZ.onVertex s) (CZ s hs) (φZ.onVertex s).injective)
  obtain ⟨g', hg'p, hg'b, hg'c, hg'e⟩ :=
    h X' Y' Z' sfY' sfZ' hpY hpZ fY' fZ' hfY'p hfZ'p hfaY hfaZ _ _ hCY' hCZ' e'
  obtain ⟨b1, hb1⟩ := GeometricArrow.exists_comp K _ _ _ φY g'
  obtain ⟨g, hg⟩ := GeometricArrow.exists_comp K _ _ _ b1 ψZ
  have hgx : ∀ t y, g.onVertex t y = ψZ.onVertex t (g'.onVertex t (φY.onVertex t y)) :=
    fun t y => by rw [hg, Language.Embedding.comp_apply, hb1, Language.Embedding.comp_apply]
  refine ⟨g, fun t => ?_, fun t => ?_, fun t x => ?_, fun s hs y => ?_⟩
  · ext a
    rw [Language.Embedding.comp_apply, hgx, pt φY hφYp, pt g' hg'p, hψZp]
  · have : ⇑(g.onVertex t) = ψZ.onVertex t ∘ g'.onVertex t ∘ φY.onVertex t := funext (hgx t)
    rw [this]
    exact (hψZb t).comp ((hg'b t).comp (hφYb t))
  · rw [hgx, ← hfY'x, hg'c, hfZ'x, hψφZ]
  · have hy : φY.onVertex s y.1 ∈ φY.onVertex s '' CY s hs := ⟨y.1, y.2, rfl⟩
    have h1 := hg'e s hs ⟨φY.onVertex s y.1, hy⟩
    have h2 : (Equiv.Set.image (φY.onVertex s) (CY s hs) (φY.onVertex s).injective).symm
        ⟨φY.onVertex s y.1, hy⟩ = y := (Equiv.symm_apply_eq _).mpr (Subtype.ext rfl)
    rw [hgx]
    simp only [h1, e', Equiv.trans_apply, h2, Equiv.Set.image_apply, hψφZ]

end
end AEC
end

/-! ### From infra_11_9_sc_root_iso -/
section
/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:544-548
- step: the root isomorphism behind "In particular G_L is categorical": two pointed systems uniform at an eligible level have root models isomorphic over the indicated copy of M_0.
- excerpt: aec.tex 4413 "If X, Y ∈ G_L, an isomorphism e_∅ : X_∅ ≃ Y_∅ and arbitrary bijections between the chosen nonroot pieces of X and Y extend to a system isomorphism X ≃ Y. In particular G_L is categorical at these levels."; 4017 "Proposition 10.6 (Pointed working levels). At all sufficiently closed levels µ ..., models with a distinguished strong copy of M_0 whose enumeration has diagram ∆ form a categorical working scheme."; 4019 "Bounded-diagram homogeneity in Proposition 4.3 carries it between any two instances of ∆ by an isomorphism of the entire models."
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15). INTERPRETATION: "In particular" needs some root isomorphism e_∅ carrying the copy of M_0; it is the categoricity of pointed models of Proposition 10.6, proved as in its proof (4019): both roots have the fixed diagram ∆ (`IsPointed.root_diagram`), have size µ (`infra_11_9_sc_root_card`), and Proposition 4.3 (`SingleModelData.sameD_equiv`) matches the two enumerations by an isomorphism at the sufficiently closed single-model level µ. Proved Dec 15 after the fixed-diagram change (56dae0bf).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_9_sc_root_iso (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∃ e0 : (X.vertex ∅).carrier ≃[K.τ] (Y.vertex ∅).carrier,
          ∀ a, e0 (PX.copy ∅ a) = PY.copy ∅ a := by
  have infra_11_9_sc_root_card (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) :
      ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
        ∀ {n : ℕ} {L : Set (Finset (Fin n))} (μ : Cardinal.{u}), lam < μ →
          ∀ (X : GeometricSystem K n L) (PX : X.IsPointed D), X.UniformAt μ →
            Model.card (X.vertex ∅) = μ := by
    classical
    obtain ⟨lam, hlam0, -, -, hrank⟩ := corollary_10_10 K D hD hD0 hls0
    refine ⟨lam, hlam0, ?_⟩
    intro n L μ hlamμ X PX hX
    have hL0 : (∅ : Finset (Fin n)) ∈ L := X.admissible.empty_mem
    have hle0 : ∀ (h : (∅ : Finset (Fin n)) ⊆ ∅) (z : (X.vertex ∅).carrier), X.le h z = z := by
      intro h z
      rw [show X.le h = Language.Embedding.refl K.τ _ from X.le_refl _]
      rfl
    let Mp : PointedModel K D := ⟨X.vertex ∅, PX.copy ∅, PX.copy_strong _, PX.copy_delta _⟩
    have hpc : #(X.piece ∅ hL0) = μ := (X.piece_card _ hL0).trans (hX.2 _ hL0)
    have hge : μ ≤ Model.card Mp.M := hpc ▸ Cardinal.mk_set_le _
    have hcard0 : D.lam0 ≤ Model.card (X.vertex ∅) := by
      rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PX.copy ∅).injective
    have hind : ∀ F : Set Mp.M.carrier, F.Finite → F ⊆ X.piece ∅ hL0 →
        pointIndep D Mp.M Mp.copy F := by
      intro F hF hFs
      refine (pointIndep_map_iff K D hD _ _ _ _ (X.le (Finset.empty_subset Finset.univ)) (X.inK _)
        (X.inK _) (PX.copy_strong _) (X.le_strong _) (PX.copy_comm _) hcard0 hls0 F).2 ?_
      refine PX.piece_indep _ (hF.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨∅, hL0, y, hFs hy, rfl⟩
    have hlow : {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ ∅, ∃ z, z ∈ X.piece s hs ∧ X.le hst z = y} =
        X.piece ∅ hL0 := by
      ext y
      constructor
      · rintro ⟨s, hs, hst, z, hz, rfl⟩
        obtain rfl : s = ∅ := Finset.subset_empty.mp hst
        rw [hle0]
        exact hz
      · intro hy
        exact ⟨∅, hL0, subset_refl _, y, hy, hle0 _ y⟩
    have hspan : {x | InPointSet D Mp.M Mp.copy x} =
        PointClosureOf (pointIndep D Mp.M Mp.copy) (X.piece ∅ hL0) := by
      have h := X.span ∅
      rw [PX.inP_eq, hlow] at h
      have hI : X.indep ∅ = pointIndep D Mp.M Mp.copy :=
        funext fun S => propext (PX.indep_eq _ S)
      rw [hI] at h
      exact h
    exact (hrank Mp (X.inK _) (lt_of_lt_of_le hlamμ hge) _ hind hspan).symm.trans hpc
  obtain ⟨lam, hlam0, hcard⟩ := infra_11_9_sc_root_card K D hD hD0 hls0
  let T := eligibleTail {μ | LamClosedLevel K μ} (Order.succ lam)
  have hT : EligibleSubclass (singleModelData_of_categorical K).eligible T :=
    (lamClosedLevel_eligible K).tail _
  refine ⟨T, ⟨Set.subset_univ _, hT.2.1, hT.2.2⟩, ?_⟩
  intro μ hμ X Y PX PY hX hY
  have hlμ : lam < μ := Order.succ_le_iff.mp hμ.2
  have hcX := hcard μ hlμ X PX hX
  have hcY := hcard μ hlμ Y PY hY
  have hs := PX.root_diagram.sameD PY.root_diagram
  have hα : #D.M0.carrier < μ := D.card_eq.trans_lt (hlam0.trans hlμ)
  exact (singleModelData_of_categorical K).sameD_equiv (hT.1 hμ) hcX hcY hs hα

end
end AEC
end

/-! ### From infra_11_9_sc_back -/
section
/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:888-889
- step: a back step: the forth step with the two targets interchanged.
- excerpt: aec.tex 4494 "A back step applies the same construction with the roles interchanged."
- note: Proved (Dec 15): `infra_11_9_sc_forth` applied to the stage with Y and Z exchanged and the matching inverted (`infra_11_9_Stage.swap` / `unswap`). REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))}

/-- The stage seen from the other side: the two targets exchanged, the matching inverted. -/
def infra_11_9_Stage.swap {Gd : GLSchemeData W D n L} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Z : W.Object μ hμ} {sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z)}
    {fY : GeometricArrow K (Gd.G X) (Gd.G Y)} {fZ : GeometricArrow K (Gd.G X) (Gd.G Z)}
    {CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier}
    {CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier}
    {e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs}
    (A : infra_11_9_Stage Gd sfY sfZ fY fZ CY CZ e) :
    infra_11_9_Stage Gd sfZ sfY fZ fY CZ CY (fun s hs => (e s hs).symm) where
  U := A.U
  sxu := A.sxu
  hxu := A.hxu
  xu := A.xu
  xu_pointed := A.xu_pointed
  xu_faces := A.xu_faces
  suy := A.suz
  huy := A.huz
  uy := A.uz
  uy_faces := A.uz_faces
  suz := A.suy
  huz := A.huy
  uz := A.uy
  uz_faces := A.uy_faces
  comp_y := A.comp_z
  comp_z := A.comp_y
  geo_y := A.geo_z
  geo_z := A.geo_y
  C := A.C
  hC := A.hC
  C_y := A.C_z
  C_z := A.C_y
  C_e := fun s hs x hx => by
    have h2 : e s hs ⟨A.uy.onVertex s x, A.C_y s hs x hx⟩ =
        ⟨A.uz.onVertex s x, A.C_z s hs x hx⟩ := Subtype.ext (A.C_e s hs x hx)
    rw [← Equiv.eq_symm_apply] at h2
    rw [← h2]

/-- Back from the other side. -/
def infra_11_9_Stage.unswap {Gd : GLSchemeData W D n L} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Z : W.Object μ hμ} {sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z)}
    {fY : GeometricArrow K (Gd.G X) (Gd.G Y)} {fZ : GeometricArrow K (Gd.G X) (Gd.G Z)}
    {CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier}
    {CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier}
    {e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs}
    (A : infra_11_9_Stage Gd sfZ sfY fZ fY CZ CY (fun s hs => (e s hs).symm)) :
    infra_11_9_Stage Gd sfY sfZ fY fZ CY CZ e where
  U := A.U
  sxu := A.sxu
  hxu := A.hxu
  xu := A.xu
  xu_pointed := A.xu_pointed
  xu_faces := A.xu_faces
  suy := A.suz
  huy := A.huz
  uy := A.uz
  uy_faces := A.uz_faces
  suz := A.suy
  huz := A.huy
  uz := A.uy
  uz_faces := A.uy_faces
  comp_y := A.comp_z
  comp_z := A.comp_y
  geo_y := A.geo_z
  geo_z := A.geo_y
  C := A.C
  hC := A.hC
  C_y := A.C_z
  C_z := A.C_y
  C_e := fun s hs x hx => by
    have h2 : (e s hs).symm ⟨A.uy.onVertex s x, A.C_y s hs x hx⟩ =
        ⟨A.uz.onVertex s x, A.C_z s hs x hx⟩ := Subtype.ext (A.C_e s hs x hx)
    rw [Equiv.symm_apply_eq] at h2
    rw [← h2]

theorem infra_11_9_sc_back
    (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hlam : D.lam0 ≤ μ)
    {X Y Z : W.Object μ hμ} {sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z)}
    {fY : GeometricArrow K (Gd.G X) (Gd.G Y)} {fZ : GeometricArrow K (Gd.G X) (Gd.G Z)}
    {CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier}
    {CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier}
    {e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs}
    (hfY : fY.IsPointed (Gd.P X) (Gd.P Y)) (hfZ : fZ.IsPointed (Gd.P X) (Gd.P Z))
    (hCY : IsPieceExtension fY CY) (hCZ : IsPieceExtension fZ CZ)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T) (hμT : μ ∈ T)
    (hchosen : ChosenRankCost K S W Gd T hT) (hembed : ComplementsEmbed K S W Gd T hT)
    (hω : ℵ₀ < μ)
    (A : infra_11_9_Stage Gd sfY sfZ fY fZ CY CZ e) {ι : Type u}
    (d : ι → Σ t : Finset (Fin n), ((Gd.G Z).vertex t).carrier) (hd : #ι < μ) :
    ∃ B : infra_11_9_Stage Gd sfY sfZ fY fZ CY CZ e, A.Le B ∧
      ∀ i, ∃ x, B.uz.onVertex (d i).1 x = (d i).2 := by
  obtain ⟨B', hle, hcov⟩ := infra_11_9_sc_forth Gd hD hls0 hlam hfZ hfY hCZ hCY T hT hμT
    hchosen hembed hω A.swap d hd
  refine ⟨B'.unswap, fun t a => ?_, hcov⟩
  obtain ⟨b, h1, h2⟩ := hle t a
  exact ⟨b, h2, h1⟩

end
end AEC
end

/-! ### From infra_11_9_sc_union -/
section
/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:891-896
- step: the union of the coherent isomorphisms of an exhausting chain of stages is a system isomorphism over X realizing the prescribed bijections.
- excerpt: aec.tex 4496 "The union of these countably many coherent isomorphisms covers both targets, since every list in both exhaustions is eventually included. It is therefore a system isomorphism over X. It realizes all prescribed basis bijections: every basis element is eventually in the domain, and the invariant determines its image."
- note: Proved (Dec 15): the stages are coherent (each extends the previous; uy is injective), so y ↦ uz x for any stage with uy x = y is well defined; finitely many elements lie in one stage, so it is an embedding at each vertex, bijective by the two coverings, strong as an isomorphism, commuting, pointed, over X, and preserving independence (Theorem 10.5 transfer). A specified coordinate y ∈ CY comes from the piece of a stage (sc_reflect), not from X's part (disjointness), hence from its C, where the stage's matching gives e. REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))}

theorem infra_11_9_sc_union
    (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hlam : D.lam0 ≤ μ)
    {X Y Z : W.Object μ hμ} {sfY : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {sfZ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z)}
    {fY : GeometricArrow K (Gd.G X) (Gd.G Y)} {fZ : GeometricArrow K (Gd.G X) (Gd.G Z)}
    {CY : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier}
    {CZ : ∀ s, s ∈ L → Set ((Gd.G Z).vertex s).carrier}
    {e : ∀ s (hs : s ∈ L), CY s hs ≃ CZ s hs}
    (hfY : fY.IsPointed (Gd.P X) (Gd.P Y)) (hfZ : fZ.IsPointed (Gd.P X) (Gd.P Z))
    (hCY : IsPieceExtension fY CY) (hCZ : IsPieceExtension fZ CZ)
    (A : ℕ → infra_11_9_Stage Gd sfY sfZ fY fZ CY CZ e) (hle : ∀ k, (A k).Le (A (k + 1)))
    (hYc : ∀ t (y : ((Gd.G Y).vertex t).carrier), ∃ k x, (A k).uy.onVertex t x = y)
    (hZc : ∀ t (z : ((Gd.G Z).vertex t).carrier), ∃ k x, (A k).uz.onVertex t x = z) :
    ∃ g : GeometricArrow K (Gd.G Y) (Gd.G Z), g.IsPointed (Gd.P Y) (Gd.P Z) ∧
      (∀ t, Function.Bijective (g.onVertex t)) ∧
      (∀ t x, g.onVertex t (fY.onVertex t x) = fZ.onVertex t x) ∧
      ∀ s (hs : s ∈ L) (y : CY s hs), g.onVertex s y.1 = (e s hs y).1 := by
  have infra_11_9_sc_reflect {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K]
      {D : MinimalTypeData K} (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
      {L : Set (Finset (Fin n))} {U Y : GeometricSystem K n L} {PU : U.IsPointed D}
      {PY : Y.IsPointed D} (h : PointedSystemMap PU PY) (hU : U.LargeVertices D)
      (hpiece : ∀ s hs, h.onVertex s '' U.piece s hs ⊆ Y.piece s hs) {s : Finset (Fin n)}
      (hs : s ∈ L) {x : (U.vertex s).carrier} (hx : h.onVertex s x ∈ Y.piece s hs) :
      x ∈ U.piece s hs := by
    classical
    have hY : Y.LargeVertices D := fun t =>
      (hU t).trans (Cardinal.mk_le_of_injective (h.onVertex t).injective)
    have hcomm : ∀ {r t : Finset (Fin n)} (hrt : r ⊆ t) (z : (U.vertex r).carrier),
        h.onVertex t (U.le hrt z) = Y.le hrt (h.onVertex r z) := fun hrt z => by
      simpa only [Language.Embedding.comp_apply] using DFunLike.congr_fun (h.comm hrt) z
    -- x is a point (its image is a point of a piece of Y)
    have hpt : InPointSet D (Y.vertex s) (PY.copy s) (h.onVertex s x) :=
      GeometricSystem.IsPointed.witnessing_inPoint hD hls0 PY PY.piece_witnessing hs hx
    obtain ⟨x', hx', hx'P⟩ := infra_10_10_inPoint_down hD hls0
      (A := ⟨U.vertex s, PU.copy s, PU.copy_strong s, PU.copy_delta s⟩)
      (B := ⟨Y.vertex s, PY.copy s, PY.copy_strong s, PY.copy_delta s⟩)
      (h.onVertex s) (h.onVertex_strong s) (h.pointed s) hpt ⟨x, rfl⟩
    obtain rfl : x' = x := (h.onVertex s).injective hx'
    have hxP : x' ∈ U.inP s := by rw [PU.inP_eq]; exact hx'P
    -- the lower pieces of U are points
    have hBsub : U.lower s ⊆ U.inP s := by
      rintro y ⟨r, hr, hrs, z, hz, rfl⟩
      rw [PU.inP_eq]
      exact point_image K D hD _ _ (PU.copy r) (PU.copy s) (U.le hrs) (U.inK r) (U.inK s)
        (PU.copy_strong r) (U.le_strong hrs) (PU.copy_comm hrs)
        (GeometricSystem.IsPointed.witnessing_inPoint hD hls0 PU PU.piece_witnessing hr hz)
    have hxcl : x' ∈ (PU.mat hD hls0 hU s).closure (U.lower s) := by
      rw [← PU.pcl_eq hD hls0 hU s hBsub, ← U.span_lower]
      exact hxP
    rw [h.toEmb.mat_comap hD hls0 hU hY s, Matroid.comap_closure_eq] at hxcl
    -- the lower pieces of Y are independent at s
    have hind : (PY.mat hD hls0 hY s).Indep (Y.lower s) := by
      rw [Matroid.indep_iff_forall_finite_subset_indep]
      intro J hJ hJfin
      have hJ' : pointIndep D (Y.vertex Finset.univ) (PY.copy Finset.univ)
          (Y.le (Finset.subset_univ s) '' J) := by
        refine PY.piece_indep _ (hJfin.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨r, hr, hrs, w, hw, rfl⟩ := hJ hy
        refine ⟨r, hr, w, hw, ?_⟩
        rw [show Y.le (Finset.subset_univ r) = (Y.le (Finset.subset_univ s)).comp (Y.le hrs) from
          Y.le_trans hrs (Finset.subset_univ s)]
        rfl
      have hJs : pointIndep D (Y.vertex s) (PY.copy s) J :=
        (pointIndep_map_iff K D hD _ _ (PY.copy s) (PY.copy Finset.univ)
          (Y.le (Finset.subset_univ s)) (Y.inK s) (Y.inK Finset.univ) (PY.copy_strong s)
          (Y.le_strong _) (PY.copy_comm _) (hY s) hls0 J).mpr hJ'
      exact ((PY.indep_iff hD hls0 hY s J).mp ((PY.indep_eq s J).mpr hJs)).2
    have himg : h.onVertex s '' U.lower s ⊆ Y.lower s := by
      rintro _ ⟨y, ⟨r, hr, hrs, z, hz, rfl⟩, rfl⟩
      exact ⟨r, hr, hrs, h.onVertex r z, hpiece r hr ⟨z, hz, rfl⟩, (hcomm hrs z).symm⟩
    have hxlow : h.onVertex s x' ∈ Y.lower s :=
      ⟨s, hs, Finset.Subset.refl s, _, hx, by rw [Y.le_refl]; rfl⟩
    -- so h x is the image of a lower piece element of U
    have hmem : h.onVertex s x' ∈ h.onVertex s '' U.lower s := by
      by_contra hnot
      refine hind.notMem_closure_sdiff_of_mem hxlow
        ((PY.mat hD hls0 hY s).closure_subset_closure ?_ hxcl)
      intro y hy
      exact ⟨himg hy, fun hyx => hnot (by rw [Set.mem_singleton_iff] at hyx; rw [← hyx]; exact hy)⟩
    obtain ⟨_, ⟨r, hr, hrs, z, hz, rfl⟩, hzx⟩ := hmem
    have hxz : U.le hrs z = x' := (h.onVertex s).injective hzx
    by_cases hrs' : r = s
    · subst hrs'
      rw [← hxz, show U.le hrs = U.le (Finset.Subset.refl r) from rfl, U.le_refl]
      exact hz
    · exfalso
      refine Set.disjoint_left.mp (PY.piece_disjoint r hr s hs hrs')
        ⟨h.onVertex r z, hpiece r hr ⟨z, hz, rfl⟩, ?_⟩ ⟨h.onVertex s x', hx, rfl⟩
      rw [← hxz, hcomm, show Y.le (Finset.subset_univ r) = (Y.le (Finset.subset_univ s)).comp (Y.le hrs) from
          Y.le_trans hrs (Finset.subset_univ s)]
      rfl
  classical
  have hLV : ∀ V : W.Object μ hμ, (Gd.G V).LargeVertices D := by
    intro V t
    have h1 := W.vertex_card hμ V ((Gd.F V).vertex.symm t)
    have e1 := (Gd.F V).carrier ((Gd.F V).vertex.symm t)
    rw [Equiv.apply_symm_apply] at e1
    have h2 : Model.card ((Gd.G V).vertex t) = μ := (Cardinal.mk_congr e1).symm.trans h1
    rw [h2]
    exact hlam
  -- the stages' arrows carry pieces into pieces
  have hpieceY : ∀ k s hs, (A k).uy.onVertex s '' (Gd.G (A k).U).piece s hs ⊆
      (Gd.G Y).piece s hs := by
    rintro k s hs _ ⟨y, hy, rfl⟩
    rw [← ((A k).hC s hs).2] at hy
    rcases hy with ⟨x0, hx0, rfl⟩ | hy
    · rw [(A k).geo_y]
      exact fY.extends_piece s hs ⟨x0, hx0, rfl⟩
    · rw [← (hCY s hs).2]
      exact Or.inr ((A k).C_y s hs y hy)
  have hpieceZ : ∀ k s hs, (A k).uz.onVertex s '' (Gd.G (A k).U).piece s hs ⊆
      (Gd.G Z).piece s hs := by
    rintro k s hs _ ⟨y, hy, rfl⟩
    rw [← ((A k).hC s hs).2] at hy
    rcases hy with ⟨x0, hx0, rfl⟩ | hy
    · rw [(A k).geo_z]
      exact fZ.extends_piece s hs ⟨x0, hx0, rfl⟩
    · rw [← (hCZ s hs).2]
      exact Or.inr ((A k).C_z s hs y hy)
  -- the chain is coherent
  have hLeTrans : ∀ j k, j ≤ k → (A j).Le (A k) := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact fun t a => ⟨a, rfl, rfl⟩
    | succ k _ ih =>
      intro t a
      obtain ⟨b, hb1, hb2⟩ := ih t a
      obtain ⟨c, hc1, hc2⟩ := hle k t b
      exact ⟨c, hc1.trans hb1, hc2.trans hb2⟩
  have hcoh : ∀ j k t a b, (A j).uy.onVertex t a = (A k).uy.onVertex t b →
      (A j).uz.onVertex t a = (A k).uz.onVertex t b := by
    intro j k t a b hab
    rcases le_total j k with hjk | hkj
    · obtain ⟨b', h1, h2⟩ := hLeTrans j k hjk t a
      have : b' = b := ((A k).uy.onVertex t).injective (h1.trans hab)
      rw [← h2, this]
    · obtain ⟨a', h1, h2⟩ := hLeTrans k j hkj t b
      have : a' = a := ((A j).uy.onVertex t).injective (h1.trans hab.symm)
      rw [← h2, this]
  -- the union of the coherent isomorphisms
  choose kY xY hxY using hYc
  let gfun : ∀ t, ((Gd.G Y).vertex t).carrier → ((Gd.G Z).vertex t).carrier :=
    fun t y => (A (kY t y)).uz.onVertex t (xY t y)
  have hg : ∀ k t a, gfun t ((A k).uy.onVertex t a) = (A k).uz.onVertex t a := fun k t a =>
    hcoh _ _ t _ _ (hxY t _)
  have hfin : ∀ t (m : ℕ) (x : Fin m → ((Gd.G Y).vertex t).carrier),
      ∃ k, ∃ a : Fin m → ((Gd.G (A k).U).vertex t).carrier,
        ∀ i, (A k).uy.onVertex t (a i) = x i := by
    intro t m x
    refine ⟨Finset.univ.sup fun i => kY t (x i), ?_⟩
    have : ∀ i, ∃ b, (A (Finset.univ.sup fun i => kY t (x i))).uy.onVertex t b = x i :=
      fun i => by
        obtain ⟨b, hb, -⟩ := hLeTrans _ _
          (Finset.le_sup (f := fun i => kY t (x i)) (Finset.mem_univ i)) t (xY t (x i))
        exact ⟨b, hb.trans (hxY t (x i))⟩
    choose a ha using this
    exact ⟨a, ha⟩
  let gE : ∀ t, Language.Embedding K.τ ((Gd.G Y).vertex t).carrier
      ((Gd.G Z).vertex t).carrier := fun t =>
    { toFun := gfun t
      inj' := fun y y' hyy => by
        obtain ⟨k, a, ha⟩ := hfin t 2 ![y, y']
        have h0 := ha 0
        have h1 := ha 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        rw [← h0, ← h1, hg, hg] at hyy
        rw [← h0, ← h1, ((A k).uz.onVertex t).injective hyy]
      map_fun' := fun {m} f x => by
        obtain ⟨k, a, ha⟩ := hfin t m x
        obtain rfl : x = (A k).uy.onVertex t ∘ a := funext fun i => (ha i).symm
        have hc : gfun t ∘ ((A k).uy.onVertex t ∘ a) = (A k).uz.onVertex t ∘ a :=
          funext fun i => hg k t (a i)
        show gfun t _ = _
        rw [hc, ← ((A k).uy.onVertex t).map_fun f a, hg, ((A k).uz.onVertex t).map_fun f a]
      map_rel' := fun {m} r x => by
        obtain ⟨k, a, ha⟩ := hfin t m x
        obtain rfl : x = (A k).uy.onVertex t ∘ a := funext fun i => (ha i).symm
        have hc : gfun t ∘ ((A k).uy.onVertex t ∘ a) = (A k).uz.onVertex t ∘ a :=
          funext fun i => hg k t (a i)
        show Language.Structure.RelMap r (gfun t ∘ _) ↔ _
        rw [hc, ((A k).uz.onVertex t).map_rel r a, ((A k).uy.onVertex t).map_rel r a] }
  have hgE : ∀ t y, gE t y = gfun t y := fun t y => rfl
  have hbij : ∀ t, Function.Bijective (gE t) := fun t =>
    ⟨(gE t).injective, fun z => by
      obtain ⟨k, x, rfl⟩ := hZc t z
      exact ⟨(A k).uy.onVertex t x, hg k t x⟩⟩
  have hstrong : ∀ t, K.Strong (gE t) := fun t => by
    let eq : ((Gd.G Y).vertex t).carrier ≃[K.τ] ((Gd.G Z).vertex t).carrier :=
      { toFun := gE t
        invFun := (Equiv.ofBijective _ (hbij t)).invFun
        left_inv := (Equiv.ofBijective _ (hbij t)).left_inv
        right_inv := (Equiv.ofBijective _ (hbij t)).right_inv
        map_fun' := (gE t).map_fun'
        map_rel' := (gE t).map_rel' }
    have h := strong_of_equiv K eq ((Gd.G Y).inK t)
    have heq : eq.toEmbedding = gE t := by ext; rfl
    rwa [heq] at h
  have hpt : ∀ t a, (Gd.P Y).copy t a =
      (A 0).uy.onVertex t ((Gd.P (A 0).U).copy t a) := fun t a =>
    (DFunLike.congr_fun ((A 0).uy.pointed t) a).symm
  have hptd : ∀ t, (gE t).comp ((Gd.P Y).copy t) = (Gd.P Z).copy t := fun t => by
    ext a
    rw [Language.Embedding.comp_apply, hpt, hgE, hg]
    exact DFunLike.congr_fun ((A 0).uz.pointed t) a
  have hcommk : ∀ {s t : Finset (Fin n)} (h : s ⊆ t) k (x : ((Gd.G (A k).U).vertex s).carrier),
      gE t ((Gd.G Y).le h ((A k).uy.onVertex s x)) =
        (Gd.G Z).le h (gE s ((A k).uy.onVertex s x)) := by
    intro s t h k x
    have h1 := DFunLike.congr_fun ((A k).uy.comm h) x
    have h2 := DFunLike.congr_fun ((A k).uz.comm h) x
    simp only [Language.Embedding.comp_apply] at h1 h2
    rw [← h1]
    simp only [hgE, hg, h2]
  let G : GeometricArrow K (Gd.G Y) (Gd.G Z) :=
    { onVertex := gE
      onVertex_strong := hstrong
      comm := fun {s t} h => by
        ext y
        show gE t ((Gd.G Y).le h y) = (Gd.G Z).le h (gE s y)
        rw [← hxY s y]
        exact hcommk h _ _
      extends_piece := fun s hs => by
        rintro _ ⟨y, hy, rfl⟩
        rw [← hxY s y] at hy ⊢
        have hx := infra_11_9_sc_reflect hD hls0 (A (kY s y)).uy (hLV _) (hpieceY _) hs hy
        rw [hgE, hg]
        exact hpieceZ _ s hs ⟨_, hx, rfl⟩
      indep_image := fun t S => by
        rw [(Gd.P Y).indep_eq, (Gd.P Z).indep_eq]
        exact pointIndep_map_iff K D hD _ _ _ _ (gE t) ((Gd.G Y).inK t) ((Gd.G Z).inK t)
          ((Gd.P Y).copy_strong t) (hstrong t) (hptd t) (hLV Y t) hls0 S }
  refine ⟨G, hptd, hbij, fun t x => ?_, fun s hs y => ?_⟩
  · show gfun t _ = _
    rw [← (A 0).geo_y, hg, (A 0).geo_z]
  · obtain ⟨y, hy⟩ := y
    show gfun s y = _
    have hyp : y ∈ (Gd.G Y).piece s hs := by
      rw [← (hCY s hs).2]
      exact Or.inr hy
    rw [← hxY s y] at hyp
    have hx := infra_11_9_sc_reflect hD hls0 (A (kY s y)).uy (hLV _) (hpieceY _) hs hyp
    rw [← ((A (kY s y)).hC s hs).2] at hx
    rcases hx with ⟨x0, hx0, hx0e⟩ | hx
    · exfalso
      have : y = fY.onVertex s x0 := by rw [← (A (kY s y)).geo_y, hx0e, hxY s y]
      exact Set.disjoint_left.mp (hCY s hs).1 ⟨x0, hx0, this.symm⟩ hy
    · have key : ∀ p : y ∈ CY s hs, (e s hs ⟨y, p⟩).1 = gfun s y := by
        intro p
        have h1 : (⟨y, p⟩ : ↥(CY s hs)) = ⟨(A (kY s y)).uy.onVertex s (xY s y),
            (A (kY s y)).C_y s hs _ hx⟩ := Subtype.ext (hxY s y).symm
        rw [h1, (A (kY s y)).C_e s hs _ hx]
      exact (key hy).symm

end
end AEC
end

/-! ### From infra_11_9_sc_core -/
section
/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:887-892
- step: the back-and-forth: alternating forth and back steps along the two exhaustions, then the union.
- excerpt: aec.tex 4492-4496 "Construct alternating isomorphisms between subextensions of the two targets. ... A back step applies the same construction with the roles interchanged. The union of these countably many coherent isomorphisms covers both targets"
- note: Proved (Dec 15): exhaust both targets (sc_exhaust), start from id_X (sc_init), and at round k do a forth step on the k-th list of Y and a back step on the k-th list of Z (sc_forth, sc_back); the ω-chain covers both targets and its union is the isomorphism (sc_union). REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496 (Dec 15).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_9_sc_core (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) {D : MinimalTypeData K} {n : ℕ}
    {L : Set (Finset (Fin n))} (Gd : GLSchemeData W D n L) (hD : D.ProductAxioms)
    (hls0 : lsNumber K ≤ D.lam0) (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hchosen : ChosenRankCost K S W Gd T hT) (hembed : ComplementsEmbed K S W Gd T hT)
    (hlev : ∀ μ ∈ T, Ordinal.cof μ.ord = ℵ₀ ∧ ℵ₀ < μ ∧ D.lam0 ≤ μ) :
    ∀ μ (hμ : μ ∈ T), infra_11_9_SchemeAmalgam Gd (Tail.mem hT hμ) := by
  intro μ hμ X Y Z sfY sfZ hsfY hsfZ fY fZ hfY hfZ hfYa hfZa CY CZ hCY hCZ e
  obtain ⟨hcof, hω, hlam⟩ := hlev μ hμ
  obtain ⟨ιY, dY, hdY, hYex⟩ := infra_11_9_sc_exhaust Gd hcof Y
  obtain ⟨ιZ, dZ, hdZ, hZex⟩ := infra_11_9_sc_exhaust Gd hcof Z
  obtain ⟨A0⟩ := infra_11_9_sc_init Gd hD hls0 hlam hfY hfZ hCY hCZ hsfY hsfZ hfYa hfZa
    (e := e)
  -- one round: a forth step on the k-th list of Y, then a back step on the k-th list of Z
  have hstep : ∀ k (B : infra_11_9_Stage Gd sfY sfZ fY fZ CY CZ e),
      ∃ B' : infra_11_9_Stage Gd sfY sfZ fY fZ CY CZ e, B.Le B' ∧
        (∀ i, ∃ x, B'.uy.onVertex (dY k i).1 x = (dY k i).2) ∧
        (∀ i, ∃ x, B'.uz.onVertex (dZ k i).1 x = (dZ k i).2) := by
    intro k B
    obtain ⟨B1, h1, hc1⟩ := infra_11_9_sc_forth Gd hD hls0 hlam hfY hfZ hCY hCZ T hT hμ
      hchosen hembed hω B (dY k) (hdY k)
    obtain ⟨B2, h2, hc2⟩ := infra_11_9_sc_back Gd hD hls0 hlam hfY hfZ hCY hCZ T hT hμ
      hchosen hembed hω B1 (dZ k) (hdZ k)
    refine ⟨B2, fun t a => ?_, fun i => ?_, hc2⟩
    · obtain ⟨b, hb1, hb2⟩ := h1 t a
      obtain ⟨c, hc1', hc2'⟩ := h2 t b
      exact ⟨c, hc1'.trans hb1, hc2'.trans hb2⟩
    · obtain ⟨x, hx⟩ := hc1 i
      obtain ⟨c, hc, -⟩ := h2 _ x
      exact ⟨c, hc.trans hx⟩
  choose F hF using hstep
  let A : ℕ → infra_11_9_Stage Gd sfY sfZ fY fZ CY CZ e := fun k => Nat.rec A0 F k
  have hA : ∀ k, A (k + 1) = F k (A k) := fun k => rfl
  refine infra_11_9_sc_union Gd hD hls0 hlam hfY hfZ hCY hCZ A
    (fun k => by rw [hA]; exact (hF k (A k)).1) (fun t y => ?_) (fun t z => ?_)
  · obtain ⟨k, i, hki⟩ := hYex t y
    have h := (hF k (A k)).2.1 i
    rw [hki] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨k + 1, x, hx⟩
  · obtain ⟨k, i, hki⟩ := hZex t z
    have h := (hF k (A k)).2.2 i
    rw [hki] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨k + 1, x, hx⟩

end
end AEC
end

/-! ### From infra_11_9_second -/
section
/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion
- excerpt: aec.tex 4424 "It remains to prove the second assertion for a fixed shape L whose first
  assertion has now been established. Refine the levels using Proposition 11.7. All the
  one-dimensional calculus and dominated-hull results are then available for G_L. The rest of the
  proof is given in four claims." 4492 "We finish the second assertion of the theorem. ... Construct
  alternating isomorphisms between subextensions of the two targets ... Claim 11.12 ... Claim 11.13,
  transported by the current isomorphism, embeds the enlarged subextension into the second target
  ... The union of these countably many coherent isomorphisms covers both targets".
- levels: the categoricity levels (first assertion plus a root isomorphism, 4413 "In particular G_L
  is categorical at these levels"), fed to Proposition 11.7; then Claim 11.10's, Claim 11.12's and
  Claim 11.13's, cut to countable cofinality (541).
- note: assembly (Dec 15). REPAIR OF STUB DECOMPOSITION: split into infra_11_9_sc_root_iso,
  sc_categorical, sc_scheme (levels and the scheme G_L), sc_transport (systems to objects of G_L),
  sc_core (the back-and-forth: sc_exhaust, sc_init, sc_forth, sc_back, sc_union, sc_reflect). For
  n ≠ 0, Claim 11.10 uses the second assertion for zero axes (aec.tex 4500 "The already proved
  second assertion for zero axes"), so the zero-axis case is done first, inside this proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_11_9_remaining -/
section
/-!
# Theorem 11.9

aec.tex 4549 "We prove the two assertions in order, by the number of axes": induction along the
recursive definition of admissible families (Definition 11.1); at each shape the first assertion
comes from the lower shape's two assertions (or from the root at no axes), and the second from the
first, on a refined eligible subclass of the levels.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_9_assemble`. -/
theorem infra_11_9_remaining (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ClassifyExtend D n L μ ∧ ClassifyAmalgam D n L μ := by
  have infra_11_9_second (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
      {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) (T : Set Cardinal.{u})
      (hT : EligibleSubclass Set.univ T) (h : ∀ μ ∈ T, ClassifyExtend D n L μ) :
      ∃ T', EligibleSubclass T T' ∧ ∀ μ ∈ T', ClassifyAmalgam D n L μ := by
    classical
    have pipe : ∀ {m : ℕ} {M : Set (Finset (Fin m))} (hM : Admissible m M) (T1 : Set Cardinal.{u}),
        EligibleSubclass Set.univ T1 → (∀ μ ∈ T1, ClassifyExtend D m M μ) →
        (m ≠ 0 → ∀ μ ∈ T1, ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ) →
        ∃ T', EligibleSubclass T1 T' ∧ ∀ μ ∈ T', ClassifyAmalgam D m M μ := by
      intro m M hM T1 hT1 h1 hamal0
      obtain ⟨Tr, hTr, hroot⟩ := infra_11_9_sc_root_iso K D hD hD0 hls0 hM
      have hcat : ∀ μ ∈ T1 ∩ Tr, GLCategoricalAt D m M μ := fun μ hμ =>
        infra_11_9_sc_categorical K D (h1 μ hμ.1) (hroot μ hμ.2)
      obtain ⟨S, W, Gd, T', hT', hTt, hchosen, hembed, hlev⟩ :=
        infra_11_9_sc_scheme K D hD hD0 hls0 hM (T1 ∩ Tr) (hT1.inter hTr) hcat
          (fun μ hμ => h1 μ hμ.1) (fun hm μ hμ => hamal0 hm μ hμ.1)
      refine ⟨T', ⟨fun μ hμ => (hT'.1 hμ).1, hT'.2.1, hT'.2.2⟩, fun μ hμ => ?_⟩
      exact infra_11_9_sc_transport Gd hD hls0 (Tail.mem hTt hμ) (hlev μ hμ).2.2
        (infra_11_9_sc_core K W Gd hD hls0 T' hTt hchosen hembed hlev μ hμ)
    obtain ⟨T0, hT0, h0⟩ := infra_11_9_first_zero K D hD hls0
    obtain ⟨T0', hT0', h0'⟩ := pipe Admissible.nil T0 hT0 h0 (fun h0ne => absurd rfl h0ne)
    have hT0u : EligibleSubclass Set.univ T0' := hT0'.trans hT0
    obtain ⟨T', hT', h2⟩ := pipe hL (T ∩ T0') (hT.inter hT0u) (fun μ hμ => h μ hμ.1)
      (fun _ μ hμ => h0' μ hμ.2)
    exact ⟨T', ⟨fun μ hμ => (hT'.1 hμ).1, hT'.2.1, hT'.2.2⟩, h2⟩
  induction hL with
  | nil =>
    obtain ⟨T, hT, h1⟩ := infra_11_9_first_zero K D hD hls0
    obtain ⟨T', hT', h2⟩ := infra_11_9_second K D hD hD0 hls0 Admissible.nil T hT h1
    exact ⟨T', EligibleSubclass.trans hT' hT, fun μ hμ => ⟨h1 μ (hT'.1 hμ), h2 μ hμ⟩⟩
  | step hL hQ hup ih =>
    obtain ⟨T, hT, h12⟩ := ih
    obtain ⟨T1, hT1, h1⟩ := infra_11_9_first_step K D hD hls0 hL hQ hup T hT h12
    have hT1' : EligibleSubclass Set.univ T1 := EligibleSubclass.trans hT1 hT
    obtain ⟨T2, hT2, h2⟩ :=
      infra_11_9_second K D hD hD0 hls0 (Admissible.step hL hQ hup) T1 hT1' h1
    exact ⟨T2, EligibleSubclass.trans hT2 hT1', fun μ hμ => ⟨h1 μ (hT2.1 hμ), h2 μ hμ⟩⟩

end
end AEC
end
