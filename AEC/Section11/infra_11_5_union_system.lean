module

public import AEC.Section11.Lemma115Union

/-!
- result: Lemma 11.5, unions of same-level chains in G_L: the componentwise union with the union pieces
- excerpt: aec.tex 4376 "Every finite independent sublist and every finite dependence witness occurs at a stage. The resulting union pieces are independent and span every vertex of the componentwise union. Each contains µ elements from the first stage and has size at most µ, so all pieces still have size µ."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_5_union_system (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (μ : Cardinal.{u}) (hμ : D.lam0 ≤ μ)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ≤ μ)
    (X : I → GeometricSystem K n L) (P : ∀ i, (X i).IsPointed D) (hX : ∀ i, (X i).UniformAt μ)
    (f : ∀ {i j : I}, i ≤ j → PointedSystemMap (P i) (P j))
    (hf : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t,
      (f (hij.trans hjk)).onVertex t = ((f hjk).onVertex t).comp ((f hij).onVertex t))
    (R : ∀ i s, s ∈ L → Set ((X i).vertex s).carrier) (hR : ∀ i, (X i).IsWitnessingPartition (R i))
    (hRf : ∀ {i j : I} (hij : i ≤ j) s (hs : s ∈ L), (f hij).onVertex s '' R i s hs ⊆ R j s hs) :
    ∃ (U : GeometricSystem K n L) (PU : U.IsPointed D) (g : ∀ i, PointedSystemMap (P i) PU),
      U.UniformAt μ ∧
      (∀ {i j : I} (hij : i ≤ j) t, ((g j).onVertex t).comp ((f hij).onVertex t) = (g i).onVertex t) ∧
      (∀ t (y : (U.vertex t).carrier), ∃ i x, (g i).onVertex t x = y) ∧
      ∀ s (hs : s ∈ L), U.piece s hs = ⋃ i, (g i).onVertex s '' R i s hs := by
  -- aec.tex 4376: "take their unions ... The resulting union pieces are independent and span every
  -- vertex of the componentwise union. Each contains µ elements from the first stage and has size
  -- at most µ, so all pieces still have size µ." The componentwise union is the direct limit of
  -- Lemma 2.1 (`directLimit_in_class`) at every vertex.
  classical
  have hLV : ∀ i, (X i).LargeVertices D := fun i => (hX i).largeVertices hμ
  have hid := fun i t x => PointedSystemMap.chain_self f hf i t x
  let S : Finset (Fin n) → DirectedSystem K.τ := fun t =>
    { ι := I, nonempty := inferInstance, rel := (· ≤ ·), refl := le_refl,
      trans := fun hij hjk => le_trans hij hjk,
      directed := fun i j => ⟨max i j, le_max_left _ _, le_max_right _ _⟩,
      obj := fun i => (X i).vertex t, map := fun hij => (f hij).onVertex t,
      map_refl := fun i => Language.Embedding.ext fun x => hid i t x,
      map_trans := fun hij hjk => hf hij hjk t }
  have hlim : ∀ t, ∃ Lm : DirectLimit (S t), IsLimitInClass K Lm := fun t =>
    directLimit_in_class K (S t) (fun i => (X i).inK t) (fun hij => (f hij).onVertex_strong t)
  choose Lm hLm using hlim
  let V : Finset (Fin n) → Model K.τ := fun t => (Lm t).obj
  let c : ∀ t i, Language.Embedding K.τ ((X i).vertex t).carrier (V t).carrier :=
    fun t i => (Lm t).canon i
  have hcc : ∀ t {i j : I} (hij : i ≤ j) x, c t j ((f hij).onVertex t x) = c t i x :=
    fun t i j hij x => DFunLike.congr_fun ((Lm t).compat hij) x
  have hcs : ∀ t i, K.Strong (c t i) := fun t => (hLm t).2.1
  have hVm : ∀ t, K.Mem (V t) := fun t => (hLm t).1
  have hjoint : ∀ t (y : (V t).carrier), ∃ i x, c t i x = y := fun t => (Lm t).joint
  have hext : ∀ t {N : Model K.τ} (φ ψ : Language.Embedding K.τ (V t).carrier N.carrier),
      (∀ i x, φ (c t i x) = ψ (c t i x)) → φ = ψ := fun t N φ ψ h =>
    Language.Embedding.ext fun y => by obtain ⟨i, x, rfl⟩ := hjoint t y; exact h i x
  -- the inclusions of the union system
  have hle : ∀ s t (hst : s ⊆ t), ∃ e : Language.Embedding K.τ (V s).carrier (V t).carrier,
      K.Strong e ∧ ∀ i, e.comp (c s i) = (c t i).comp ((X i).le hst) := by
    intro s t hst
    refine (hLm s).2.2 (V t) (fun i => (c t i).comp ((X i).le hst)) (hVm t)
      (fun i => K.strong_trans _ _ ((X i).le_strong hst) (hcs t i))
      (fun {i j} hij => Language.Embedding.ext fun x => ?_)
    have h1 := DFunLike.congr_fun ((f hij).comm hst) x
    simp only [Language.Embedding.comp_apply] at h1
    show c t j ((X j).le hst ((f hij).onVertex s x)) = c t i ((X i).le hst x)
    rw [← h1]; exact hcc t hij _
  choose le hle_strong hle_spec using hle
  have hle_ap : ∀ s t (hst : s ⊆ t) i x, le s t hst (c s i x) = c t i ((X i).le hst x) :=
    fun s t hst i x => DFunLike.congr_fun (hle_spec s t hst i) x
  obtain ⟨i0⟩ := ‹Nonempty I›
  let copy : ∀ t, Language.Embedding K.τ D.M0.carrier (V t).carrier :=
    fun t => (c t i0).comp ((P i0).copy t)
  have hcopy : ∀ t i, (c t i).comp ((P i).copy t) = copy t := by
    intro t i
    have hk : ∀ j (hj : j ≤ max i i0), (c t j).comp ((P j).copy t) =
        (c t (max i i0)).comp ((P (max i i0)).copy t) := fun j hj =>
      Language.Embedding.ext fun m => by
        show c t j ((P j).copy t m) = c t (max i i0) ((P (max i i0)).copy t m)
        rw [← hcc t hj, ← DFunLike.congr_fun ((f hj).pointed t) m]; rfl
    rw [hk i (le_max_left _ _), ← hk i0 (le_max_right _ _)]
  have hcopyS : ∀ t, K.Strong (copy t) := fun t =>
    K.strong_trans _ _ ((P i0).copy_strong t) (hcs t i0)
  have hcard : ∀ t, D.lam0 ≤ Model.card (V t) := fun t =>
    (hLV i0 t).trans (Cardinal.mk_le_of_injective (c t i0).injective)
  let Mt : ∀ t, Matroid (V t).carrier := fun t =>
    pointMatroid K D hD (V t) (copy t) (hVm t) (hcopyS t) (hcard t) hls0
  have hcomap : ∀ t i, (P i).mat hD hls0 (hLV i) t = (Mt t).comap (c t i) := fun t i =>
    pointMatroid_comap K D hD hls0 _ _ _ _ (c t i) ((X i).inK t) (hVm t) ((P i).copy_strong t)
      (hcopyS t) (hcs t i) (hcopy t i) (hLV i t) (hcard t)
  have hcE : ∀ t i y, y ∈ ((P i).mat hD hls0 (hLV i) t).E → c t i y ∈ (Mt t).E := by
    intro t i y hy
    rw [hcomap t i, Matroid.comap_ground_eq] at hy
    exact hy
  -- the union pieces
  let piece : ∀ s, s ∈ L → Set (V s).carrier := fun s hs => ⋃ i, c s i '' R i s hs
  have hRcard : ∀ i s (hs : s ∈ L), #(R i s hs) = μ := by
    intro i s hs
    rw [(P i).isRelBasis_card hD hls0 (hLV i)
      (infra_11_4_piece_relbasis K D hD hls0 (X i) (P i) (hLV i) (R i) (hR i) s hs)
      (infra_11_4_piece_relbasis K D hD hls0 (X i) (P i) (hLV i) _ (P i).piece_witnessing s hs),
      (X i).piece_card s hs, (hX i).2 s hs]
  have haleph : aleph0 ≤ μ := (isLSBound_ls K).1.trans (hls0.trans hμ)
  have hpcard : ∀ s (hs : s ∈ L), #(piece s hs) = μ := by
    intro s hs
    refine le_antisymm ((Cardinal.mk_iUnion_le _).trans ?_) ?_
    · calc #I * ⨆ i, #(c s i '' R i s hs) ≤ μ * μ := by
            refine mul_le_mul' hI (ciSup_le' fun i => ?_)
            exact Cardinal.mk_image_le.trans (hRcard i s hs).le
        _ = μ := Cardinal.mul_eq_self haleph
    · rw [← hRcard i0 s hs, ← Cardinal.mk_image_eq (c s i0).injective]
      exact Cardinal.mk_le_mk_of_subset (Set.subset_iUnion (fun i => c s i '' R i s hs) i0)
  have hPcs : ∀ t, {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ piece s hs ∧ le s t hst z = y}
      ⊆ (Mt t).E := by
    rintro t _ ⟨s, hs, hst, _, ⟨_, ⟨i, rfl⟩, z, hz, rfl⟩, rfl⟩
    rw [hle_ap]
    exact hcE t i _ ((P i).piece_le_mem_E hD hls0 (hLV i) (hR i) hs hst hz)
  let U : GeometricSystem K n L :=
    { admissible := hL
      level := μ
      vertex := V
      inK := hVm
      le := fun {s t} hst => le s t hst
      le_strong := fun {s t} hst => hle_strong s t hst
      le_refl := fun s => hext s _ _ fun i x => by
        show le s s _ (c s i x) = c s i x
        rw [hle_ap, (X i).le_refl]; rfl
      le_trans := fun {s t u} hst htu => hext s _ _ fun i x => by
        show le s u _ (c s i x) = le t u htu (le s t hst (c s i x))
        rw [hle_ap, hle_ap, hle_ap, (X i).le_trans hst htu]; rfl
      indep := fun t => pointIndep D (V t) (copy t)
      inP := fun t => {x | InPointSet D (V t) (copy t) x}
      piece := piece
      pieceRank := fun _ _ => μ
      piece_card := hpcard
      span := fun t => by
        rw [pointClosureOf_pointIndep D hD (V t) (copy t) (hVm t),
          ← infra_pm_closure K D hD (V t) (copy t) (hVm t) (hcopyS t) (hcard t) hls0 (hPcs t)]
        refine ((Mt t).closure_subset_ground _).antisymm' fun x hx => ?_
        obtain ⟨i, y, rfl⟩ := hjoint t x
        have hy : y ∈ ((P i).mat hD hls0 (hLV i) t).E := by
          rw [hcomap t i, Matroid.comap_ground_eq]; exact hx
        rw [(P i).mat_E hD hls0 (hLV i) t, (P i).inP_eq_closure hD hls0 (hLV i) (hR i) t,
          hcomap t i] at hy
        refine (Mt t).closure_subset_closure ?_ (Matroid.image_closure_comap _ _ _ ⟨y, hy, rfl⟩)
        rintro _ ⟨_, ⟨s, hs, hst, z, hz, rfl⟩, rfl⟩
        exact ⟨s, hs, hst, c s i z, Set.mem_iUnion.2 ⟨i, z, hz, rfl⟩, hle_ap s t hst i z⟩ }
  -- the top pieces of all stages
  have htop : ∀ {i k : I} (hik : i ≤ k) s (hs : s ∈ L) (z : ((X i).vertex s).carrier),
      z ∈ R i s hs → c Finset.univ i ((X i).le (Finset.subset_univ s) z) =
        c Finset.univ k ((X k).le (Finset.subset_univ s) ((f hik).onVertex s z)) ∧
        (f hik).onVertex s z ∈ R k s hs := by
    intro i k hik s hs z hz
    refine ⟨?_, hRf hik s hs ⟨z, hz, rfl⟩⟩
    have h1 := DFunLike.congr_fun ((f hik).comm (Finset.subset_univ s)) z
    simp only [Language.Embedding.comp_apply] at h1
    rw [← h1, hcc]
  let PU : U.IsPointed D :=
    { copy := copy
      copy_strong := hcopyS
      copy_delta := fun t => D.Delta_strong _ (V t) _ (c t i0) ((X i0).inK t) (hVm t) (hcs t i0)
        ((P i0).copy_delta t)
      copy_comm := fun {s t} hst => Language.Embedding.ext fun m => by
        show le s t hst (c s i0 ((P i0).copy s m)) = c t i0 ((P i0).copy t m)
        rw [hle_ap, ← DFunLike.congr_fun ((P i0).copy_comm hst) m]; rfl
      inP_eq := fun t => rfl
      indep_eq := fun t S => Iff.rfl
      piece_disjoint := fun s hs t ht hne => by
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, z, hz, rfl⟩, rfl⟩ ⟨_, ⟨_, ⟨j, rfl⟩, z', hz', rfl⟩, he⟩
        change le _ _ _ (c t j z') = le _ _ _ (c s i z) at he
        rw [hle_ap, hle_ap] at he
        obtain ⟨e1, m1⟩ := htop (le_max_left i j) s hs z hz
        obtain ⟨e2, m2⟩ := htop (le_max_right i j) t ht z' hz'
        rw [e1, e2] at he
        exact Set.disjoint_left.1 ((hR (max i j)).1 s hs t ht hne) ⟨_, m1, rfl⟩
          ⟨_, m2, (c _ _).injective he⟩
      piece_indep := fun F hF hsub => by
        let T : I → Set (V Finset.univ).carrier := fun k => c Finset.univ k ''
          {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ R k s hs ∧ (X k).le (Finset.subset_univ s) z = y}
        have hdir : Directed (· ⊆ ·) T := by
          intro i j
          refine ⟨max i j, ?_, ?_⟩ <;>
          · rintro _ ⟨_, ⟨s, hs, z, hz, rfl⟩, rfl⟩
            obtain ⟨e1, m1⟩ := htop (by first | exact le_max_left i j | exact le_max_right i j)
              s hs z hz
            exact ⟨_, ⟨s, hs, _, m1, rfl⟩, e1.symm⟩
        obtain ⟨k, hk⟩ := hdir.exists_mem_subset_of_finset_subset_biUnion (s := hF.toFinset)
          (fun y hy => by
            rw [Set.Finite.coe_toFinset] at hy
            obtain ⟨s, hs, _, ⟨_, ⟨i, rfl⟩, z, hz, rfl⟩, rfl⟩ := hsub hy
            refine Set.mem_iUnion.2 ⟨i, _, ⟨s, hs, z, hz, rfl⟩, ?_⟩
            exact (hle_ap s Finset.univ (Finset.subset_univ s) i z).symm)
        rw [Set.Finite.coe_toFinset] at hk
        set F' := c Finset.univ k ⁻¹' F ∩
          {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ R k s hs ∧ (X k).le (Finset.subset_univ s) z = y}
        have hFF' : c Finset.univ k '' F' = F := by
          ext y; constructor
          · rintro ⟨x, hx, rfl⟩; exact hx.1
          · intro hy; obtain ⟨x, hx, rfl⟩ := hk hy; exact ⟨x, ⟨hy, hx⟩, rfl⟩
        have hF'fin : F'.Finite :=
          (hF.preimage (c _ k).injective.injOn).subset Set.inter_subset_left
        have hind : pointIndep D ((X k).vertex Finset.univ) ((P k).copy Finset.univ) F' :=
          ((P k).indep_eq _ _).1 ((hR k).2.1 F' hF'fin Set.inter_subset_right)
        rw [← hFF']
        exact (pointIndep_map_iff K D hD _ (V Finset.univ) _ (copy Finset.univ) (c Finset.univ k)
          ((X k).inK _) (hVm _) ((P k).copy_strong _) (hcs _ k) (hcopy _ k) (hLV k _) hls0 F').1
          hind }
  have hUw : U.IsWitnessingPartition U.piece := PU.piece_witnessing
  let g : ∀ i, PointedSystemMap (P i) PU := fun i =>
    { onVertex := fun t => c t i
      onVertex_strong := fun t => hcs t i
      comm := fun {s t} hst => (hle_spec s t hst i).symm
      pointed := fun t => hcopy t i
      extends_witness := ⟨R i, U.piece, hR i, hUw,
        fun s hs => Set.subset_iUnion (fun i => c s i '' R i s hs) i⟩ }
  exact ⟨U, PU, g, ⟨rfl, fun _ _ => rfl⟩, fun {i j} hij t => (Lm t).compat hij,
    fun t y => hjoint t y, fun s hs => rfl⟩

end
end AEC
