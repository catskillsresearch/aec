module

public import AEC.Section11.Lemma115Union

@[expose] public section
/-! ### From infra_11_5_coherence -/
section
/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), coherence of arrows
- excerpt: aec.tex 4362 "and satisfy coherence"; 4366 "For coherence, suppose X ⊆ Y, and both embed by arrows in Z. Independence over D_t(X) implies independence over D_t(Z), and hence over its subset D_t(Y). Componentwise coherence is the AEC coherence axiom."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_5_coherence (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ → Lemma115Coherence D n L μ := by
  -- aec.tex 4366: "For coherence, suppose X ⊆ Y, and both embed by arrows in Z. Independence over
  -- D_t(X) implies independence over D_t(Z), and hence over its subset D_t(Y). Componentwise
  -- coherence is the AEC coherence axiom."
  refine ⟨D.lam0, fun μ hμ X Y Z PX PY PZ hX f g i hi hic hgi => ?_⟩
  have hXL : X.LargeVertices D := hX.largeVertices hμ
  have hYL : Y.LargeVertices D := fun t =>
    (hXL t).trans (Cardinal.mk_le_of_injective (i t).injective)
  have hZL : Z.LargeVertices D := fun t =>
    (hYL t).trans (Cardinal.mk_le_of_injective (g.onVertex t).injective)
  let e : PointedSystemEmb PX PY :=
    { onVertex := i
      onVertex_strong := fun t =>
        K.coherence (i t) (f.onVertex t) (g.onVertex t) (f.onVertex_strong t)
          (g.onVertex_strong t) (hgi t)
      comm := hi
      pointed := hic }
  have hpres : e.PreservesRelIndep := by
    intro t F hFfin hF
    obtain ⟨R0, Q0, hR0, hQ0, h0⟩ := g.extends_witness
    have h1 := PointedSystemMap.preservesRelIndep K D hD hls0 hXL hZL f t F hFfin hF
    refine PointedSystemEmb.indepOver_reflect hD hls0 hYL hZL g.toEmb hR0 hQ0 h0 t _ ?_
    rw [Set.image_image]
    have heq : (fun x => g.toEmb.onVertex t (e.onVertex t x)) = f.toEmb.onVertex t :=
      funext fun x => DFunLike.congr_fun (hgi t) x
    rw [heq]; exact h1
  obtain ⟨Q, hQ, hRQ⟩ := infra_11_4_extend_of_preserves K D hD hls0 X Y PX PY hXL hYL e hpres
    X.piece PX.piece_witnessing
  let h : PointedSystemMap PX PY :=
    { onVertex := i
      onVertex_strong := e.onVertex_strong
      comm := hi
      pointed := hic
      extends_witness := ⟨X.piece, Q, PX.piece_witnessing, hQ, hRQ⟩ }
  exact ⟨h, fun t => rfl⟩

end
end AEC
end

/-! ### From infra_11_5_comp -/
section
/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), composition of arrows
- excerpt: aec.tex 4362 "Arrows compose"; 4366 "Composition follows from the relative independence criterion."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_5_comp (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ → Lemma115Comp D n L μ := by
  -- aec.tex 4366 "Composition follows from the relative independence criterion": both arrows
  -- preserve relative independence (Lemma 11.4), hence so does the composite, which is therefore
  -- an arrow (Lemma 11.4: partitions extend along preserving embeddings).
  refine ⟨D.lam0, fun μ hμ X Y Z PX PY PZ hX f g => ?_⟩
  have hXL : X.LargeVertices D := hX.largeVertices hμ
  have hYL : Y.LargeVertices D := fun t =>
    (hXL t).trans (Cardinal.mk_le_of_injective (f.onVertex t).injective)
  have hZL : Z.LargeVertices D := fun t =>
    (hYL t).trans (Cardinal.mk_le_of_injective (g.onVertex t).injective)
  let e : PointedSystemEmb PX PZ :=
    { onVertex := fun t => (g.onVertex t).comp (f.onVertex t)
      onVertex_strong := fun t => K.strong_trans _ _ (f.onVertex_strong t) (g.onVertex_strong t)
      comm := fun {s t} h => Language.Embedding.ext fun x => by
        have h1 := DFunLike.congr_fun (f.comm h) x
        have h2 := DFunLike.congr_fun (g.comm h) (f.onVertex s x)
        simp only [Language.Embedding.comp_apply] at h1 h2 ⊢
        rw [h1, h2]
      pointed := fun t => Language.Embedding.ext fun m => by
        have h1 := DFunLike.congr_fun (f.pointed t) m
        have h2 := DFunLike.congr_fun (g.pointed t) m
        simp only [Language.Embedding.comp_apply] at h1 h2 ⊢
        rw [h1, h2] }
  have hpres : e.PreservesRelIndep := by
    intro t F hFfin hF
    have h1 := PointedSystemMap.preservesRelIndep K D hD hls0 hXL hYL f t F hFfin hF
    have h2 := PointedSystemMap.preservesRelIndep K D hD hls0 hYL hZL g t _ (hFfin.image _) h1
    rwa [Set.image_image] at h2
  obtain ⟨Q, hQ, hRQ⟩ := infra_11_4_extend_of_preserves K D hD hls0 X Z PX PZ hXL hZL e hpres
    X.piece PX.piece_witnessing
  let h : PointedSystemMap PX PZ :=
    { onVertex := e.onVertex
      onVertex_strong := e.onVertex_strong
      comm := e.comm
      pointed := e.pointed
      extends_witness := ⟨X.piece, Q, PX.piece_witnessing, hQ, hRQ⟩ }
  exact ⟨h, fun t => rfl⟩

end
end AEC
end

/-! ### From infra_11_5_union_pieces -/
section
/-!
- result: Lemma 11.5, unions of same-level chains in G_L: compatible witnessing partitions along the chain
- excerpt: aec.tex 4376 "For a continuous chain, extend witnessing pieces successively using Lemma 11.4, and take their unions at limit stages. ... For a chain which is not initially continuous, insert its earlier unions: the preceding construction applies recursively"
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_5_union_pieces (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (μ : Cardinal.{u}) (hμ : D.lam0 ≤ μ)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (X : I → GeometricSystem K n L) (P : ∀ i, (X i).IsPointed D) (hX : ∀ i, (X i).UniformAt μ)
    (f : ∀ {i j : I}, i ≤ j → PointedSystemMap (P i) (P j))
    (hf : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t,
      (f (hij.trans hjk)).onVertex t = ((f hjk).onVertex t).comp ((f hij).onVertex t)) :
    ∃ R : ∀ i s, s ∈ L → Set ((X i).vertex s).carrier, (∀ i, (X i).IsWitnessingPartition (R i)) ∧
      ∀ {i j : I} (hij : i ≤ j) s (hs : s ∈ L), (f hij).onVertex s '' R i s hs ⊆ R j s hs := by
  -- aec.tex 4376: "extend witnessing pieces successively using Lemma 11.4, and take their unions
  -- at limit stages". At every stage `j` the images of the earlier pieces form a directed union of
  -- relatively independent sets (arrows preserve relative independence, Lemma 11.4); extend it to a
  -- relative basis (4364) and assemble (Lemma 11.4, first assertion).
  classical
  have hLV : ∀ i, (X i).LargeVertices D := fun i => (hX i).largeVertices hμ
  let ext : ∀ j s, s ∈ L → Set ((X j).vertex s).carrier → Set ((X j).vertex s).carrier :=
    fun j s hs S => if h : ∃ B, S ⊆ B ∧ (X j).IsRelBasis s B then h.choose else S
  let Fn : ∀ j : I, (∀ i, i < j → ∀ s, s ∈ L → Set ((X i).vertex s).carrier) →
      ∀ s, s ∈ L → Set ((X j).vertex s).carrier :=
    fun j rec s hs => ext j s hs (⋃ p : {i // i < j}, (f p.2.le).onVertex s '' rec p.1 p.2 s hs)
  let R : ∀ i s, s ∈ L → Set ((X i).vertex s).carrier := (wellFounded_lt (α := I)).fix Fn
  have hReq : ∀ j s (hs : s ∈ L), R j s hs =
      ext j s hs (⋃ p : {i // i < j}, (f p.2.le).onVertex s '' R p.1 s hs) := fun j s hs => by
    have := (wellFounded_lt (α := I)).fix_eq Fn j
    exact congrFun (congrFun this s) hs
  -- `f` at `i ≤ i` is the identity
  have hid : ∀ i t (x : ((X i).vertex t).carrier), (f (le_refl i)).onVertex t x = x := by
    intro i t x
    have h := DFunLike.congr_fun (hf (le_refl i) (le_refl i) t) x
    exact ((f (le_refl i)).onVertex t).injective h.symm
  have key : ∀ j, (∀ s (hs : s ∈ L), (X j).IsRelBasis s (R j s hs)) ∧
      ∀ i (hij : i < j) s (hs : s ∈ L), (f hij.le).onVertex s '' R i s hs ⊆ R j s hs := by
    intro j
    induction j using WellFoundedLT.induction with
    | _ j ih =>
    have hS : ∀ s (hs : s ∈ L), (X j).IndepOver s
        (⋃ p : {i // i < j}, (f p.2.le).onVertex s '' R p.1 s hs) := by
      intro s hs
      refine GeometricSystem.IndepOver.iUnion ?_ fun p => ?_
      · intro p q
        rcases le_total p.1 q.1 with hpq | hqp
        · refine ⟨q, ?_, subset_rfl⟩
          rcases hpq.lt_or_eq with hlt | heq
          · rintro _ ⟨x, hx, rfl⟩
            refine ⟨(f hlt.le).onVertex s x, (ih q.1 q.2).2 p.1 hlt s hs ⟨x, hx, rfl⟩, ?_⟩
            exact (DFunLike.congr_fun (hf hlt.le q.2.le s) x).symm
          · have : p = q := Subtype.ext heq
            subst this; exact subset_rfl
        · refine ⟨p, subset_rfl, ?_⟩
          rcases hqp.lt_or_eq with hlt | heq
          · rintro _ ⟨x, hx, rfl⟩
            refine ⟨(f hlt.le).onVertex s x, (ih p.1 p.2).2 q.1 hlt s hs ⟨x, hx, rfl⟩, ?_⟩
            exact (DFunLike.congr_fun (hf hlt.le p.2.le s) x).symm
          · have : q = p := Subtype.ext heq
            subst this; exact subset_rfl
      · exact (PointedSystemMap.preservesRelIndep K D hD hls0 (hLV _) (hLV _) (f p.2.le)).image
          ((ih p.1 p.2).1 s hs).1
    have hext : ∀ s (hs : s ∈ L),
        (⋃ p : {i // i < j}, (f p.2.le).onVertex s '' R p.1 s hs) ⊆ R j s hs ∧
          (X j).IsRelBasis s (R j s hs) := by
      intro s hs
      have hex := infra_11_4_extend_relbasis K D hD hls0 (X j) (P j) (hLV j) s _ (hS s hs)
      rw [hReq j s hs]
      simp only [ext, hex, ↓reduceDIte]
      exact hex.choose_spec
    refine ⟨fun s hs => (hext s hs).2, fun i hij s hs => ?_⟩
    exact (Set.subset_iUnion (fun p : {i // i < j} => (f p.2.le).onVertex s '' R p.1 s hs)
      ⟨i, hij⟩).trans (hext s hs).1
  refine ⟨R, fun i => infra_11_4_assemble K D hD hls0 (X i) (P i) (hLV i) (R i)
    (key i).1, fun {i j} hij s hs => ?_⟩
  rcases hij.lt_or_eq with hlt | rfl
  · exact (key j).2 i hlt s hs
  · rintro _ ⟨x, hx, rfl⟩
    rw [hid]; exact hx

end
end AEC
end

/-! ### From infra_11_5_union_system -/
section
/-!
- result: Lemma 11.5, unions of same-level chains in G_L: the componentwise union with the union pieces
- excerpt: aec.tex 4376 "Every finite independent sublist and every finite dependence witness occurs at a stage. The resulting union pieces are independent and span every vertex of the componentwise union. Each contains µ elements from the first stage and has size at most µ, so all pieces still have size µ."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_5_union_system (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (μ : Cardinal.{u}) (hμ : D.lam0 ≤ μ)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (X : I → GeometricSystem K n L) (P : ∀ i, (X i).IsPointed D) (hX : ∀ i, (X i).UniformAt μ)
    (f : ∀ {i j : I}, i ≤ j → PointedSystemMap (P i) (P j))
    (hf : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t,
      (f (hij.trans hjk)).onVertex t = ((f hjk).onVertex t).comp ((f hij).onVertex t))
    (hsize : #I ≤ μ ∨ ∀ t, ∃ A : Set (Σ i, ((X i).vertex t).carrier), #A ≤ μ ∧
      ∀ i (x : ((X i).vertex t).carrier), ∃ p, p ∈ A ∧ ∃ (k : I) (hik : i ≤ k)
        (hpk : p.1 ≤ k), (f hik).onVertex t x = (f hpk).onVertex t p.2)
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
  have haleph : aleph0 ≤ μ := (hasLSTBound_lsNumber K).1.trans (hls0.trans hμ)
  have hpcard : ∀ s (hs : s ∈ L), #(piece s hs) = μ := by
    intro s hs
    refine le_antisymm ?_ ?_
    · rcases hsize with hI | hcover
      · refine ((Cardinal.mk_iUnion_le _).trans ?_)
        calc #I * ⨆ i, #(c s i '' R i s hs) ≤ μ * μ := by
                refine mul_le_mul' hI (ciSup_le' fun i => ?_)
                exact Cardinal.mk_image_le.trans (hRcard i s hs).le
          _ = μ := Cardinal.mul_eq_self haleph
      · obtain ⟨A, hA, hAcover⟩ := hcover s
        let toV : A → (V s).carrier := fun p => c s p.val.1 p.val.2
        have hsurj : Function.Surjective toV := by
          intro y
          obtain ⟨i, x, rfl⟩ := hjoint s y
          obtain ⟨p, hp, k, hik, hpk, hEq⟩ := hAcover i x
          refine ⟨⟨p, hp⟩, ?_⟩
          dsimp [toV]
          calc
            c s p.1 p.2 = c s k ((f hpk).onVertex s p.2) := (hcc s hpk p.2).symm
            _ = c s k ((f hik).onVertex s x) := congrArg (c s k) hEq.symm
            _ = c s i x := hcc s hik x
        have hVcard : #(V s).carrier ≤ μ :=
          (Cardinal.mk_le_of_surjective hsurj).trans hA
        exact (Cardinal.mk_subtype_le (fun x : (V s).carrier => x ∈ piece s hs)).trans hVcard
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
      root_diagram := D.HasDiagram_strong _ (V ∅) _ (c ∅ i0) ((X i0).inK ∅) (hVm ∅) (hcs ∅ i0)
        (P i0).root_diagram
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
end

/-! ### From infra_11_5_union_system_inf -/
section
/-!
- result: Lemma 11.5, unions of same-level chains in G_L: the componentwise union with the union pieces
- excerpt: aec.tex 4376 "Every finite independent sublist and every finite dependence witness occurs at a stage. The resulting union pieces are independent and span every vertex of the componentwise union. Each contains µ elements from the first stage and has size at most µ, so all pieces still have size µ."
- source: source/openai-tex/build/sections/11-geometric-systems.tex:184-188
- step: Lemma 11.5 union clause, with the level only assumed infinite.
- note: copy (Dec 14) of `infra_11_5_union_system` (same statement and proof except as noted), REPAIR OF STUB DECOMPOSITION for the limit step of Claim 11.10: the hypothesis `D.lam0 ≤ μ` is replaced by `ℵ₀ ≤ μ`. It was used only for large vertices, which pointed systems already have through their copies of M₀ (`D.card_eq`), and for `ℵ₀ ≤ μ`. `infra_11_10_tb_build` assumes no bound λ₀ ≤ µ, and eligible levels are infinite (aec.tex 2088, Convention 5.1).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_5_union_system_inf (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (X : I → GeometricSystem K n L) (P : ∀ i, (X i).IsPointed D) (hX : ∀ i, (X i).UniformAt μ)
    (f : ∀ {i j : I}, i ≤ j → PointedSystemMap (P i) (P j))
    (hf : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t,
      (f (hij.trans hjk)).onVertex t = ((f hjk).onVertex t).comp ((f hij).onVertex t))
    (hsize : #I ≤ μ ∨ ∀ t, ∃ A : Set (Σ i, ((X i).vertex t).carrier), #A ≤ μ ∧
      ∀ i (x : ((X i).vertex t).carrier), ∃ p, p ∈ A ∧ ∃ (k : I) (hik : i ≤ k)
        (hpk : p.1 ≤ k), (f hik).onVertex t x = (f hpk).onVertex t p.2)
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
  have hLV : ∀ i, (X i).LargeVertices D := fun i t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective ((P i).copy t).injective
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
  have haleph : aleph0 ≤ μ := hμ
  have hpcard : ∀ s (hs : s ∈ L), #(piece s hs) = μ := by
    intro s hs
    refine le_antisymm ?_ ?_
    · rcases hsize with hI | hcover
      · refine ((Cardinal.mk_iUnion_le _).trans ?_)
        calc #I * ⨆ i, #(c s i '' R i s hs) ≤ μ * μ := by
                refine mul_le_mul' hI (ciSup_le' fun i => ?_)
                exact Cardinal.mk_image_le.trans (hRcard i s hs).le
          _ = μ := Cardinal.mul_eq_self haleph
      · obtain ⟨A, hA, hAcover⟩ := hcover s
        let toV : A → (V s).carrier := fun p => c s p.val.1 p.val.2
        have hsurj : Function.Surjective toV := by
          intro y
          obtain ⟨i, x, rfl⟩ := hjoint s y
          obtain ⟨p, hp, k, hik, hpk, hEq⟩ := hAcover i x
          refine ⟨⟨p, hp⟩, ?_⟩
          dsimp [toV]
          calc
            c s p.1 p.2 = c s k ((f hpk).onVertex s p.2) := (hcc s hpk p.2).symm
            _ = c s k ((f hik).onVertex s x) := congrArg (c s k) hEq.symm
            _ = c s i x := hcc s hik x
        have hVcard : #(V s).carrier ≤ μ :=
          (Cardinal.mk_le_of_surjective hsurj).trans hA
        exact (Cardinal.mk_subtype_le (fun x : (V s).carrier => x ∈ piece s hs)).trans hVcard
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
      root_diagram := D.HasDiagram_strong _ (V ∅) _ (c ∅ i0) ((X i0).inK ∅) (hVm ∅) (hcs ∅ i0)
        (P i0).root_diagram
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
end

/-! ### From infra_11_5_union_upper -/
section
/-!
- result: Lemma 11.5, unions of same-level chains in G_L: the union maps by an arrow into every common upper bound
- excerpt: aec.tex 4378 "If each stage maps by an arrow into Z, a finite tuple independent over the lower span of the union is independent over the lower span at any stage containing it. Its image is independent over D_t(Z). The componentwise AEC common-upper-bound axiom supplies the strong maps, so the union map is an arrow. This argument also permits a larger level for Z."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_5_union_upper (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (μ : Cardinal.{u}) (hμ : D.lam0 ≤ μ)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (X : I → GeometricSystem K n L) (P : ∀ i, (X i).IsPointed D) (hX : ∀ i, (X i).UniformAt μ)
    (f : ∀ {i j : I}, i ≤ j → PointedSystemMap (P i) (P j))
    (hf : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t,
      (f (hij.trans hjk)).onVertex t = ((f hjk).onVertex t).comp ((f hij).onVertex t))
    (R : ∀ i s, s ∈ L → Set ((X i).vertex s).carrier) (hR : ∀ i, (X i).IsWitnessingPartition (R i))
    (hRf : ∀ {i j : I} (hij : i ≤ j) s (hs : s ∈ L), (f hij).onVertex s '' R i s hs ⊆ R j s hs)
    (U : GeometricSystem K n L) (PU : U.IsPointed D) (g : ∀ i, PointedSystemMap (P i) PU)
    (hU : U.UniformAt μ)
    (hg : ∀ {i j : I} (hij : i ≤ j) t,
      ((g j).onVertex t).comp ((f hij).onVertex t) = (g i).onVertex t)
    (hcov : ∀ t (y : (U.vertex t).carrier), ∃ i x, (g i).onVertex t x = y)
    (hpiece : ∀ s (hs : s ∈ L), U.piece s hs = ⋃ i, (g i).onVertex s '' R i s hs) :
    ∀ ν, μ ≤ ν → ∀ (Z : GeometricSystem K n L) (PZ : Z.IsPointed D), Z.UniformAt ν →
      ∀ (h : ∀ i, PointedSystemMap (P i) PZ),
        (∀ {i j : I} (hij : i ≤ j) t,
          ((h j).onVertex t).comp ((f hij).onVertex t) = (h i).onVertex t) →
        ∃ v : PointedSystemMap PU PZ, ∀ i t,
          (v.onVertex t).comp ((g i).onVertex t) = (h i).onVertex t := by
  -- aec.tex 4378: "If each stage maps by an arrow into Z, a finite tuple independent over the
  -- lower span of the union is independent over the lower span at any stage containing it. Its
  -- image is independent over D_t(Z). The componentwise AEC common-upper-bound axiom supplies the
  -- strong maps, so the union map is an arrow. This argument also permits a larger level for Z."
  intro ν hν Z PZ hZ h hh
  classical
  have hLV : ∀ i, (X i).LargeVertices D := fun i => (hX i).largeVertices hμ
  have hUL : U.LargeVertices D := hU.largeVertices hμ
  have hZL : Z.LargeVertices D := hZ.largeVertices (hμ.trans hν)
  have hlift : ∀ t, ∃ v : Language.Embedding K.τ (U.vertex t).carrier (Z.vertex t).carrier,
      K.Strong v ∧ ∀ i, v.comp ((g i).onVertex t) = (h i).onVertex t := fun t =>
    chain_lift K (fun i => (X i).vertex t) (fun hij => (f hij).onVertex t)
      (fun i x => PointedSystemMap.chain_self f hf i t x) (fun hij hjk => hf hij hjk t)
      (fun i => (X i).inK t) (fun hij => (f hij).onVertex_strong t) (U.vertex t) (U.inK t)
      (fun i => (g i).onVertex t) (fun i => (g i).onVertex_strong t) (fun hij => hg hij t)
      (hcov t) (Z.vertex t) (Z.inK t) (fun i => (h i).onVertex t)
      (fun i => (h i).onVertex_strong t) (fun hij => hh hij t)
  choose v hvs hv using hlift
  have hv' : ∀ i t x, v t ((g i).onVertex t x) = (h i).onVertex t x := fun i t x =>
    DFunLike.congr_fun (hv t i) x
  obtain ⟨i0⟩ := ‹Nonempty I›
  let e : PointedSystemEmb PU PZ :=
    { onVertex := v
      onVertex_strong := hvs
      comm := fun {s t} hst => Language.Embedding.ext fun y => by
        obtain ⟨i, x, rfl⟩ := hcov s y
        have h1 := DFunLike.congr_fun ((g i).comm hst) x
        have h2 := DFunLike.congr_fun ((h i).comm hst) x
        simp only [Language.Embedding.comp_apply] at h1 h2 ⊢
        rw [← h1, hv', hv', h2]
      pointed := fun t => by
        rw [← (g i0).pointed t, ← (h i0).pointed t]
        exact Language.Embedding.ext fun m => hv' i0 t _ }
  have hrange : ∀ t {i k : I}, i ≤ k →
      Set.range ((g i).onVertex t) ⊆ Set.range ((g k).onVertex t) := by
    rintro t i k hik _ ⟨x, rfl⟩
    exact ⟨(f hik).onVertex t x, DFunLike.congr_fun (hg hik t) x⟩
  have hpres : e.PreservesRelIndep := by
    intro t F hFfin hF
    have hdir : Directed (· ⊆ ·) (fun i => Set.range ((g i).onVertex t)) := fun i j =>
      ⟨max i j, hrange t (le_max_left i j), hrange t (le_max_right i j)⟩
    obtain ⟨i, hi⟩ := hdir.exists_mem_subset_of_finset_subset_biUnion (s := hFfin.toFinset)
      (fun y _ => by obtain ⟨i, x, rfl⟩ := hcov t y; exact Set.mem_iUnion.2 ⟨i, x, rfl⟩)
    rw [Set.Finite.coe_toFinset] at hi
    have hFF' : (g i).onVertex t '' ((g i).onVertex t ⁻¹' F) = F :=
      Set.image_preimage_eq_of_subset hi
    have hF' : (X i).IndepOver t ((g i).onVertex t ⁻¹' F) :=
      PointedSystemEmb.indepOver_reflect hD hls0 (hLV i) hUL (g i).toEmb (hR i)
        PU.piece_witnessing (fun s hs => by
          rw [hpiece s hs]; exact Set.subset_iUnion (fun i => (g i).onVertex s '' R i s hs) i)
        t _ (by rw [show (g i).toEmb.onVertex t = (g i).onVertex t from rfl, hFF']; exact hF)
    have := (PointedSystemMap.preservesRelIndep K D hD hls0 (hLV i) hZL (h i)).image hF'
    rw [← hFF', Set.image_image]
    have heq : (fun x => e.onVertex t ((g i).onVertex t x)) = (h i).toEmb.onVertex t :=
      funext fun x => hv' i t x
    rw [heq]; exact this
  obtain ⟨Q, hQ, hRQ⟩ := infra_11_4_extend_of_preserves K D hD hls0 U Z PU PZ hUL hZL e hpres
    U.piece PU.piece_witnessing
  let w : PointedSystemMap PU PZ :=
    { onVertex := v
      onVertex_strong := hvs
      comm := e.comm
      pointed := e.pointed
      extends_witness := ⟨U.piece, Q, PU.piece_witnessing, hQ, hRQ⟩ }
  exact ⟨w, fun i t => hv t i⟩

end
end AEC
end

/-! ### From infra_11_5_union -/
section
/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), unions of same-level chains and the common upper bound
- excerpt: aec.tex 4362 "Same-level chains of total size the level have unions in G_L, with the common-upperbound clause also for arrows into a larger eligible level"; 4368 "For a continuous chain, extend witnessing pieces successively using Lemma 11.4, and take their unions at limit stages ... so all pieces still have size µ"; 4370 "If each stage maps by an arrow into Z ... The componentwise AEC common-upper-bound axiom supplies the strong maps, so the union map is an arrow. This argument also permits a larger level for Z."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_5_union (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ → Lemma115Union D n L μ := by
  refine ⟨D.lam0, fun μ hμ I _ _ _ hI X P hX f hf => ?_⟩
  obtain ⟨R, hR, hRf⟩ := infra_11_5_union_pieces K D hD hls0 hL μ hμ I X P hX f hf
  obtain ⟨U, PU, g, hU, hg, hcov, hpiece⟩ :=
    infra_11_5_union_system K D hD hls0 hL μ hμ I X P hX f hf (Or.inl hI) R hR hRf
  exact ⟨U, PU, g, hU, hg, hcov,
    infra_11_5_union_upper K D hD hls0 hL μ hμ I X P hX f hf R hR hRf U PU g hU hg hcov hpiece⟩

end
end AEC
end
