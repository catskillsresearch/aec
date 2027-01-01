module

public import AEC.Section4.BoundedDiagramLift
public import AEC.Section12.SplitLastAxis
public import AEC.Section12.FaceTransport
public import AEC.Section12.ResultsSupport
public import AEC.Section12.StepOfShape
public import AEC.Section11.Infra_11_5_a
public import AEC.Section11.GLSchemeBase
public import AEC.Section11.JointFreshness
public import AEC.Section11.Claim1110
public import AEC.Section12.BranchTree
public import AEC.Section12.UpperTree
public import AEC.Section4.StabilizedTypeDiagram
public import AEC.Section12.StrictTree
public import AEC.Section11.Claim1112Bounded
public import AEC.Section11.Infra_11_10_s0_a
public import AEC.Section12.JointDiagram

@[expose] public section
/-! ### From infra_12_3_fail_reindex -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:90-94
- step: (b4) reindexing: a difference of bounded diagrams persists under a bijective reindexing of the lists (used to read the failing occurrence list as f followed by the upper test).
- excerpt: aec.tex 4690 "choose bounded lists f from X⁻ and d⁻ from the proper vertices of Y⁻ witnessing failure ... All occurrences from the lower layer may be included in f; all the remaining occurrences lie in these upper proper vertices."
- note: proved (Dec 15) from `StabilizedTypeDiagram.same_relevel` along the inverse reindexing. Split (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_failing` (split into minus child, image witness, plus child, reindexing, failing lists and assembly); no hypothesis beyond `infra_12_3_up_failing`'s own.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_fail_reindex {K : AbstractElementaryClass.{u}} (SD : StabilizedTypeDiagram K)
    {σ : Cardinal.{u}} {α γ : Type u} {M N : Model K.τ} (hα : #α ≤ σ) (hγ : #γ ≤ σ)
    (hσ : aleph0 ≤ σ) (hM : K.Mem M) (hN : K.Mem N)
    (hMc : SD.t σ ≤ Model.card M) (hNc : SD.t σ ≤ Model.card N)
    (hMl : SD.t (lsNumber K) ≤ Model.card M) (hNl : SD.t (lsNumber K) ≤ Model.card N)
    (xs : α → M.carrier) (ys : α → N.carrier) (e : γ ≃ α)
    (hns : ¬ SD.same hα hM hN hMc hNc xs ys) :
    ¬ SD.same hγ hM hN hMc hNc (fun c => xs (e c)) (fun c => ys (e c)) := by
  intro hs
  apply hns
  have hc : ∀ {P : Model K.τ}, SD.t σ ≤ Model.card P → SD.t (lsNumber K) ≤ Model.card P →
      SD.t (max σ (lsNumber K)) ≤ Model.card P := fun h1 h2 => by
    rcases le_total σ (lsNumber K) with h | h
    · rw [max_eq_right h]; exact h2
    · rw [max_eq_left h]; exact h1
  have := SD.same_relevel hγ hσ hσ (le_max_left _ _) (le_max_left _ _) (le_max_right _ _) hM hN
    hMc hNc (hc hMc hMl) (hc hNc hNl) hMc hNc _ _ hs hα e.symm
  simpa using this

end
end AEC
end

/-! ### From infra_12_3_pf_boundary -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:155-164
- step: (d1.iii) the boundary prescription on the glued (k+1)-axis systems: on the lower faces castUp t it is a₂ ∘ α_t ∘ a₁⁻¹ (α the restriction of b), on the proper upper faces withLast t it is b₂ ∘ β_t ∘ b₁⁻¹ (β the upper maps already built); these commute with all inclusions and preserve the copies.
- excerpt: aec.tex 4714 "Process all proper subsets s ⊊ a in increasing cardinality. Consider the restriction of the plus step to the axes s ∪ {k} and the corresponding restriction of R_i → R_{i+1}. On the base vertex, the prescribed map is (b_η)_s. On every other proper vertex it is either a restriction of that map or one of the upper maps already constructed at a proper subset of s. These maps commute on all indicated subfaces by construction. The restriction has at most n - 1 axes, so the induction hypothesis lifts this boundary prescription onto its upper vertex."; 4364 (Lemma 11.5) "Restriction to any subset of axes preserves systems and arrows, and splitting off the last axis identifies a system of shape L' with an arrow X → Y in G_L such that the complementary piece at s has size µ for s ∈ Q and is empty for s ∉ Q."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_plus_face` (restriction, gluing, boundary prescription, read-off, and the assembly); no hypothesis beyond `infra_12_3_plus_face`'s own.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem castUp_toOld_eq {k : ℕ} {u : Finset (Fin (k + 1))} (h : Fin.last k ∉ u) :
    castUp k (toOld k u) = u := by
  ext x
  induction x using Fin.lastCases with
  | last => exact iff_of_false (last_not_mem_castUp _ _) h
  | cast i =>
    rw [castUp, show i.castSucc = Fin.castSuccEmb i from rfl, Finset.mem_map', mem_toOld]
    rfl

theorem withLast_toOld_eq {k : ℕ} {u : Finset (Fin (k + 1))} (h : Fin.last k ∈ u) :
    withLast k (toOld k u) = u := by
  ext x
  induction x using Fin.lastCases with
  | last => exact iff_of_true (last_mem_withLast _ _) h
  | cast i =>
    rw [withLast, Finset.mem_insert, show i.castSucc = Fin.castSuccEmb i from rfl,
      Finset.mem_map', mem_toOld]
    exact ⟨fun h' => h'.resolve_left (Fin.castSucc_ne_last i), Or.inr⟩

theorem withLast_univ_eq (k : ℕ) : withLast k (Finset.univ : Finset (Fin k)) = Finset.univ :=
  Finset.eq_univ_of_forall fun x => by
    induction x using Fin.lastCases with
    | last => exact last_mem_withLast _ _
    | cast i => exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (Finset.mem_univ i))

theorem toOld_ne_univ_of_last {k : ℕ} {u : Finset (Fin (k + 1))} (hl : Fin.last k ∈ u)
    (hu : u ≠ Finset.univ) : toOld k u ≠ Finset.univ := fun h =>
  hu (by rw [← withLast_toOld_eq hl, h, withLast_univ_eq])

theorem infra_12_3_pf_boundary (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) {k : ℕ} {L Q : Set (Finset (Fin k))}
    {X1 Y1 X2 Y2 : GeometricSystem K k L} (PX1 : X1.IsPointed D) (PY1 : Y1.IsPointed D)
    (PX2 : X2.IsPointed D) (PY2 : Y2.IsPointed D)
    (f1 : GeometricArrow K X1 Y1) (f2 : GeometricArrow K X2 Y2)
    {Z1 Z2 : GeometricSystem K (k + 1) (extendFamily k L Q)} (PZ1 : Z1.IsPointed D)
    (PZ2 : Z2.IsPointed D)
    (a1 : ∀ s, (X1.vertex s).carrier ≃[K.τ] (Z1.vertex (castUp k s)).carrier)
    (b1 : ∀ s, (Y1.vertex s).carrier ≃[K.τ] (Z1.vertex (withLast k s)).carrier)
    (a2 : ∀ s, (X2.vertex s).carrier ≃[K.τ] (Z2.vertex (castUp k s)).carrier)
    (b2 : ∀ s, (Y2.vertex s).carrier ≃[K.τ] (Z2.vertex (withLast k s)).carrier)
    (ha1 : ∀ {s t} (h : s ⊆ t) x, a1 t (X1.le h x) = Z1.le (castUp_mono h) (a1 s x))
    (hb1 : ∀ {s t} (h : s ⊆ t) y, b1 t (Y1.le h y) = Z1.le (withLast_mono h) (b1 s y))
    (hab1 : ∀ s x, b1 s (f1.onVertex s x) = Z1.le (castUp_subset_withLast s) (a1 s x))
    (hpa1 : ∀ s c, a1 s (PX1.copy s c) = PZ1.copy (castUp k s) c)
    (hpb1 : ∀ s c, b1 s (PY1.copy s c) = PZ1.copy (withLast k s) c)
    (ha2 : ∀ {s t} (h : s ⊆ t) x, a2 t (X2.le h x) = Z2.le (castUp_mono h) (a2 s x))
    (hb2 : ∀ {s t} (h : s ⊆ t) y, b2 t (Y2.le h y) = Z2.le (withLast_mono h) (b2 s y))
    (hab2 : ∀ s x, b2 s (f2.onVertex s x) = Z2.le (castUp_subset_withLast s) (a2 s x))
    (hpa2 : ∀ s c, a2 s (PX2.copy s c) = PZ2.copy (castUp k s) c)
    (hpb2 : ∀ s c, b2 s (PY2.copy s c) = PZ2.copy (withLast k s) c)
    (α : ∀ s, (X1.vertex s).carrier ≃[K.τ] (X2.vertex s).carrier)
    (hαp : ∀ s c, α s (PX1.copy s c) = PX2.copy s c)
    (hαc : ∀ {s t} (h : s ⊆ t) x, α t (X1.le h x) = X2.le h (α s x))
    (β : ∀ s, s ≠ Finset.univ → (Y1.vertex s).carrier ≃[K.τ] (Y2.vertex s).carrier)
    (hβp : ∀ s hs c, β s hs (PY1.copy s c) = PY2.copy s c)
    (hβc : ∀ s t (hs : s ≠ Finset.univ) (ht : t ≠ Finset.univ) (h : s ⊆ t) y,
      β t ht (Y1.le h y) = Y2.le h (β s hs y))
    (hβα : ∀ s hs x, β s hs (f1.onVertex s x) = f2.onVertex s (α s x)) :
    ∃ h : PrescribedBoundaryIso K Z1 Z2, h.IsPointed PZ1 PZ2 ∧
      (∀ s x, h.onFace (castUp k s) (castUp_ne_univ s) (a1 s x) = a2 s (α s x)) ∧
      ∀ s (hs : s ≠ Finset.univ) y,
        h.onFace (withLast k s) (withLast_ne_univ hs) (b1 s y) = b2 s (β s hs y) := by
  let F : ∀ u : Finset (Fin (k + 1)), u ≠ Finset.univ →
      (Z1.vertex u).carrier ≃[K.τ] (Z2.vertex u).carrier := fun u hu =>
    if hl : Fin.last k ∈ u then
      (Z2.leEquiv (withLast_toOld_eq hl)).comp ((b2 _).comp ((β _ (toOld_ne_univ_of_last hl hu)).comp
        ((b1 _).symm.comp (Z1.leEquiv (withLast_toOld_eq hl)).symm)))
    else
      (Z2.leEquiv (castUp_toOld_eq hl)).comp ((a2 _).comp ((α _).comp
        ((a1 _).symm.comp (Z1.leEquiv (castUp_toOld_eq hl)).symm)))
  have P1 : ∀ t x, F (castUp k t) (castUp_ne_univ t) (a1 t x) = a2 t (α t x) := by
    intro t x
    dsimp only [F]
    rw [dite_eq_right_of_eq_false (eq_false (last_not_mem_castUp k t))]
    have ht' : t ⊆ toOld k (castUp k t) := (toOld_castUp t).ge
    show Z2.le _ (a2 _ (α _ ((a1 _).symm (Z1.le _ (a1 t x))))) = _
    rw [show Z1.le _ (a1 t x) = a1 _ (X1.le ht' x) from (ha1 ht' x).symm,
      Language.Equiv.symm_apply_apply, hαc ht' x, ha2 ht' (α t x),
      infra_11_5_le_le Z2 _ _ (Finset.Subset.refl _), Z2.le_refl]
    rfl
  have P2 : ∀ t (ht : t ≠ Finset.univ) y,
      F (withLast k t) (withLast_ne_univ ht) (b1 t y) = b2 t (β t ht y) := by
    intro t ht y
    dsimp only [F]
    rw [dite_eq_left_of_eq_true (eq_true (last_mem_withLast k t))]
    have ht' : t ⊆ toOld k (withLast k t) := (toOld_withLast t).ge
    show Z2.le _ (b2 _ (β _ _ ((b1 _).symm (Z1.le _ (b1 t y))))) = _
    rw [show Z1.le _ (b1 t y) = b1 _ (Y1.le ht' y) from (hb1 ht' y).symm,
      Language.Equiv.symm_apply_apply, hβc _ _ ht _ ht' y, hb2 ht' (β t ht y),
      infra_11_5_le_le Z2 _ _ (Finset.Subset.refl _), Z2.le_refl]
    rfl
  have hwne : ∀ t, withLast k t ≠ Finset.univ → t ≠ Finset.univ := fun t hu h =>
    hu (by rw [h, withLast_univ_eq])
  have hcases : ∀ u : Finset (Fin (k + 1)), (∃ t, u = castUp k t) ∨ ∃ t, u = withLast k t := by
    intro u
    by_cases hl : Fin.last k ∈ u
    · exact Or.inr ⟨_, (withLast_toOld_eq hl).symm⟩
    · exact Or.inl ⟨_, (castUp_toOld_eq hl).symm⟩
  refine ⟨{ onFace := F
            onFace_strong := fun u hu => strong_of_equiv K _ (Z1.inK u)
            comm := ?_ }, ?_, P1, P2⟩
  · intro u v hu hv huv
    ext z
    show F v hv (Z1.le huv z) = Z2.le huv (F u hu z)
    rcases hcases u with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> rcases hcases v with ⟨t', rfl⟩ | ⟨t', rfl⟩
    · have h' : t ⊆ t' := castUp_subset_castUp_iff.mp huv
      rw [← (a1 t).apply_symm_apply z]
      generalize (a1 t).symm z = x
      rw [show Z1.le huv (a1 t x) = a1 t' (X1.le h' x) from (ha1 h' x).symm, P1, P1, hαc h' x]
      exact ha2 h' (α t x)
    · have h' : t ⊆ t' := castUp_subset_withLast_iff.mp huv
      have ht' := hwne t' hv
      rw [← (a1 t).apply_symm_apply z]
      generalize (a1 t).symm z = x
      rw [P1, show Z1.le huv (a1 t x) = b1 t' (f1.onVertex t' (X1.le h' x)) by
          rw [hab1, ha1 h' x]
          exact (infra_11_5_le_le Z1 _ _ _ _).symm]
      rw [P2 t' ht', hβα, hab2, hαc h' x, ha2 h' (α t x)]
      exact infra_11_5_le_le Z2 _ _ _ _
    · exact absurd huv (withLast_not_subset_castUp t t')
    · have h' : t ⊆ t' := withLast_subset_withLast_iff.mp huv
      have ht := hwne t hu
      have ht' := hwne t' hv
      rw [← (b1 t).apply_symm_apply z]
      generalize (b1 t).symm z = y
      rw [show Z1.le huv (b1 t y) = b1 t' (Y1.le h' y) from (hb1 h' y).symm, P2 t' ht', P2 t ht,
        hβc _ _ ht ht' h' y]
      exact hb2 h' (β t ht y)
  · intro u hu c
    show F u hu (PZ1.copy u c) = PZ2.copy u c
    rcases hcases u with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [← hpa1, P1, hαp, hpa2]
    · have ht := hwne t hu
      rw [← hpb1, P2 t ht, hβp, hpb2]

end
end AEC
end

/-! ### From infra_12_3_pf_glue -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:155-164
- step: (d1.ii) gluing a pointed uniform step of shape Q on k axes into a pointed uniform (k+1)-axis system of shape extendFamily k L Q (Lemma 11.5 glue, with the complementary pieces as the new pieces), with layer isomorphisms respecting inclusions, the arrow and both copies.
- excerpt: aec.tex 4714 "Process all proper subsets s ⊊ a in increasing cardinality. Consider the restriction of the plus step to the axes s ∪ {k} and the corresponding restriction of R_i → R_{i+1}. On the base vertex, the prescribed map is (b_η)_s. On every other proper vertex it is either a restriction of that map or one of the upper maps already constructed at a proper subset of s. These maps commute on all indicated subfaces by construction. The restriction has at most n - 1 axes, so the induction hypothesis lifts this boundary prescription onto its upper vertex."; 4364 (Lemma 11.5) "Restriction to any subset of axes preserves systems and arrows, and splitting off the last axis identifies a system of shape L' with an arrow X → Y in G_L such that the complementary piece at s has size µ for s ∈ Q and is empty for s ∉ Q."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_plus_face` (restriction, gluing, boundary prescription, read-off, and the assembly); no hypothesis beyond `infra_12_3_plus_face`'s own.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_pf_glue (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
    {k : ℕ} {L Q : Set (Finset (Fin k))} (hL : Admissible k L) (hQ : Q ⊆ L)
    (hup : UpwardClosed L Q) {μ : Cardinal.{u}}
    {X Y : GeometricSystem K k L} (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hX : X.UniformAt μ) (hY : Y.UniformAt μ)
    (f : GeometricArrow K X Y) (hf : f.IsPointed PX PY) (hfQ : f.IsStepOfShape Q μ) :
    ∃ (Z : GeometricSystem K (k + 1) (extendFamily k L Q)) (PZ : Z.IsPointed D), Z.UniformAt μ ∧
      ∃ (a : ∀ s, (X.vertex s).carrier ≃[K.τ] (Z.vertex (castUp k s)).carrier)
        (b : ∀ s, (Y.vertex s).carrier ≃[K.τ] (Z.vertex (withLast k s)).carrier),
        (∀ {s t} (h : s ⊆ t) x, a t (X.le h x) = Z.le (castUp_mono h) (a s x)) ∧
        (∀ {s t} (h : s ⊆ t) y, b t (Y.le h y) = Z.le (withLast_mono h) (b s y)) ∧
        (∀ s x, b s (f.onVertex s x) = Z.le (castUp_subset_withLast s) (a s x)) ∧
        (∀ s c, a s (PX.copy s c) = PZ.copy (castUp k s) c) ∧
        (∀ s c, b s (PY.copy s c) = PZ.copy (withLast k s) c) := by
  have hC : IsPieceExtension f (fun s hs => f.complementaryPiece s hs) := fun s hs =>
    ⟨Set.disjoint_sdiff_right, by
      ext y
      constructor
      · rintro (h | h)
        · exact f.extends_piece s hs h
        · exact h.1
      · intro hy
        by_cases h : y ∈ f.onVertex s '' X.piece s hs
        · exact Or.inl h
        · exact Or.inr ⟨hy, h⟩⟩
  have hCQ : ∀ s (hs : s ∈ L), s ∈ Q → #(f.complementaryPiece s hs) = μ :=
    fun s hs hsQ => hfQ.2.2.1 s hs hsQ
  have hCn : ∀ s (hs : s ∈ L), s ∉ Q → f.complementaryPiece s hs = ∅ :=
    fun s hs hsQ => Cardinal.mk_set_eq_zero_iff.mp (hfQ.2.2.2 s hs hsQ)
  obtain ⟨Z, a, b, hZ⟩ := infra_11_5_glue_system K D hD hls0 hL μ Q hQ hup X Y hX hY f _ hC hCQ hCn
  obtain ⟨PZ, hPZ⟩ :=
    infra_11_5_glue_pointed K D hD hls0 hL Q hQ hup X Y f _ hC hCn PX PY hf Z a b hZ.2
  obtain ⟨hU, hla, hlb, hab, -⟩ := hZ
  refine ⟨Z, PZ, hU, a, b, hla, hlb, hab, hPZ, fun s c => ?_⟩
  rw [← DFunLike.congr_fun (hf s) c]
  show b s (f.onVertex s (PX.copy s c)) = _
  rw [hab, hPZ]
  exact DFunLike.congr_fun (PZ.copy_comm (castUp_subset_withLast s)) c

end
end AEC
end

/-! ### From infra_12_3_pf_readoff -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:155-164
- step: (d1.iv) reading off the lift: a pointed lift e of the boundary prescription of (d1.iii) gives, at the upper vertex withLast univ, the isomorphism b₂⁻¹ ∘ e ∘ b₁ of the top vertices of the two upper layers; it is strong, pointed, extends α along the two arrows and extends every β_t along the inclusions.
- excerpt: aec.tex 4714 "Process all proper subsets s ⊊ a in increasing cardinality. Consider the restriction of the plus step to the axes s ∪ {k} and the corresponding restriction of R_i → R_{i+1}. On the base vertex, the prescribed map is (b_η)_s. On every other proper vertex it is either a restriction of that map or one of the upper maps already constructed at a proper subset of s. These maps commute on all indicated subfaces by construction. The restriction has at most n - 1 axes, so the induction hypothesis lifts this boundary prescription onto its upper vertex."; 4364 (Lemma 11.5) "Restriction to any subset of axes preserves systems and arrows, and splitting off the last axis identifies a system of shape L' with an arrow X → Y in G_L such that the complementary piece at s has size µ for s ∈ Q and is empty for s ∉ Q."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_plus_face` (restriction, gluing, boundary prescription, read-off, and the assembly); no hypothesis beyond `infra_12_3_plus_face`'s own.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_pf_readoff (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) {k : ℕ} {L Q : Set (Finset (Fin k))}
    {X1 Y1 X2 Y2 : GeometricSystem K k L} (PX1 : X1.IsPointed D) (PY1 : Y1.IsPointed D)
    (PX2 : X2.IsPointed D) (PY2 : Y2.IsPointed D)
    (f1 : GeometricArrow K X1 Y1) (f2 : GeometricArrow K X2 Y2)
    {Z1 Z2 : GeometricSystem K (k + 1) (extendFamily k L Q)} (PZ1 : Z1.IsPointed D)
    (PZ2 : Z2.IsPointed D)
    (a1 : ∀ s, (X1.vertex s).carrier ≃[K.τ] (Z1.vertex (castUp k s)).carrier)
    (b1 : ∀ s, (Y1.vertex s).carrier ≃[K.τ] (Z1.vertex (withLast k s)).carrier)
    (a2 : ∀ s, (X2.vertex s).carrier ≃[K.τ] (Z2.vertex (castUp k s)).carrier)
    (b2 : ∀ s, (Y2.vertex s).carrier ≃[K.τ] (Z2.vertex (withLast k s)).carrier)
    (ha1 : ∀ {s t} (h : s ⊆ t) x, a1 t (X1.le h x) = Z1.le (castUp_mono h) (a1 s x))
    (hb1 : ∀ {s t} (h : s ⊆ t) y, b1 t (Y1.le h y) = Z1.le (withLast_mono h) (b1 s y))
    (hab1 : ∀ s x, b1 s (f1.onVertex s x) = Z1.le (castUp_subset_withLast s) (a1 s x))
    (hpa1 : ∀ s c, a1 s (PX1.copy s c) = PZ1.copy (castUp k s) c)
    (hpb1 : ∀ s c, b1 s (PY1.copy s c) = PZ1.copy (withLast k s) c)
    (ha2 : ∀ {s t} (h : s ⊆ t) x, a2 t (X2.le h x) = Z2.le (castUp_mono h) (a2 s x))
    (hb2 : ∀ {s t} (h : s ⊆ t) y, b2 t (Y2.le h y) = Z2.le (withLast_mono h) (b2 s y))
    (hab2 : ∀ s x, b2 s (f2.onVertex s x) = Z2.le (castUp_subset_withLast s) (a2 s x))
    (hpa2 : ∀ s c, a2 s (PX2.copy s c) = PZ2.copy (castUp k s) c)
    (hpb2 : ∀ s c, b2 s (PY2.copy s c) = PZ2.copy (withLast k s) c)
    (α : ∀ s, (X1.vertex s).carrier ≃[K.τ] (X2.vertex s).carrier)
    (hαp : ∀ s c, α s (PX1.copy s c) = PX2.copy s c)
    (hαc : ∀ {s t} (h : s ⊆ t) x, α t (X1.le h x) = X2.le h (α s x))
    (β : ∀ s, s ≠ Finset.univ → (Y1.vertex s).carrier ≃[K.τ] (Y2.vertex s).carrier)
    (hβp : ∀ s hs c, β s hs (PY1.copy s c) = PY2.copy s c)
    (hβc : ∀ s t (hs : s ≠ Finset.univ) (ht : t ≠ Finset.univ) (h : s ⊆ t) y,
      β t ht (Y1.le h y) = Y2.le h (β s hs y))
    (hβα : ∀ s hs x, β s hs (f1.onVertex s x) = f2.onVertex s (α s x))
    (h : PrescribedBoundaryIso K Z1 Z2)
    (hcast : ∀ s x, h.onFace (castUp k s) (castUp_ne_univ s) (a1 s x) = a2 s (α s x))
    (hwith : ∀ s (hs : s ≠ Finset.univ) y,
      h.onFace (withLast k s) (withLast_ne_univ hs) (b1 s y) = b2 s (β s hs y))
    (e : ∀ t, (Z1.vertex t).carrier ≃[K.τ] (Z2.vertex t).carrier)
    (he : ∀ t a, e t (PZ1.copy t a) = PZ2.copy t a)
    (heh : ∀ (s : Finset (Fin (k + 1))) (hs : s ≠ Finset.univ) (x : (Z1.vertex s).carrier),
      e s x = h.onFace s hs x)
    (hec : ∀ (s t : Finset (Fin (k + 1))) (hst : s ⊆ t) (x : (Z1.vertex s).carrier),
      e t (Z1.le hst x) = Z2.le hst (e s x)) :
    ∃ βt : (Y1.vertex Finset.univ).carrier ≃[K.τ] (Y2.vertex Finset.univ).carrier,
      K.Strong βt.toEmbedding ∧ (∀ c, βt (PY1.copy Finset.univ c) = PY2.copy Finset.univ c) ∧
      (∀ x, βt (f1.onVertex Finset.univ x) = f2.onVertex Finset.univ (α Finset.univ x)) ∧
      ∀ t (ht : t ≠ Finset.univ) y,
        βt (Y1.le (Finset.subset_univ t) y) = Y2.le (Finset.subset_univ t) (β t ht y) := by
  let βt : (Y1.vertex Finset.univ).carrier ≃[K.τ] (Y2.vertex Finset.univ).carrier :=
    (b2 Finset.univ).symm.comp ((e (withLast k Finset.univ)).comp (b1 Finset.univ))
  have hβt : ∀ y, βt y = (b2 Finset.univ).symm (e (withLast k Finset.univ) (b1 Finset.univ y)) :=
    fun y => rfl
  refine ⟨βt, strong_of_equiv K βt (Y1.inK _), fun c => ?_, fun x => ?_, fun t ht y => ?_⟩
  · rw [hβt, hpb1, he, ← hpb2]
    exact (b2 _).symm_apply_apply _
  · rw [hβt, hab1, hec, heh _ (castUp_ne_univ _), hcast, ← hab2]
    exact (b2 _).symm_apply_apply _
  · rw [hβt, hb1, hec, heh _ (withLast_ne_univ ht), hwith, ← hb2]
    exact (b2 _).symm_apply_apply _

end
end AEC
end

/-! ### From infra_12_3_pf_restrict -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:155-164
- step: (d1.i) restriction of a pointed uniform step of shape Q to the axes ι (the axes of the face s): the restricted arrow, vertexwise the old one, is pointed and a step of shape restrictFamily ι Q.
- excerpt: aec.tex 4714 "Process all proper subsets s ⊊ a in increasing cardinality. Consider the restriction of the plus step to the axes s ∪ {k} and the corresponding restriction of R_i → R_{i+1}. On the base vertex, the prescribed map is (b_η)_s. On every other proper vertex it is either a restriction of that map or one of the upper maps already constructed at a proper subset of s. These maps commute on all indicated subfaces by construction. The restriction has at most n - 1 axes, so the induction hypothesis lifts this boundary prescription onto its upper vertex."; 4364 (Lemma 11.5) "Restriction to any subset of axes preserves systems and arrows, and splitting off the last axis identifies a system of shape L' with an arrow X → Y in G_L such that the complementary piece at s has size µ for s ∈ Q and is empty for s ∉ Q."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_plus_face` (restriction, gluing, boundary prescription, read-off, and the assembly); no hypothesis beyond `infra_12_3_plus_face`'s own.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_pf_restrict (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
    {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}} (hμ : D.lam0 ≤ μ)
    {C Y : GeometricSystem K m L} (PC : C.IsPointed D) (PY : Y.IsPointed D)
    (hC : C.UniformAt μ) (hY : Y.UniformAt μ)
    (i : GeometricArrow K C Y) (hi : i.IsPointed PC PY) (hiQ : i.IsStepOfShape Q μ)
    {k : ℕ} (ι : Fin k ↪o Fin m) (hA : Admissible k (restrictFamily ι L)) :
    ∃ i' : GeometricArrow K (C.restrictAxes ι hA) (Y.restrictAxes ι hA),
      (∀ t, i'.onVertex t = i.onVertex (t.map ι.toEmbedding)) ∧
      i'.IsPointed (PC.restrictAxes hD hls0 (fun t => infra_11_5_card_vertex C.admissible hC hμ t) ι hA)
        (PY.restrictAxes hD hls0 (fun t => infra_11_5_card_vertex Y.admissible hY hμ t) ι hA) ∧
      i'.IsStepOfShape (restrictFamily ι Q) μ := by
  refine ⟨{ onVertex := fun t => i.onVertex (t.map ι.toEmbedding)
            onVertex_strong := fun t => i.onVertex_strong _
            comm := fun h => i.comm _
            extends_piece := fun t ht => i.extends_piece _ ht
            indep_image := fun t S => i.indep_image _ S }, fun t => rfl, fun t => hi _, ?_⟩
  exact ⟨fun t ht => hiQ.1 ht,
    fun t t' ht htt ht' => hiQ.2.1 _ _ ht (Finset.map_subset_map.2 htt) ht',
    fun t ht htQ => hiQ.2.2.1 _ ht htQ, fun t ht htQ => hiQ.2.2.2 _ ht htQ⟩

end
end AEC
end

/-! ### From infra_12_3_sep_bridge -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:183-188
- step: (g5) reading the orbits at the top vertex: an equality of working-scheme diagrams over the presented object U of lists of top-vertex occurrences is implemented by a strong self-embedding of the top vertex of its G_L presentation matching the lists (Definition 5.2 diagram_iso, structural isomorphisms are permitted, permitted arrows are Definition 11.1 arrows).
- excerpt: aec.tex 4718 "At a leaf, apply the induction hypothesis once more ... Obtain a full isomorphism j_η: C_η ≃ R_ϵ. Let A be the list of all reference images of the splitting tests. Its length is at most χ, since there were at most χ splitting nodes and each test had length at most σ."; 4720 "For two different leaves, use their first splitting node. The associated test has the same image in A on both branches, whereas its comparison with the images of f is opposite. Arrow preservation of diagrams carries this distinction to the leaves, and j_η preserves it in R_ϵ. Consequently the 2^ϵ lists j_η(f_η) lie in different orbits over A."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_separate` (count of leaves, count of parameters, first splitting node, transfer of a difference along strong maps, reading a working-scheme diagram equality at the top vertex, the node-to-leaf arrow, and the assembly); no hypothesis beyond `infra_12_3_up_separate`'s own.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The scheme occurrence of an element of the top vertex of the presentation of an object. -/
def GLSchemeBase.topOcc {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))}
    (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (U : W.Object μ hμ)
    (z : ((Gb.G U).vertex Finset.univ).carrier) : Occurrence K S (W.asSystem hμ U) :=
  ⟨(Gb.F U).vertex.symm Finset.univ, ((Gb.F U).carrier _).symm
    (castCarrier ((Gb.F U).vertex.apply_symm_apply Finset.univ).symm z)⟩

theorem castCarrier_injective {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {Y : GeometricSystem K n L} {s t : Finset (Fin n)} (h : s = t) :
    Function.Injective (castCarrier (Y := Y) h) := by
  subst h
  exact fun _ _ e => e

theorem GLSchemeBase.topOcc_injective {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))}
    (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (U : W.Object μ hμ) :
    Function.Injective (Gb.topOcc U) := by
  intro z z' h
  have h2 := eq_of_heq (Sigma.mk.inj h).2
  exact castCarrier_injective _ (((Gb.F U).carrier _).symm.injective h2)

theorem infra_12_3_sep_bridge {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))}
    (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (U : W.Object μ hμ)
    {γ : Type u} (hγ : #γ < μ) (u v : γ → ((Gb.G U).vertex Finset.univ).carrier)
    (h : W.DiagramEq (X := U) (Y := U) (fun k => Gb.topOcc U (u k)) (fun k => Gb.topOcc U (v k))) :
    ∃ e : Language.Embedding K.τ ((Gb.G U).vertex Finset.univ).carrier
        ((Gb.G U).vertex Finset.univ).carrier, K.Strong e ∧ ∀ k, e (u k) = v k := by
  obtain ⟨d, hd, hdm⟩ := (W.diagram_iso U U _ _ hγ).mp h
  obtain ⟨φ, hφ⟩ := (Gb.permitted_iff μ μ hμ hμ U U d).mp (W.structural_iso U U d hd)
  refine ⟨φ.onVertex Finset.univ, φ.onVertex_strong _, fun k => ?_⟩
  have hcast : ∀ {a b : Finset (Fin n)} (q : a = b) (z : ((Gb.G U).vertex b).carrier),
      φ.onVertex a (castCarrier q.symm z) = castCarrier q.symm (φ.onVertex b z) := by
    intro a b q z
    subst q
    rfl
  let w := (Gb.F U).vertex.symm Finset.univ
  have p : (Gb.F U).vertex w = Finset.univ := (Gb.F U).vertex.apply_symm_apply Finset.univ
  have e1 : ((Gb.F U).carrier w).symm (castCarrier p.symm (v k)) =
      d.onVertex w (((Gb.F U).carrier w).symm (castCarrier p.symm (u k))) :=
    eq_of_heq (Sigma.mk.inj (hdm k)).2
  obtain ⟨hw, hφw⟩ := hφ w
  have e2 := congrArg ((Gb.F U).carrier w) e1
  rw [Equiv.apply_symm_apply ((Gb.F U).carrier w), hφw, Equiv.apply_symm_apply ((Gb.F U).carrier w)] at e2
  have e3 : castCarrier p.symm (v k) = castCarrier p.symm (φ.onVertex Finset.univ (u k)) :=
    e2.trans (hcast p (u k))
  exact (castCarrier_injective _ e3).symm

end
end AEC
end

/-! ### From infra_12_3_sep_count -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:183-188
- step: (g1) the leaves: functions from sc.ε.ord.ToType (the ordinal ϵ as a type, Ordinal.ToType.mk : Iio ϵ ≃o ϵ.ToType) to Bool number 2^ϵ.
- excerpt: aec.tex 4718 "At a leaf, apply the induction hypothesis once more ... Obtain a full isomorphism j_η: C_η ≃ R_ϵ. Let A be the list of all reference images of the splitting tests. Its length is at most χ, since there were at most χ splitting nodes and each test had length at most σ."; 4720 "For two different leaves, use their first splitting node. The associated test has the same image in A on both branches, whereas its comparison with the images of f is opposite. Arrow preservation of diagrams carries this distinction to the leaves, and j_η preserves it in R_ϵ. Consequently the 2^ϵ lists j_η(f_η) lie in different orbits over A."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_separate` (count of leaves, count of parameters, first splitting node, transfer of a difference along strong maps, reading a working-scheme diagram equality at the top vertex, the node-to-leaf arrow, and the assembly); no hypothesis beyond `infra_12_3_up_separate`'s own.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_sep_count {μ : Cardinal.{u}} (sc : TreeScale μ) :
    #(sc.ε.ord.ToType → Bool) = (2 : Cardinal.{u}) ^ sc.ε := by
  rw [Cardinal.mk_arrow, Cardinal.mk_toType, Cardinal.card_ord]
  simp

end
end AEC
end

/-! ### From infra_12_3_sep_first -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:183-188
- step: (g3) the first splitting node of two different leaves: a stage i with succ i ≤ ϵ below which the two leaves agree and at which they differ.
- excerpt: aec.tex 4718 "At a leaf, apply the induction hypothesis once more ... Obtain a full isomorphism j_η: C_η ≃ R_ϵ. Let A be the list of all reference images of the splitting tests. Its length is at most χ, since there were at most χ splitting nodes and each test had length at most σ."; 4720 "For two different leaves, use their first splitting node. The associated test has the same image in A on both branches, whereas its comparison with the images of f is opposite. Arrow preservation of diagrams carries this distinction to the leaves, and j_η preserves it in R_ϵ. Consequently the 2^ϵ lists j_η(f_η) lie in different orbits over A."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_separate` (count of leaves, count of parameters, first splitting node, transfer of a difference along strong maps, reading a working-scheme diagram equality at the top vertex, the node-to-leaf arrow, and the assembly); no hypothesis beyond `infra_12_3_up_separate`'s own.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A node of length succ i is the child of its restriction to i by its value at i. -/
theorem branchSnoc_restrict {i ϵ : Ordinal.{u}} (hi : Order.succ i ≤ ϵ) (η : Set.Iio ϵ → Bool) :
    branchSnoc (branchRestrict ((Order.le_succ i).trans hi) η) (η ⟨i, (Order.lt_succ i).trans_le hi⟩) =
      branchRestrict hi η := by
  funext x
  unfold branchSnoc branchRestrict
  split_ifs with h
  · rfl
  · have hx : x.1 = i := le_antisymm (Order.lt_succ_iff.mp x.2) (not_lt.mp h)
    exact congrArg η (Subtype.ext hx.symm)

theorem infra_12_3_sep_first {ϵ : Ordinal.{u}} (η1 η2 : Set.Iio ϵ → Bool) (h : η1 ≠ η2) :
    ∃ (i : Ordinal.{u}) (hi : Order.succ i ≤ ϵ),
      branchRestrict ((Order.le_succ i).trans hi) η1 = branchRestrict ((Order.le_succ i).trans hi) η2 ∧
      η1 ⟨i, (Order.lt_succ i).trans_le hi⟩ ≠ η2 ⟨i, (Order.lt_succ i).trans_le hi⟩ := by
  have hex : {x : Set.Iio ϵ | η1 x ≠ η2 x}.Nonempty := by
    by_contra hc
    exact h (funext fun x => by
      by_contra hx
      exact hc ⟨x, hx⟩)
  obtain ⟨x, hxs, hm⟩ := WellFounded.has_min wellFounded_lt _ hex
  refine ⟨x.1, Order.succ_le_of_lt x.2, ?_, hxs⟩
  funext y
  by_contra hne
  exact hm ⟨y.1, _⟩ hne y.2

end
end AEC
end

/-! ### From infra_12_3_sep_node_arrow -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:183-188
- step: (g6) from a node to a leaf: for a leaf η, its restriction κ to succ i and a leaf isomorphism j_η, the branch inclusion of the node world into the leaf world is strong, carries the copy of f to the copy of f, and j_η carries it on every proper face to the reference image of the boundary map at the node.
- excerpt: aec.tex 4718 "At a leaf, apply the induction hypothesis once more ... Obtain a full isomorphism j_η: C_η ≃ R_ϵ. Let A be the list of all reference images of the splitting tests. Its length is at most χ, since there were at most χ splitting nodes and each test had length at most σ."; 4720 "For two different leaves, use their first splitting node. The associated test has the same image in A on both branches, whereas its comparison with the images of f is opposite. Arrow preservation of diagrams carries this distinction to the leaves, and j_η preserves it in R_ϵ. Consequently the 2^ϵ lists j_η(f_η) lie in different orbits over A."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_separate` (count of leaves, count of parameters, first splitting node, transfer of a difference along strong maps, reading a working-scheme diagram equality at the top vertex, the node-to-leaf arrow, and the assembly); no hypothesis beyond `infra_12_3_up_separate`'s own.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_sep_node_arrow {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K} {n : ℕ}
    {L Q : Set (Finset (Fin n))} {μ : Cardinal.{u}} {ϵ : Ordinal.{u}} {α β : Type u}
    {X : GeometricSystem K n L} {f : α → (X.vertex Finset.univ).carrier}
    (Tr : BranchTree K D L Q μ ϵ β X f) (i : Ordinal.{u}) (hi : Order.succ i ≤ ϵ)
    (η : Set.Iio ϵ → Bool) (κ : Set.Iio (Order.succ i) → Bool) (hκ : branchRestrict hi η = κ)
    (e : ∀ t, ((Tr.C ϵ le_rfl η).vertex t).carrier ≃[K.τ] ((Tr.R ϵ le_rfl).vertex t).carrier)
    (he : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : ((Tr.C ϵ le_rfl η).vertex s).carrier),
      e s x = (Tr.b ϵ le_rfl η).onFace s hs x)
    (hec : ∀ (s t : Finset (Fin n)) (hst : s ⊆ t) (x : ((Tr.C ϵ le_rfl η).vertex s).carrier),
      e t ((Tr.C ϵ le_rfl η).le hst x) = (Tr.R ϵ le_rfl).le hst (e s x)) :
    ∃ g : Language.Embedding K.τ ((Tr.C _ hi κ).vertex Finset.univ).carrier
        ((Tr.C ϵ le_rfl η).vertex Finset.univ).carrier,
      K.Strong g ∧ (∀ a, g (Tr.copyF _ hi κ a) = Tr.copyF ϵ le_rfl η a) ∧
      ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (z : ((Tr.C _ hi κ).vertex s).carrier),
        e Finset.univ (g ((Tr.C _ hi κ).le (Finset.subset_univ s) z)) =
          (Tr.R ϵ le_rfl).le (Finset.subset_univ s)
            ((Tr.incR hi le_rfl).onVertex s ((Tr.b _ hi κ).onFace s hs z)) := by
  subst hκ
  refine ⟨(Tr.incC hi le_rfl η).onVertex Finset.univ, (Tr.incC hi le_rfl η).onVertex_strong _,
    fun a => Tr.copyF_inc hi le_rfl η a, fun s hs z => ?_⟩
  have h1 : (Tr.incC hi le_rfl η).onVertex Finset.univ
      ((Tr.C _ (hi.trans le_rfl) (branchRestrict hi η)).le (Finset.subset_univ s) z) =
      (Tr.C ϵ le_rfl η).le (Finset.subset_univ s) ((Tr.incC hi le_rfl η).onVertex s z) :=
    DFunLike.congr_fun ((Tr.incC hi le_rfl η).comm (Finset.subset_univ s)) z
  rw [h1, hec, he s hs, Tr.b_comm hi le_rfl η s hs z]

end
end AEC
end

/-! ### From infra_12_3_sep_params -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:183-188
- step: (g2) the parameters: the splitting tests (one for each node of length below ϵ and each index of β) number at most χ ("there were at most χ splitting nodes and each test had length at most σ").
- excerpt: aec.tex 4718 "At a leaf, apply the induction hypothesis once more ... Obtain a full isomorphism j_η: C_η ≃ R_ϵ. Let A be the list of all reference images of the splitting tests. Its length is at most χ, since there were at most χ splitting nodes and each test had length at most σ."; 4720 "For two different leaves, use their first splitting node. The associated test has the same image in A on both branches, whereas its comparison with the images of f is opposite. Arrow preservation of diagrams carries this distinction to the leaves, and j_η preserves it in R_ϵ. Consequently the 2^ϵ lists j_η(f_η) lie in different orbits over A."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_separate` (count of leaves, count of parameters, first splitting node, transfer of a difference along strong maps, reading a working-scheme diagram equality at the top vertex, the node-to-leaf arrow, and the assembly); no hypothesis beyond `infra_12_3_up_separate`'s own.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_sep_params {μ : Cardinal.{u}} (sc : TreeScale μ) {β : Type u}
    (hβ : #β ≤ sc.σ) :
    #(Σ i : Set.Iio sc.ε.ord, (Set.Iio i.1 → Bool) × β) ≤ Cardinal.lift.{u + 1} sc.χ := by
  have hσχ : sc.σ ≤ sc.χ := by
    have h2 : (2 : Cardinal.{u}) ^ sc.σ ≤ sc.χ ^ sc.σ :=
      Cardinal.power_le_power_right ((Cardinal.natCast_lt_aleph0 (n := 2)).le.trans sc.chi_inf)
    exact ((Cardinal.cantor sc.σ).trans_le (h2.trans_eq sc.chi_pow)).le
  have hfib : ∀ i : Set.Iio sc.ε.ord,
      #((Set.Iio i.1 → Bool) × β) ≤ Cardinal.lift.{u + 1} sc.χ := by
    intro i
    have hi : i.1.card < sc.ε := Cardinal.lt_ord.mp i.2
    have h2 : #(Set.Iio i.1 → Bool) ≤ Cardinal.lift.{u + 1} sc.χ := by
      rw [Cardinal.mk_arrow, Cardinal.mk_Iio_ordinal, Cardinal.mk_bool]
      simp only [Cardinal.lift_uzero, Cardinal.lift_ofNat]
      rw [← Cardinal.lift_ofNat.{u + 1, u} 2, ← Cardinal.lift_power]
      exact Cardinal.lift_le.mpr (sc.short _ hi)
    have h3 : Cardinal.lift.{u + 1} #β ≤ Cardinal.lift.{u + 1} sc.χ :=
      Cardinal.lift_le.mpr (hβ.trans hσχ)
    calc #((Set.Iio i.1 → Bool) × β) = #(Set.Iio i.1 → Bool) * Cardinal.lift.{u + 1} #β := by
          simp [Cardinal.mk_prod]
      _         ≤ Cardinal.lift.{u + 1} sc.χ * Cardinal.lift.{u + 1} sc.χ := mul_le_mul' h2 h3
      _ = Cardinal.lift.{u + 1} sc.χ := by
        rw [← Cardinal.lift_mul, Cardinal.mul_eq_self sc.chi_inf]
  rw [Cardinal.mk_sigma]
  calc Cardinal.sum (fun i : Set.Iio sc.ε.ord => #((Set.Iio i.1 → Bool) × β))
      ≤ Cardinal.sum (fun _ : Set.Iio sc.ε.ord => Cardinal.lift.{u + 1} sc.χ) :=
        Cardinal.sum_le_sum _ _ hfib
    _ = #(Set.Iio sc.ε.ord) * Cardinal.lift.{u + 1} sc.χ := by
        rw [Cardinal.sum_const', ]
    _ ≤ Cardinal.lift.{u + 1} sc.χ := by
        rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord, ← Cardinal.lift_mul]
        exact Cardinal.lift_le.mpr ((mul_le_mul' sc.eps_le le_rfl).trans
          (Cardinal.mul_eq_self sc.chi_inf).le)

end
end AEC
end

/-! ### From infra_12_3_sep_transfer -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:183-188
- step: (g4) arrow preservation of diagrams: a difference of stable diagrams of two lists is carried by strong embeddings of their models into one model ("Arrow preservation of diagrams carries this distinction to the leaves, and j_η preserves it").
- excerpt: aec.tex 4718 "At a leaf, apply the induction hypothesis once more ... Obtain a full isomorphism j_η: C_η ≃ R_ϵ. Let A be the list of all reference images of the splitting tests. Its length is at most χ, since there were at most χ splitting nodes and each test had length at most σ."; 4720 "For two different leaves, use their first splitting node. The associated test has the same image in A on both branches, whereas its comparison with the images of f is opposite. Arrow preservation of diagrams carries this distinction to the leaves, and j_η preserves it in R_ϵ. Consequently the 2^ϵ lists j_η(f_η) lie in different orbits over A."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_separate` (count of leaves, count of parameters, first splitting node, transfer of a difference along strong maps, reading a working-scheme diagram equality at the top vertex, the node-to-leaf arrow, and the assembly); no hypothesis beyond `infra_12_3_up_separate`'s own.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_sep_transfer (K : AbstractElementaryClass.{u}) (SD : StabilizedTypeDiagram K)
    {M0 M1 N : Model K.τ} (h0 : K.Mem M0) (h1 : K.Mem M1) (hN : K.Mem N)
    {γ : Type u} {σ : Cardinal.{u}} (hγ : #γ ≤ σ) (hσ : ℵ₀ ≤ σ)
    (c0 : SD.t σ ≤ Model.card M0) (c1 : SD.t σ ≤ Model.card M1)
    (x0 : γ → M0.carrier) (x1 : γ → M1.carrier)
    (g0 : Language.Embedding K.τ M0.carrier N.carrier)
    (g1 : Language.Embedding K.τ M1.carrier N.carrier)
    (hg0 : K.Strong g0) (hg1 : K.Strong g1)
    (hdiff : ¬ SD.same hγ h0 h1 c0 c1 x0 x1) :
    ∃ cN : SD.t σ ≤ Model.card N,
      ¬ SD.same hγ hN hN cN cN (fun k => g0 (x0 k)) (fun k => g1 (x1 k)) := by
  have cN : SD.t σ ≤ Model.card N := c0.trans (Cardinal.mk_le_of_injective g0.injective)
  refine ⟨cN, fun hsame => hdiff ?_⟩
  have a0 := SD.of_strong hγ h0 hN c0 cN x0 _ g0 hσ hg0 (fun k => rfl)
  have a1 := SD.of_strong hγ h1 hN c1 cN x1 _ g1 hσ hg1 (fun k => rfl)
  exact SD.trans hγ h0 hN h1 c0 cN c1 _ _ _ (SD.trans hγ h0 hN hN c0 cN cN _ _ _ a0 hsame)
    (SD.symm hγ h1 hN c1 cN _ _ a1)

end
end AEC
end

/-! ### From infra_12_3_tree_extend -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:135-136
- step: (t3b) adding a top level: a stage of strict height ℓ > 0 together with the data of a new top level ℓ extends to a stage of strict height succ ℓ restricting to it.
- excerpt: aec.tex 4706 "Start with C_∅ = R_0 = X⁻ and the identity boundary map. Suppose the objects at level i have been constructed."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_tree` (t0 stages `StrictTree` in Section12/StrictTree.lean; t1 successor top level `infra_12_3_tree_succ`; t2 limit top level `infra_12_3_tree_limit`; t3 recursion: root `infra_12_3_tree_root`, adding a top level `infra_12_3_tree_extend`, unions of chains of stages `infra_12_3_tree_union`, Zorn `infra_12_3_tree_zorn`; t4 reading the stage of strict height succ ϵ as a BranchTree `infra_12_3_tree_out`, and the assembly); no hypothesis beyond `infra_12_3_up_tree`'s own.
-/

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

variable {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K} {SD : StabilizedTypeDiagram K} {n : ℕ}
  {L Q : Set (Finset (Fin n))} {μ : Cardinal.{u}} {α β : Type u} {X : GeometricSystem K n L}
  {PX : X.IsPointed D} {f : α → (X.vertex Finset.univ).carrier} {ℓ : Ordinal.{u}}

/-- A level below succ ℓ is below ℓ or is ℓ. -/
noncomputable def topCase {i : Ordinal.{u}} (hi : i < Order.succ ℓ) : PSum (i < ℓ) (i = ℓ) :=
  if h : i < ℓ then .inl h else .inr (le_antisymm (Order.lt_succ_iff.mp hi) (not_lt.mp h))

theorem topCase_bad {i j : Ordinal.{u}} (h1 : i = ℓ) (h2 : i ≤ j) (h3 : j < ℓ) : False :=
  lt_irrefl ℓ (lt_of_le_of_lt (h1.symm.le.trans h2) h3)

/-- The branch worlds of the extended stage. -/
def extC (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u}) (c : PSum (i < ℓ) (i = ℓ))
    (η : Set.Iio i → Bool) : GeometricSystem K n L :=
  match c with
  | .inl h => T.C i h η
  | .inr h => top.C (nodeCast h η)

def extR (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u}) (c : PSum (i < ℓ) (i = ℓ)) :
    GeometricSystem K n L :=
  match c with
  | .inl h => T.R i h
  | .inr _ => top.R

def extPC (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u}) (c : PSum (i < ℓ) (i = ℓ))
    (η : Set.Iio i → Bool) : (extC T top i c η).IsPointed D :=
  match c with
  | .inl h => T.PC i h η
  | .inr h => top.PC (nodeCast h η)

def extPR (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u}) (c : PSum (i < ℓ) (i = ℓ)) :
    (extR T top i c).IsPointed D :=
  match c with
  | .inl h => T.PR i h
  | .inr _ => top.PR

theorem extC_uniform (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u}) (c : PSum (i < ℓ) (i = ℓ))
    (η : Set.Iio i → Bool) : (extC T top i c η).UniformAt μ :=
  match c with
  | .inl h => T.C_uniform i h η
  | .inr h => top.C_uniform (nodeCast h η)

theorem extR_uniform (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u}) (c : PSum (i < ℓ) (i = ℓ)) :
    (extR T top i c).UniformAt μ :=
  match c with
  | .inl h => T.R_uniform i h
  | .inr _ => top.R_uniform

def extIncC (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) {i j : Ordinal.{u}} (hij : i ≤ j)
    (ci : PSum (i < ℓ) (i = ℓ)) (cj : PSum (j < ℓ) (j = ℓ)) (η : Set.Iio j → Bool) :
    GeometricArrow K (extC T top i ci (branchRestrict hij η)) (extC T top j cj η) :=
  match ci, cj with
  | .inl _, .inl hj => T.incC hij hj η
  | .inl hi, .inr hj => top.incC hi (nodeCast hj η)
  | .inr hi, .inl hj => (topCase_bad hi hij hj).elim
  | .inr _, .inr hj => GeometricArrow.idArrow (top.C (nodeCast hj η))

def extIncR (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) {i j : Ordinal.{u}} (hij : i ≤ j)
    (ci : PSum (i < ℓ) (i = ℓ)) (cj : PSum (j < ℓ) (j = ℓ)) :
    GeometricArrow K (extR T top i ci) (extR T top j cj) :=
  match ci, cj with
  | .inl _, .inl hj => T.incR hij hj
  | .inl hi, .inr _ => top.incR hi
  | .inr hi, .inl hj => (topCase_bad hi hij hj).elim
  | .inr _, .inr _ => GeometricArrow.idArrow top.R

def extCopy (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u}) (c : PSum (i < ℓ) (i = ℓ))
    (η : Set.Iio i → Bool) : α → ((extC T top i c η).vertex Finset.univ).carrier :=
  match c with
  | .inl h => T.copyF i h η
  | .inr h => top.copyF (nodeCast h η)

def extB (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u}) (c : PSum (i < ℓ) (i = ℓ))
    (η : Set.Iio i → Bool) : PrescribedBoundaryIso K (extC T top i c η) (extR T top i c) :=
  match c with
  | .inl h => T.b i h η
  | .inr h => top.b (nodeCast h η)

def extTF (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u})
    (c : PSum (Order.succ i < ℓ) (Order.succ i = ℓ)) (η : Set.Iio i → Bool) (j : β) :
    {s : Finset (Fin n) // s ≠ Finset.univ} :=
  match c with
  | .inl h => T.testFace i h η j
  | .inr h => top.testFace i h η j

def extTest (T : StrictTree K D SD L Q μ ℓ β X PX f) (top : T.TopData) (i : Ordinal.{u})
    (c : PSum (Order.succ i < ℓ) (Order.succ i = ℓ)) (η : Set.Iio i → Bool) (cc : Bool) (j : β) :
    ((extC T top (Order.succ i) c (branchSnoc η cc)).vertex (extTF T top i c η j).1).carrier :=
  match c with
  | .inl h => T.test i h η cc j
  | .inr h => top.test i h η cc j

theorem infra_12_3_tree_extend {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
    {SD : StabilizedTypeDiagram K} {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier} {ℓ : Ordinal.{u}}
    (T : StrictTree K D SD L Q μ ℓ β X PX f) (hℓ : 0 < ℓ) (top : T.TopData) :
    ∃ T' : StrictTree K D SD L Q μ (Order.succ ℓ) β X PX f, T'.restrict (Order.le_succ ℓ) = T := by
  refine ⟨{ C := fun i hi η => extC T top i (topCase hi) η
            R := fun i hi => extR T top i (topCase hi)
            PC := fun i hi η => extPC T top i (topCase hi) η
            PR := fun i hi => extPR T top i (topCase hi)
            C_uniform := fun i hi η => extC_uniform T top i _ η
            R_uniform := fun i hi => extR_uniform T top i _
            incC := fun hij hj η => extIncC T top hij (topCase (hij.trans_lt hj)) (topCase hj) η
            incR := fun hij hj => extIncR T top hij (topCase (hij.trans_lt hj)) (topCase hj)
            incC_pointed := by
              intro i j hij hj η
              try dsimp only
              generalize topCase (hij.trans_lt hj) = c0; generalize topCase hj = c1
              rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1
              all_goals first
                | exact T.incC_pointed hij h1 η
                | exact top.incC_pointed h0 _
                | exact (topCase_bad h0 hij h1).elim
                | (intro t; ext a; rfl)
            incR_pointed := by
              intro i j hij hj
              try dsimp only
              generalize topCase (hij.trans_lt hj) = c0; generalize topCase hj = c1
              rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1
              all_goals first
                | exact T.incR_pointed hij h1
                | exact top.incR_pointed h0
                | exact (topCase_bad h0 hij h1).elim
                | (intro t; ext a; rfl)
            incC_refl := by
              intro j hj η
              try dsimp only
              generalize topCase hj = c0
              rcases c0 with h0 | h0
              all_goals first
                | exact T.incC_refl h0 η
                | (intro t x; rfl)
            incR_refl := by
              intro j hj
              try dsimp only
              generalize topCase hj = c0
              rcases c0 with h0 | h0
              all_goals first
                | exact T.incR_refl h0
                | (intro t x; rfl)
            incC_comp := by
              intro i j k hij hjk hk η
              try dsimp only
              generalize topCase ((hij.trans hjk).trans_lt hk) = c0; generalize topCase (hjk.trans_lt hk) = c1; generalize topCase hk = c2
              rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2
              all_goals first
                | exact T.incC_comp hij hjk h2 η
                | exact top.incC_comp hij h1 (nodeCast h2 η)
                | (intro t x; rfl)
                | exact (topCase_bad h0 hij h1).elim
                | exact (topCase_bad h1 hjk h2).elim
                | exact (topCase_bad h0 (hij.trans hjk) h2).elim
            incR_comp := by
              intro i j k hij hjk hk
              try dsimp only
              generalize topCase ((hij.trans hjk).trans_lt hk) = c0; generalize topCase (hjk.trans_lt hk) = c1; generalize topCase hk = c2
              rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2
              all_goals first
                | exact T.incR_comp hij hjk h2
                | exact top.incR_comp hij h1
                | (intro t x; rfl)
                | exact (topCase_bad h0 hij h1).elim
                | exact (topCase_bad h1 hjk h2).elim
                | exact (topCase_bad h0 (hij.trans hjk) h2).elim
            R_step := by
              intro i hi
              try dsimp only
              generalize topCase ((Order.le_succ i).trans_lt hi) = c0; generalize topCase hi = c1
              rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1
              all_goals first
                | exact T.R_step i h1
                | exact top.R_step i h1
                | exact (topCase_bad h0 (Order.le_succ i) h1).elim
                | exact ((Order.lt_succ i).ne' (h1.trans h0.symm)).elim
            copyF := fun i hi η => extCopy T top i (topCase hi) η
            copyF_inc := by
              intro i j hij hj η a
              try dsimp only
              generalize topCase (hij.trans_lt hj) = c0; generalize topCase hj = c1
              rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1
              all_goals first
                | exact T.copyF_inc hij h1 η a
                | exact top.copyF_inc h0 _ a
                | exact (topCase_bad h0 hij h1).elim
                | rfl
            b := fun i hi η => extB T top i (topCase hi) η
            b_pointed := by
              intro i hi η
              try dsimp only
              generalize topCase hi = c0
              rcases c0 with h0 | h0
              all_goals first
                | exact T.b_pointed i h0 η
                | exact top.b_pointed _
            b_comm := by
              intro i j hij hj η s hs
              try dsimp only
              generalize topCase (hij.trans_lt hj) = c0; generalize topCase hj = c1
              rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1
              all_goals first
                | exact T.b_comm hij h1 η s hs
                | exact top.b_comm h0 (nodeCast h1 η) s hs
                | exact (topCase_bad h0 hij h1).elim
                | (intro x; rfl)
            testFace := fun i hi => extTF T top i (topCase hi)
            test := fun i hi η cc j => extTest T top i (topCase hi) η cc j
            test_same := by
              intro i hi η j
              try dsimp only
              generalize topCase hi = c0
              rcases c0 with h0 | h0
              all_goals first
                | exact T.test_same i h0 η j
                | exact top.test_same i h0 η j
            splits := by
              intro i hi η
              try dsimp only
              generalize topCase hi = c0
              rcases c0 with h0 | h0
              all_goals first
                | exact T.splits i h0 η
                | exact top.splits i h0 η
            C_root := by
              intro h η
              try dsimp only
              generalize topCase h = c0
              rcases c0 with h0 | h0
              all_goals first
                | exact T.C_root h0 η
                | exact (hℓ.ne h0).elim
            R_root := by
              intro h
              try dsimp only
              generalize topCase h = c0
              rcases c0 with h0 | h0
              all_goals first
                | exact T.R_root h0
                | exact (hℓ.ne h0).elim
            PC_root := by
              intro h η
              try dsimp only
              generalize topCase h = c0
              rcases c0 with h0 | h0
              all_goals first
                | exact T.PC_root h0 η
                | exact (hℓ.ne h0).elim
            PR_root := by
              intro h
              try dsimp only
              generalize topCase h = c0
              rcases c0 with h0 | h0
              all_goals first
                | exact T.PR_root h0
                | exact (hℓ.ne h0).elim
            copyF_root := by
              intro h η a
              try dsimp only
              generalize topCase h = c0
              rcases c0 with h0 | h0
              all_goals first
                | exact T.copyF_root h0 η a
                | exact (hℓ.ne h0).elim
            b_root := by
              intro h η s hs
              try dsimp only
              generalize topCase h = c0
              rcases c0 with h0 | h0
              all_goals first
                | exact T.b_root h0 η s hs
                | exact (hℓ.ne h0).elim }, ?_⟩
  have hs : ∀ {i : Ordinal.{u}}, i < ℓ → i < Order.succ ℓ := fun h => h.trans_le (Order.le_succ ℓ)
  refine StrictTree.ext_pt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi η
    try dsimp only [StrictTree.restrict]
    generalize topCase (hs hi) = c0
    rcases c0 with h0 | h0
    all_goals first
      | exact rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm ‹_›)).elim
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm (lt_of_le_of_lt hij hj))).elim
  · intro i hi
    try dsimp only [StrictTree.restrict]
    generalize topCase (hs hi) = c0
    rcases c0 with h0 | h0
    all_goals first
      | exact rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm ‹_›)).elim
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm (lt_of_le_of_lt hij hj))).elim
  · intro i hi η
    try dsimp only [StrictTree.restrict]
    generalize topCase (hs hi) = c0
    rcases c0 with h0 | h0
    all_goals first
      | exact HEq.rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm ‹_›)).elim
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm (lt_of_le_of_lt hij hj))).elim
  · intro i hi
    try dsimp only [StrictTree.restrict]
    generalize topCase (hs hi) = c0
    rcases c0 with h0 | h0
    all_goals first
      | exact HEq.rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm ‹_›)).elim
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm (lt_of_le_of_lt hij hj))).elim
  · intro i j hij hj η
    try dsimp only [StrictTree.restrict]
    generalize topCase (hs (hij.trans_lt hj)) = c0; generalize topCase (hs hj) = c1
    rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1
    all_goals first
      | exact HEq.rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm ‹_›)).elim
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h1.symm ‹_›)).elim
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm (lt_of_le_of_lt hij hj))).elim
  · intro i j hij hj
    try dsimp only [StrictTree.restrict]
    generalize topCase (hs (hij.trans_lt hj)) = c0; generalize topCase (hs hj) = c1
    rcases c0 with h0 | h0 <;> rcases c1 with h1 | h1
    all_goals first
      | exact HEq.rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm ‹_›)).elim
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h1.symm ‹_›)).elim
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm (lt_of_le_of_lt hij hj))).elim
  · intro i hi η
    try dsimp only [StrictTree.restrict]
    generalize topCase (hs hi) = c0
    rcases c0 with h0 | h0
    all_goals first
      | exact HEq.rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm ‹_›)).elim
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm (lt_of_le_of_lt hij hj))).elim
  · intro i hi η
    try dsimp only [StrictTree.restrict]
    generalize topCase (hs hi) = c0
    rcases c0 with h0 | h0
    all_goals first
      | exact HEq.rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm ‹_›)).elim
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm (lt_of_le_of_lt hij hj))).elim
  · intro i hi
    try dsimp only [StrictTree.restrict]
    generalize topCase (hs hi) = c0
    rcases c0 with h0 | h0
    all_goals first
      | exact rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm ‹_›)).elim
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm (lt_of_le_of_lt hij hj))).elim
  · intro i hi η cc j
    try dsimp only [StrictTree.restrict]
    generalize topCase (hs hi) = c0
    rcases c0 with h0 | h0
    all_goals first
      | exact HEq.rfl
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm ‹_›)).elim
      | exact ((lt_irrefl ℓ) (lt_of_eq_of_lt h0.symm (lt_of_le_of_lt hij hj))).elim

end
end AEC
end

/-! ### From infra_12_3_tree_limit_face -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:172-178
- step: (t2a) the union of a coherent family of isomorphisms between two directed unions: if the k-th isomorphisms commute with the inclusions, they have a common extension, an isomorphism of the unions (well defined by injectivity and commutation, onto because every element of the second union comes from some level).
- excerpt: aec.tex 4716 "At a limit i ≤ ϵ, take unions along each branch and in the reference chain. The lower-dimensional working scheme has the chain and common-upper-bound properties, and these unions have size µ. The coherent boundary maps have unions which are onto the reference boundary: each previous reference vertex was already the image of the corresponding branch vertex. Thus the invariant persists."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_tree_limit` (the union of compatible isomorphisms on one face `infra_12_3_tree_limit_face`, the union of the boundary maps `infra_12_3_tree_limit_bunion`, the union along each branch `infra_12_3_tree_limit_branch`, the union of the reference chain `infra_12_3_tree_limit_ref`, and the assembly); no hypothesis beyond `infra_12_3_tree_limit`'s own (the general lemmas need only the data they are applied to).
-/

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_limit_face {τ : Vocabulary.{u}} {I : Type u} [LinearOrder I] [Nonempty I]
    {A B : I → Model τ} {U V : Model τ}
    (incA : ∀ i j : I, i ≤ j → (A i).carrier ↪[τ] (A j).carrier)
    (incB : ∀ i j : I, i ≤ j → (B i).carrier ↪[τ] (B j).carrier)
    (gA : ∀ k, (A k).carrier ↪[τ] U.carrier) (gB : ∀ k, (B k).carrier ↪[τ] V.carrier)
    (hgA : ∀ i j (h : i ≤ j) x, gA j (incA i j h x) = gA i x)
    (hgB : ∀ i j (h : i ≤ j) x, gB j (incB i j h x) = gB i x)
    (covA : ∀ y, ∃ k x, gA k x = y) (covB : ∀ y, ∃ k x, gB k x = y)
    (e : ∀ k, (A k).carrier ≃[τ] (B k).carrier)
    (he : ∀ i j (h : i ≤ j) x, e j (incA i j h x) = incB i j h (e i x)) :
    ∃ E : U.carrier ≃[τ] V.carrier, ∀ k x, E (gA k x) = gB k (e k x) := by
  classical
  choose kA xA hxA using covA
  choose kB xB hxB using covB
  have wd : ∀ k x k' x', gA k x = gA k' x' → gB k (e k x) = gB k' (e k' x') := by
    intro k x k' x' h
    have h1 : incA k (max k k') (le_max_left _ _) x = incA k' (max k k') (le_max_right _ _) x' :=
      (gA (max k k')).injective (by rw [hgA, hgA, h])
    rw [← hgB k (max k k') (le_max_left _ _), ← he, h1, he, hgB]
  have heS : ∀ i j (h : i ≤ j) y, (e j).symm (incB i j h y) = incA i j h ((e i).symm y) := by
    intro i j h y
    apply (e j).injective
    rw [he]
    simp only [FirstOrder.Language.Equiv.apply_symm_apply]
  have wd' : ∀ k y k' y', gB k y = gB k' y' →
      gA k ((e k).symm y) = gA k' ((e k').symm y') := by
    intro k y k' y' h
    have h1 : incB k (max k k') (le_max_left _ _) y = incB k' (max k k') (le_max_right _ _) y' :=
      (gB (max k k')).injective (by rw [hgB, hgB, h])
    rw [← hgA k (max k k') (le_max_left _ _), ← heS, h1, heS, hgA]
  let E : U.carrier → V.carrier := fun y => gB (kA y) (e (kA y) (xA y))
  let F : V.carrier → U.carrier := fun z => gA (kB z) ((e (kB z)).symm (xB z))
  have hE : ∀ k x, E (gA k x) = gB k (e k x) := fun k x => wd _ _ _ _ (hxA _)
  have hF : ∀ k y, F (gB k y) = gA k ((e k).symm y) := fun k y => wd' _ _ _ _ (hxB _)
  have tup : ∀ {r : ℕ} (xs : Fin r → U.carrier), ∃ j a, gA j ∘ a = xs := by
    intro r xs
    obtain ⟨j, hj⟩ := Finite.exists_le (fun i => kA (xs i))
    exact ⟨j, fun i => incA _ j (hj i) (xA (xs i)), funext fun i => by simp [hgA, hxA]⟩
  refine ⟨{
    toFun := E
    invFun := F
    left_inv := ?_
    right_inv := ?_
    map_fun' := ?_
    map_rel' := ?_ }, hE⟩
  · intro y
    show F (gB _ _) = y
    rw [hF, FirstOrder.Language.Equiv.symm_apply_apply]
    exact hxA y
  · intro z
    show E (gA _ _) = z
    rw [hE, FirstOrder.Language.Equiv.apply_symm_apply]
    exact hxB z
  · intro r fn xs
    obtain ⟨j, a, rfl⟩ := tup xs
    show E (FirstOrder.Language.Structure.funMap fn (gA j ∘ a)) = FirstOrder.Language.Structure.funMap fn (E ∘ gA j ∘ a)
    rw [← (gA j).map_fun, hE, (e j).map_fun, (gB j).map_fun]
    congr 1
    funext i
    simp [hE]
  · intro r rl xs
    obtain ⟨j, a, rfl⟩ := tup xs
    show FirstOrder.Language.Structure.RelMap rl (E ∘ gA j ∘ a) ↔ FirstOrder.Language.Structure.RelMap rl (gA j ∘ a)
    have : E ∘ gA j ∘ a = gB j ∘ e j ∘ a := funext fun i => hE j (a i)
    rw [this, (gA j).map_rel, (gB j).map_rel, (e j).map_rel]

end
end AEC
end

/-! ### From infra_12_3_tree_out -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:119-121
- step: (t4) a stage of strict height succ ϵ (levels i < succ ϵ, i.e. i ≤ ϵ) is a BranchTree of height ϵ with the splitting property: reindex the bounds along Order.lt_succ_iff.
- excerpt: aec.tex 4698 "We construct a binary tree of branch worlds C_η in G_L, for η ∈ ≤ϵ2, and a single increasing reference chain (R_i: i ≤ ϵ) in that scheme."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_tree` (t0 stages `StrictTree` in Section12/StrictTree.lean; t1 successor top level `infra_12_3_tree_succ`; t2 limit top level `infra_12_3_tree_limit`; t3 recursion: root `infra_12_3_tree_root`, adding a top level `infra_12_3_tree_extend`, unions of chains of stages `infra_12_3_tree_union`, Zorn `infra_12_3_tree_zorn`; t4 reading the stage of strict height succ ϵ as a BranchTree `infra_12_3_tree_out`, and the assembly); no hypothesis beyond `infra_12_3_up_tree`'s own.
-/

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_out {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
    {SD : StabilizedTypeDiagram K} {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier} {ϵ : Ordinal.{u}}
    (T : StrictTree K D SD L Q μ (Order.succ ϵ) β X PX f) :
    ∃ Tr : BranchTree K D L Q μ ϵ β X f, Tr.Splits SD := by
  have s : ∀ {i : Ordinal.{u}}, i ≤ ϵ → i < Order.succ ϵ := fun h => Order.lt_succ_of_le h
  refine ⟨{ C := fun i hi η => T.C i (s hi) η
            R := fun i hi => T.R i (s hi)
            PC := fun i hi η => T.PC i (s hi) η
            PR := fun i hi => T.PR i (s hi)
            C_uniform := fun i hi η => T.C_uniform i (s hi) η
            R_uniform := fun i hi => T.R_uniform i (s hi)
            incC := fun hij hj η => T.incC hij (s hj) η
            incR := fun hij hj => T.incR hij (s hj)
            incC_pointed := fun hij hj η => T.incC_pointed hij (s hj) η
            incR_pointed := fun hij hj => T.incR_pointed hij (s hj)
            R_step := fun i hi => T.R_step i (s hi)
            copyF := fun i hi η => T.copyF i (s hi) η
            copyF_inc := fun hij hj η => T.copyF_inc hij (s hj) η
            b := fun i hi η => T.b i (s hi) η
            b_pointed := fun i hi η => T.b_pointed i (s hi) η
            b_comm := fun hij hj η => T.b_comm hij (s hj) η
            testFace := fun i hi => T.testFace i (s hi)
            test := fun i hi => T.test i (s hi)
            test_same := fun i hi => T.test_same i (s hi)
            C_root := T.C_root (s (branchRoot_le ϵ))
            R_root := T.R_root (s (branchRoot_le ϵ))
            copyF_root := T.copyF_root (s (branchRoot_le ϵ))
            b_root := T.b_root (s (branchRoot_le ϵ)) }, ?_⟩
  intro i hi η
  exact T.splits i (s hi) η

end
end AEC
end

/-! ### From infra_12_3_tree_succ_children -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:145-150
- step: (t1b) the two children of a branch world C_η at level i, for its copy f_η of f: the return transport over C_η along the arrow X⁻ = C_∅ → C_η, which carries f to f_η.
- excerpt: aec.tex 4710 "For each η ∈ 2, an isomorphism X⁻ ≃ C_η can be chosen to take f to f_η. ... Transport the minus and plus extensions along this return isomorphism, using e on the plus base. They give children ... over C_η, with opposite comparisons to f_η and with the given identification between their proper upper vertices."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_tree_succ` (the reference step, the children of each branch world, and the assembly of the new level with the plus-child boundary extension); no hypothesis beyond `infra_12_3_tree_succ`'s own.
-/

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_succ_children (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K)
    (SD : StabilizedTypeDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D) (hX : X.UniformAt μ)
    (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f)
    (hret : ReturnTransport D SD Q μ PX f ch0)
    {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f) (i : Ordinal.{u}) (hi : i < ℓ)
    (η : Set.Iio i → Bool) :
    Nonempty (BranchChildren D SD Q μ β (T.PC i hi η) (T.copyF i hi η)) := by
  have key : ∀ (Z : GeometricSystem K m L) (PZ : Z.IsPointed D), Z = X → HEq PZ PX →
      ∀ (cz : α → (Z.vertex Finset.univ).carrier), (∀ a, HEq (cz a) (f a)) →
      ∀ {W : GeometricSystem K m L} {PW : W.IsPointed D} (g : GeometricArrow K Z W),
      g.IsPointed PZ PW → ∃ g' : GeometricArrow K X W, g'.IsPointed PX PW ∧
        ∀ a, g'.onVertex Finset.univ (f a) = g.onVertex Finset.univ (cz a) := by
    rintro Z PZ rfl hP cz hc W PW g hg
    obtain rfl := eq_of_heq hP
    obtain rfl : cz = f := funext fun a => eq_of_heq (hc a)
    exact ⟨g, hg, fun a => rfl⟩
  have h0 : (0 : Ordinal.{u}) < ℓ := lt_of_le_of_lt (zero_le : (0 : Ordinal.{u}) ≤ i) hi
  obtain ⟨g, hg, hgf⟩ := key _ _ (T.C_root h0 _) (T.PC_root h0 _) _ (T.copyF_root h0 _)
    (T.incC (zero_le : (0 : Ordinal.{u}) ≤ i) hi η) (T.incC_pointed _ hi η)
  have hn := hret (T.C i hi η) (T.PC i hi η) (T.C_uniform i hi η) g hg
  have hfun : (fun a => g.onVertex Finset.univ (f a)) = T.copyF i hi η :=
    funext fun a => (hgf a).trans (T.copyF_inc _ hi η a)
  rw [hfun] at hn
  exact hn

end
end AEC
end

/-! ### From infra_12_3_tree_succ_ref -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:136-140
- step: (t1a) the reference step R_i → R_{i+1}: a pointed uniform step of shape Q over R_i (the minus child of the return transport over R_i, along the arrow X⁻ = R_0 → R_i).
- excerpt: aec.tex 4706 "Choose a reference step R_i → R_{i+1} of shape Q. Such a step exists: categoricity of G_L identifies R_i with X⁻, and we transport the given extension X⁻ → Y⁻ along that identification."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_tree_succ` (the reference step, the children of each branch world, and the assembly of the new level with the plus-child boundary extension); no hypothesis beyond `infra_12_3_tree_succ`'s own.
-/

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_succ_ref (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K)
    (SD : StabilizedTypeDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D) (hX : X.UniformAt μ)
    (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f)
    (hret : ReturnTransport D SD Q μ PX f ch0)
    {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f) (i : Ordinal.{u}) (hi : i < ℓ) :
    ∃ (R' : GeometricSystem K m L) (PR' : R'.IsPointed D) (_ : R'.UniformAt μ)
      (r : GeometricArrow K (T.R i hi) R'), r.IsPointed (T.PR i hi) PR' ∧ r.IsStepOfShape Q μ := by
  have key : ∀ (Z : GeometricSystem K m L) (PZ : Z.IsPointed D), Z = X → HEq PZ PX →
      ∀ {W : GeometricSystem K m L} {PW : W.IsPointed D} (g : GeometricArrow K Z W),
      g.IsPointed PZ PW → ∃ g' : GeometricArrow K X W, g'.IsPointed PX PW := by
    rintro Z PZ rfl hP W PW g hg
    obtain rfl := eq_of_heq hP
    exact ⟨g, hg⟩
  have h0 : (0 : Ordinal.{u}) < ℓ := lt_of_le_of_lt (zero_le : (0 : Ordinal.{u}) ≤ i) hi
  obtain ⟨g, hg⟩ := key _ _ (T.R_root h0) (T.PR_root h0)
    (T.incR (zero_le : (0 : Ordinal.{u}) ≤ i) hi) (T.incR_pointed _ hi)
  obtain ⟨ch⟩ := hret (T.R i hi) (T.PR i hi) (T.R_uniform i hi) g hg
  exact ⟨ch.child false, ch.P false, ch.uniform false, ch.inc false, ch.inc_pointed false,
    ch.inc_step false⟩

end
end AEC
end

/-! ### From infra_12_3_tree_union -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:172-173
- step: (t3c) a nonempty chain of stages (ordered by agreement), of bounded heights, has an upper bound: the stage of strict height the supremum of the heights whose level i is that of any member of height > i.
- excerpt: aec.tex 4716 "take unions along each branch and in the reference chain"; 4698 "Those images will be retained at all later stages."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_tree` (t0 stages `StrictTree` in Section12/StrictTree.lean; t1 successor top level `infra_12_3_tree_succ`; t2 limit top level `infra_12_3_tree_limit`; t3 recursion: root `infra_12_3_tree_root`, adding a top level `infra_12_3_tree_extend`, unions of chains of stages `infra_12_3_tree_union`, Zorn `infra_12_3_tree_zorn`; t4 reading the stage of strict height succ ϵ as a BranchTree `infra_12_3_tree_out`, and the assembly); no hypothesis beyond `infra_12_3_up_tree`'s own.
-/

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_union {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
    {SD : StabilizedTypeDiagram K} {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier}
    (S : Set (Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f))
    (hS : IsChain StrictTree.Agrees S) (hne : S.Nonempty) (B : Ordinal.{u})
    (hB : ∀ a ∈ S, a.1 ≤ B) :
    ∃ v : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f, ∀ a ∈ S, StrictTree.Agrees a v := by
  classical
  have trans : ∀ {a b c : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f},
      StrictTree.Agrees a b → StrictTree.Agrees b c → StrictTree.Agrees a c := by
    rintro ⟨la, a⟩ ⟨lb, b⟩ ⟨lc, c⟩ ⟨h1, e1⟩ ⟨h2, e2⟩
    refine ⟨h1.trans h2, ?_⟩
    simp only at h1 h2 e1 e2 ⊢
    rw [← StrictTree.restrict_restrict h1 h2 c, e2, e1]
  have upper2 : ∀ a ∈ S, ∀ b ∈ S, ∃ m ∈ S, StrictTree.Agrees a m ∧ StrictTree.Agrees b m := by
    intro a ha b hb
    by_cases hab : a = b
    · subst hab; exact ⟨a, ha, ⟨le_rfl, rfl⟩, ⟨le_rfl, rfl⟩⟩
    rcases hS ha hb hab with h | h
    · exact ⟨b, hb, h, ⟨le_rfl, rfl⟩⟩
    · exact ⟨a, ha, ⟨le_rfl, rfl⟩, h⟩
  have upper3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∃ m ∈ S, StrictTree.Agrees a m ∧
      StrictTree.Agrees b m ∧ StrictTree.Agrees c m := by
    intro a ha b hb c hc
    obtain ⟨m1, hm1, h1, h2⟩ := upper2 a ha b hb
    obtain ⟨m, hm, h3, h4⟩ := upper2 m1 hm1 c hc
    exact ⟨m, hm, trans h1 h3, trans h2 h3, h4⟩
  have hbdd : BddAbove (Sigma.fst '' S) := ⟨B, by rintro _ ⟨a, ha, rfl⟩; exact hB a ha⟩
  have hle : ∀ a ∈ S, a.1 ≤ sSup (Sigma.fst '' S) := fun a ha => le_csSup hbdd ⟨a, ha, rfl⟩
  by_cases hatt : ∃ a ∈ S, a.1 = sSup (Sigma.fst '' S)
  · obtain ⟨⟨la, A⟩, ha, hal⟩ := hatt
    refine ⟨⟨la, A⟩, fun b hb => ?_⟩
    obtain ⟨⟨lm, M⟩, hm, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 b hb _ ha
    obtain ⟨lb, B'⟩ := b
    dsimp only at h1 h2 e1 e2 hal
    obtain rfl : lm = la := le_antisymm (hal ▸ hle _ hm) h2
    subst e1 e2
    exact ⟨h1, rfl⟩
  have hex : ∀ i : Ordinal.{u}, ∃ a, a ∈ S ∧ (i < sSup (Sigma.fst '' S) → i < a.1) := by
    intro i
    by_cases hi : i < sSup (Sigma.fst '' S)
    · obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := exists_lt_of_lt_csSup (hne.image _) hi
      exact ⟨a, ha, fun _ => h⟩
    · obtain ⟨a, ha⟩ := hne
      exact ⟨a, ha, fun h => (hi h).elim⟩
  obtain ⟨sel⟩ : Nonempty (∀ i : Ordinal.{u},
      {a : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f // a ∈ S ∧ (i < sSup (Sigma.fst '' S) → i < a.1)}) :=
    ⟨fun i => ⟨_, Classical.choose_spec (hex i)⟩⟩
  have eC : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i : Ordinal.{u}) (hpi : i < p.1) (hqi : i < q.1)
      (η : Set.Iio i → Bool), p.2.C i hpi η = q.2.C i hqi η := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq i hpi hqi η
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    rfl
  have eR : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i : Ordinal.{u}) (hpi : i < p.1) (hqi : i < q.1),
      p.2.R i hpi = q.2.R i hqi := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq i hpi hqi
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    rfl
  have gPC : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i : Ordinal.{u}) (hpi : i < p.1) (hqi : i < q.1) (η : Set.Iio i → Bool), HEq (p.2.PC i hpi η) (q.2.PC i hqi η) := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    intros
    first | exact HEq.rfl | rfl
  have gPR : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i : Ordinal.{u}) (hpi : i < p.1) (hqi : i < q.1), HEq (p.2.PR i hpi) (q.2.PR i hqi) := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    intros
    first | exact HEq.rfl | rfl
  have gcopy : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i : Ordinal.{u}) (hpi : i < p.1) (hqi : i < q.1) (η : Set.Iio i → Bool), HEq (p.2.copyF i hpi η) (q.2.copyF i hqi η) := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    intros
    first | exact HEq.rfl | rfl
  have gb : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i : Ordinal.{u}) (hpi : i < p.1) (hqi : i < q.1) (η : Set.Iio i → Bool), HEq (p.2.b i hpi η) (q.2.b i hqi η) := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    intros
    first | exact HEq.rfl | rfl
  have gtf : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i : Ordinal.{u}) (hpi : Order.succ i < p.1) (hqi : Order.succ i < q.1), p.2.testFace i hpi = q.2.testFace i hqi := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    intros
    first | exact HEq.rfl | rfl
  have gtest : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i : Ordinal.{u}) (hpi : Order.succ i < p.1) (hqi : Order.succ i < q.1) (η : Set.Iio i → Bool) (c : Bool) (j : β), HEq (p.2.test i hpi η c j) (q.2.test i hqi η c j) := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    intros
    first | exact HEq.rfl | rfl
  have gincC : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i j : Ordinal.{u}) (hij : i ≤ j) (hpj : j < p.1) (hqj : j < q.1) (η : Set.Iio j → Bool), HEq (p.2.incC hij hpj η) (q.2.incC hij hqj η) := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    intros
    first | exact HEq.rfl | rfl
  have gincR : ∀ (p q : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f), p ∈ S → q ∈ S → ∀ (i j : Ordinal.{u}) (hij : i ≤ j) (hpj : j < p.1) (hqj : j < q.1), HEq (p.2.incR hij hpj) (q.2.incR hij hqj) := by
    rintro ⟨lp, P⟩ ⟨lq, P'⟩ hp hq
    obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
    dsimp only at h1 h2 e1 e2; subst e1 e2
    intros
    first | exact HEq.rfl | rfl
  refine ⟨⟨sSup (Sigma.fst '' S),
    { C := fun i hi η => (sel i).1.2.C i ((sel i).2.2 hi) η
      R := fun i hi => (sel i).1.2.R i ((sel i).2.2 hi)
      PC := fun i hi η => (sel i).1.2.PC i ((sel i).2.2 hi) η
      PR := fun i hi => (sel i).1.2.PR i ((sel i).2.2 hi)
      C_uniform := fun i hi η => (sel i).1.2.C_uniform i ((sel i).2.2 hi) η
      R_uniform := fun i hi => (sel i).1.2.R_uniform i ((sel i).2.2 hi)
      incC := fun {i j} hij hj η => cast (congrArg
        (fun Z => GeometricArrow K Z ((sel j).1.2.C j ((sel j).2.2 hj) η))
        (eC (sel j).1 (sel i).1 (sel j).2.1 (sel i).2.1 i (hij.trans_lt ((sel j).2.2 hj))
          ((sel i).2.2 (hij.trans_lt hj)) (branchRestrict hij η)))
        ((sel j).1.2.incC hij ((sel j).2.2 hj) η)
      incR := fun {i j} hij hj => cast (congrArg
        (fun Z => GeometricArrow K Z ((sel j).1.2.R j ((sel j).2.2 hj)))
        (eR (sel j).1 (sel i).1 (sel j).2.1 (sel i).2.1 i (hij.trans_lt ((sel j).2.2 hj))
          ((sel i).2.2 (hij.trans_lt hj))))
        ((sel j).1.2.incR hij ((sel j).2.2 hj))
      incC_pointed := by
        intro i j hij hj η
        try dsimp only
        generalize sel i = p; generalize sel j = q
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
        dsimp only at h1 h2 e1 e2; subst e1 e2
        exact M.incC_pointed hij _ η
      incR_pointed := by
        intro i j hij hj
        try dsimp only
        generalize sel i = p; generalize sel j = q
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
        dsimp only at h1 h2 e1 e2; subst e1 e2
        exact M.incR_pointed hij _
      incC_refl := by
        intro j hj η
        try dsimp only
        generalize sel j = p
        obtain ⟨⟨lp, M⟩, hp, hpi⟩ := p
        exact M.incC_refl _ η
      incR_refl := by
        intro j hj
        try dsimp only
        generalize sel j = p
        obtain ⟨⟨lp, M⟩, hp, hpi⟩ := p
        exact M.incR_refl _
      incC_comp := by
        intro i j k hij hjk hk η
        try dsimp only
        generalize sel i = p; generalize sel j = q; generalize sel k = r
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lr, P''⟩, hr, hri⟩ := r
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩, ⟨h3, e3⟩⟩ := upper3 _ hp _ hq _ hr
        dsimp only at h1 h2 h3 e1 e2 e3; subst e1 e2 e3
        exact M.incC_comp hij hjk _ η
      incR_comp := by
        intro i j k hij hjk hk
        try dsimp only
        generalize sel i = p; generalize sel j = q; generalize sel k = r
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lr, P''⟩, hr, hri⟩ := r
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩, ⟨h3, e3⟩⟩ := upper3 _ hp _ hq _ hr
        dsimp only at h1 h2 h3 e1 e2 e3; subst e1 e2 e3
        exact M.incR_comp hij hjk _
      R_step := by
        intro i hi
        try dsimp only
        generalize sel i = p; generalize sel (Order.succ i) = q
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
        dsimp only at h1 h2 e1 e2; subst e1 e2
        exact M.R_step i _
      copyF := fun i hi η => (sel i).1.2.copyF i ((sel i).2.2 hi) η
      copyF_inc := by
        intro i j hij hj η
        try dsimp only
        generalize sel i = p; generalize sel j = q
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
        dsimp only at h1 h2 e1 e2; subst e1 e2
        exact M.copyF_inc hij _ η
      b := fun i hi η => (sel i).1.2.b i ((sel i).2.2 hi) η
      b_pointed := fun i hi η => (sel i).1.2.b_pointed i ((sel i).2.2 hi) η
      b_comm := by
        intro i j hij hj η
        try dsimp only
        generalize sel i = p; generalize sel j = q
        obtain ⟨⟨lp, P⟩, hp, hpi⟩ := p; obtain ⟨⟨lq, P'⟩, hq, hqi⟩ := q
        obtain ⟨⟨lm, M⟩, -, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := upper2 _ hp _ hq
        dsimp only at h1 h2 e1 e2; subst e1 e2
        exact M.b_comm hij _ η
      testFace := fun i hi => (sel (Order.succ i)).1.2.testFace i ((sel (Order.succ i)).2.2 hi)
      test := fun i hi => (sel (Order.succ i)).1.2.test i ((sel (Order.succ i)).2.2 hi)
      test_same := fun i hi => (sel (Order.succ i)).1.2.test_same i ((sel (Order.succ i)).2.2 hi)
      splits := fun i hi => (sel (Order.succ i)).1.2.splits i ((sel (Order.succ i)).2.2 hi)
      C_root := fun h => (sel 0).1.2.C_root ((sel 0).2.2 h)
      R_root := fun h => (sel 0).1.2.R_root ((sel 0).2.2 h)
      PC_root := fun h => (sel 0).1.2.PC_root ((sel 0).2.2 h)
      PR_root := fun h => (sel 0).1.2.PR_root ((sel 0).2.2 h)
      copyF_root := fun h => (sel 0).1.2.copyF_root ((sel 0).2.2 h)
      b_root := fun h => (sel 0).1.2.b_root ((sel 0).2.2 h) }⟩, fun a ha => ?_⟩
  obtain ⟨la, A⟩ := a
  refine ⟨hle _ ha, StrictTree.ext_pt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro i hi η
    exact eC _ _ (sel i).2.1 ha i _ hi η
  · intro i hi
    exact eR _ _ (sel i).2.1 ha i _ hi
  · intro i hi η
    exact gPC _ _ (sel i).2.1 ha i _ hi η
  · intro i hi
    exact gPR _ _ (sel i).2.1 ha i _ hi
  · intro i j hij hj η
    exact (cast_heq _ _).trans (gincC _ _ (sel j).2.1 ha i j hij _ hj η)
  · intro i j hij hj
    exact (cast_heq _ _).trans (gincR _ _ (sel j).2.1 ha i j hij _ hj)
  · intro i hi η
    exact gcopy _ _ (sel i).2.1 ha i _ hi η
  · intro i hi η
    exact gb _ _ (sel i).2.1 ha i _ hi η
  · intro i hi
    exact gtf _ _ (sel (Order.succ i)).2.1 ha i _ hi
  · intro i hi η c j
    exact gtest _ _ (sel (Order.succ i)).2.1 ha i _ hi η c j
end
end AEC
end

/-! ### From infra_12_3_up_count -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:112-114
- step: (h) the count: 2^ϵ lists of length at most σ in pairwise different orbits over at most χ parameters contradict the bound χ of Lemma 6.1.
- excerpt: aec.tex 4696 "so that Lemma 6.1 gives at most χ orbits of σ-lists over χ parameters"; 4720 "Consequently the 2^ϵ lists j_η (f_η) lie in different orbits over A. This contradicts the bound χ."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of its file note).
- note: proved (Dec 15): `orbitFamily_overflow` against `infra_11_10_orbit_bound` (Lemma 6.1 in the scheme, `general_lemma_6_1_scheme`).
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_up_count {S : SystemShape.{u}} {K : AbstractElementaryClass.{u}}
    (W : WorkingScheme K S) (Pd : TermPresentationData W) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) {sc : TreeScale μ} (hlab : #(Σ v, Pd.fs.Lab v) + sc.σ < sc.χ)
    {ι : Type u} (hι : #ι ≤ sc.σ) (F : OrbitFamily W hμ sc ι)
    (hcard : #F.Branch = (2 : Cardinal.{u}) ^ sc.ε)
    (hsep : ∀ b1 b2, b1 ≠ b2 →
      ¬ W.DiagramEq (X := F.U) (Y := F.U) (Sum.elim (F.image b1) F.param)
        (Sum.elim (F.image b2) F.param)) : False := by
  exact orbitFamily_overflow F hcard hsep (infra_11_10_orbit_bound W Pd hμ hlab hι F)

end
end AEC
end

/-! ### From infra_12_3_up_leaf -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:182-185
- step: (f) leaf isomorphisms: the induction hypothesis on the (n - 1)-axis worlds C_η and R_ϵ with the boundary prescription b_η gives a full isomorphism j_η : C_η ≃ R_ϵ.
- excerpt: aec.tex 4718 "At a leaf, apply the induction hypothesis once more, this time to the (n - 1)-axis worlds C_η and R_ϵ, with the boundary prescription b_η. Obtain a full isomorphism j_η: C_η ≃ R_ϵ."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of its file note).
- note: proved (Dec 15): one application of `ExactBoundaryLiftingAt` (the induction hypothesis) to `C_η`, `R_ϵ` and `b_η`.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_up_leaf (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K) {m : ℕ}
    {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}} {ϵ : Ordinal.{u}} {α β : Type u}
    {X : GeometricSystem K m L} {f : α → (X.vertex Finset.univ).carrier}
    (hlift : ExactBoundaryLiftingAt D m L μ) (Tr : BranchTree K D L Q μ ϵ β X f)
    (η : Set.Iio ϵ → Bool) : Tr.LeafIsoAt η := by
  obtain ⟨e, h1, h2, h3, h4⟩ := hlift _ _ (Tr.PC ϵ le_rfl η) (Tr.PR ϵ le_rfl)
    (Tr.C_uniform ϵ le_rfl η) (Tr.R_uniform ϵ le_rfl) (Tr.b ϵ le_rfl η) (Tr.b_pointed ϵ le_rfl η)
  exact ⟨e, h1, h2, h3, h4⟩

end
end AEC
end

/-! ### From infra_12_3_fail_lists -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:90-101
- step: (b5) the failing lists (13): a failure of joint comparison is read as a bounded list f of the top of X⁻ (all lower-face occurrences) followed by an upper test d⁻ in the proper upper vertices, with d⁺ = h(d⁻), whose comparisons in the tops of Y⁻ and Y⁺ differ at an infinite bound σ < µ.
- excerpt: aec.tex 4690 "If joint comparison fails, choose bounded lists f from X⁻ and d⁻ from the proper vertices of Y⁻ witnessing failure, and put d⁺ = h(d⁻). All occurrences from the lower layer may be included in f; all the remaining occurrences lie in these upper proper vertices. The comparisons of (f, d⁻) in Y⁻ and (e(f), d⁺) in Y⁺ (13) differ."; 4694 "Choose an infinite cardinal σ < µ bounding the lengths of the lists."
- note: proved (Dec 15): the lower-face occurrences (last axis absent) are pushed to the top of X⁻ as f, the others read as faces `toOld` of the upper layer as the test; the comparison moves to the upper-layer tops along the strong inclusions (`SD.of_strong`) and survives the reindexing (`infra_12_3_fail_reindex`); σ < µ from σ < t(σ) ≤ |X_a| = µ. Split (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_failing` (split into minus child, image witness, plus child, reindexing, failing lists and assembly); no hypothesis beyond `infra_12_3_up_failing`'s own.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_fail_lists (K : AbstractElementaryClass.{u}) (SD : StabilizedTypeDiagram K) {m : ℕ}
    {L Q : Set (Finset (Fin m))} (hL : Admissible m L) (hQ : Q ⊆ L)
    (X Y : GeometricSystem K (m + 1) (extendFamily m L Q)) (h : PrescribedBoundaryIso K X Y)
    {μ : Cardinal.{u}} (hXc : Model.card (X.vertex Finset.univ) = μ)
    (hYc : Model.card (Y.vertex Finset.univ) = μ) (hls : SD.t (lsNumber K) ≤ μ)
    {α : Type u} (occ : α → Σ s : {s : Finset (Fin (m + 1)) // s ≠ Finset.univ},
      (X.vertex s.1).carrier) (hfail : ¬ h.JointDiagramAt SD occ) :
    ∃ (αf β : Type u) (f : αf → ((X.lowerLayer hL).vertex Finset.univ).carrier)
      (tf : β → {s : Finset (Fin m) // s ≠ Finset.univ})
      (d : ∀ j, ((X.upperLayer hL hQ).vertex (tf j).1).carrier) (σ : Cardinal.{u}),
      aleph0 ≤ σ ∧ σ < μ ∧ #αf ≤ σ ∧ #β ≤ σ ∧
      TopListsDiffer SD (X.upperLayer hL hQ) (Y.upperLayer hL hQ)
        (topTestList _ (fun a => X.layerMap hL hQ Finset.univ (f a)) tf d)
        (topTestList _ (fun a => Y.layerMap hL hQ Finset.univ (h.splitLower hL Finset.univ (f a))) tf
          (fun j => (h.splitUpper hL hQ).onFace _ (tf j).2 (d j))) := by
  classical
  unfold PrescribedBoundaryIso.JointDiagramAt at hfail
  push Not at hfail
  obtain ⟨σ, hσ, hσinf, hX', hY', hns⟩ := hfail
  let p : α → Prop := fun i => Fin.last m ∉ (occ i).1.1
  let E : {i // p i} ⊕ {i // ¬ p i} ≃ α := Equiv.sumCompl p
  have hsub_c : ∀ i : {i // p i}, (occ i.1).1.1 ⊆ castUp m Finset.univ := fun i x hx => by
    induction x using Fin.lastCases with
    | last => exact absurd hx i.2
    | cast j => exact Finset.mem_map_of_mem _ (Finset.mem_univ j)
  have hsub_w : ∀ j : {i // ¬ p i},
      (occ j.1).1.1 ⊆ withLast m (toOld m (occ j.1).1.1) := fun j x hx => by
    induction x using Fin.lastCases with
    | last => exact last_mem_withLast m _
    | cast i => exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (mem_toOld.mpr hx))
  have hne : ∀ j : {i // ¬ p i}, toOld m (occ j.1).1.1 ≠ Finset.univ := fun j heq =>
    (occ j.1).1.2 (by
      apply Finset.eq_univ_of_forall
      intro x
      induction x using Fin.lastCases with
      | last => exact not_not.mp j.2
      | cast i => exact mem_toOld.mp (by rw [heq]; exact Finset.mem_univ i))
  let f : {i // p i} → ((X.lowerLayer hL).vertex Finset.univ).carrier :=
    fun i => X.le (hsub_c i) (occ i.1).2
  let tf : {i // ¬ p i} → {s : Finset (Fin m) // s ≠ Finset.univ} :=
    fun j => ⟨toOld m (occ j.1).1.1, hne j⟩
  let d : ∀ j, ((X.upperLayer hL hQ).vertex (tf j).1).carrier :=
    fun j => X.le (hsub_w j) (occ j.1).2
  have hαf : #{i // p i} ≤ σ := (Cardinal.mk_subtype_le _).trans hσ
  have hβ : #{i // ¬ p i} ≤ σ := (Cardinal.mk_subtype_le _).trans hσ
  have hsum : #({i // p i} ⊕ {i // ¬ p i}) ≤ σ := by rw [Cardinal.mk_congr E]; exact hσ
  have hU : (Finset.univ : Finset (Fin (m + 1))) ⊆ withLast m Finset.univ := fun x _ => by
    induction x using Fin.lastCases with
    | last => exact last_mem_withLast m _
    | cast i => exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (Finset.mem_univ i))
  have h0 : SD.t σ ≤ Model.card ((X.upperLayer hL hQ).vertex Finset.univ) :=
    hX'.trans (Cardinal.mk_le_of_injective (X.le hU).injective)
  have h1 : SD.t σ ≤ Model.card ((Y.upperLayer hL hQ).vertex Finset.univ) :=
    hY'.trans (Cardinal.mk_le_of_injective (Y.le hU).injective)
  have hσμ : σ < μ :=
    lt_of_lt_of_le (le_add_self.trans_lt (SD.above σ hσinf)) (hX'.trans hXc.le)
  refine ⟨{i // p i}, {i // ¬ p i}, f, tf, d, σ, hσinf, hσμ, hαf, hβ, σ, hsum, hσinf, h0, h1, ?_⟩
  intro hsame
  apply infra_12_3_fail_reindex SD hσ hsum hσinf (X.inK _) (Y.inK _) hX' hY'
    (hls.trans hXc.ge) (hls.trans hYc.ge) _ _ E hns
  have l3 : ∀ {Z : GeometricSystem K (m + 1) (extendFamily m L Q)} {a b c e : Finset (Fin (m + 1))}
      (k1 : a ⊆ b) (k2 : b ⊆ c) (k3 : c ⊆ e) (k4 : a ⊆ e) (x : (Z.vertex a).carrier),
      Z.le k3 (Z.le k2 (Z.le k1 x)) = Z.le k4 x := by
    intro Z a b c e k1 k2 k3 k4 x
    rw [infra_11_5_le_le Z k1 k2 (k1.trans k2), infra_11_5_le_le Z _ k3 k4]
  have hcomm : ∀ (s t : Finset (Fin (m + 1))) (hs : s ≠ Finset.univ) (ht : t ≠ Finset.univ)
      (hst : s ⊆ t) (x : (X.vertex s).carrier),
      h.onFace t ht (X.le hst x) = Y.le hst (h.onFace s hs x) := fun s t hs ht hst x =>
    DFunLike.congr_fun (h.comm s t hs ht hst) x
  have hxs : ∀ c, X.le (Finset.subset_univ _)
      (topTestList (X.upperLayer hL hQ) (fun a => X.layerMap hL hQ Finset.univ (f a)) tf d c) =
      X.le (Finset.subset_univ _) (occ (E c)).2 := by
    rintro (i | j)
    · exact l3 _ _ _ _ _
    · exact l3 _ _ _ _ _
  have hys : ∀ c, Y.le (Finset.subset_univ _)
      (topTestList (Y.upperLayer hL hQ)
        (fun a => Y.layerMap hL hQ Finset.univ (h.splitLower hL Finset.univ (f a))) tf
        (fun j => (h.splitUpper hL hQ).onFace _ (tf j).2 (d j)) c) =
      Y.le (Finset.subset_univ _) (h.onFace (occ (E c)).1.1 (occ (E c)).1.2 (occ (E c)).2) := by
    rintro (i | j)
    · show Y.le _ (Y.le _ (h.onFace _ _ (X.le _ _))) = _
      rw [hcomm _ _ (occ i.1).1.2]
      exact l3 _ _ _ _ _
    · show Y.le _ (Y.le _ (h.onFace _ _ (X.le _ _))) = _
      rw [hcomm _ _ (occ j.1).1.2]
      exact l3 _ _ _ _ _
  have B := SD.of_strong hsum (X.inK _) (X.inK _) h0 hX' _ _ (X.le (Finset.subset_univ _)) hσinf
    (X.le_strong _) hxs
  have C := SD.of_strong hsum (Y.inK _) (Y.inK _) h1 hY' _ _ (Y.le (Finset.subset_univ _)) hσinf
    (Y.le_strong _) hys
  exact SD.trans hsum (X.inK _) (Y.inK _) (Y.inK _) hX' h1 hY' _ _ _
    (SD.trans hsum (X.inK _) (X.inK _) (Y.inK _) hX' h0 h1 _ _ _
      (SD.symm hsum (X.inK _) (X.inK _) h0 hX' _ _ B) hsame) C

end
end AEC
end

/-! ### From infra_12_3_up_separate -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:185-188
- step: (g) separation: with A the reference images of the splitting tests (at most χ), the 2^ϵ lists j_η(f_η), read in an object of G_L presenting R_ϵ, lie in pairwise different orbits over A.
- excerpt: aec.tex 4718 "Let A be the list of all reference images of the splitting tests. Its length is at most χ, since there were at most χ splitting nodes and each test had length at most σ."; 4720 "For two different leaves, use their first splitting node. The associated test has the same image in A on both branches, whereas its comparison with the images of f is opposite. Arrow preservation of diagrams carries this distinction to the leaves, and j_η preserves it in R_ϵ. Consequently the 2^ϵ lists j_η (f_η) lie in different orbits over A."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of its file note). INTERPRETATION: "different orbits over A" is the negated working-scheme diagram equality of Lemma 6.1 (`W.DiagramEq` over the parameters A), as in Claim 11.10 (`OrbitFamily`); the leaves are the functions `Set.Iio ϵ → Bool` with ϵ = `sc.ε.ord`.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_up_separate (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    (SD : StabilizedTypeDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} (hL : Admissible m L)
    (W : WorkingScheme K (glShape m)) (hpack : IsWorkingPackage W) (Gb : GLSchemeBase W D m L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
      ∀ (hμ : μ ∈ W.eligible) (sc : TreeScale μ) {α β : Type u}, #α ≤ sc.σ → #β ≤ sc.σ →
        ∀ {X : GeometricSystem K m L} {f : α → (X.vertex Finset.univ).carrier}
          (Tr : BranchTree K D L Q μ sc.ε.ord β X f), Tr.Splits SD → (∀ η, Tr.LeafIsoAt η) →
          ∃ F : OrbitFamily W hμ sc α, #F.Branch = (2 : Cardinal.{u}) ^ sc.ε ∧
            ∀ b1 b2, b1 ≠ b2 →
              ¬ W.DiagramEq (X := F.U) (Y := F.U) (Sum.elim (F.image b1) F.param)
                (Sum.elim (F.image b2) F.param) := by
  have hTu : EligibleSubclass Set.univ (Set.univ : Set Cardinal.{u}) :=
    ⟨fun _ _ => trivial, fun κ => ⟨κ, le_rfl, trivial⟩, ⟨fun _ _ _ => trivial⟩⟩
  refine ⟨Set.univ, hTu, fun μ _ hμ sc α β hα hβ X f Tr hsplit hleaf => ?_⟩
  classical
  obtain ⟨U, φ, hφp, hφb, -⟩ :=
    Gb.realize μ hμ (Tr.R _ le_rfl) (Tr.PR _ le_rfl) (Tr.R_uniform _ le_rfl)
  let j := fun η => Classical.choose (hleaf η)
  have hj := fun η => Classical.choose_spec (hleaf η)
  let leaf : (sc.ε.ord.ToType → Bool) → (Set.Iio sc.ε.ord → Bool) :=
    fun b x => b (Ordinal.ToType.mk x)
  have hsi : ∀ i : Set.Iio sc.ε.ord, Order.succ i.1 ≤ sc.ε.ord := fun i => Order.succ_le_of_lt i.2
  let refImg : (Σ i : Set.Iio sc.ε.ord, (Set.Iio i.1 → Bool) × β) →
      ((Gb.G U).vertex Finset.univ).carrier := fun p =>
    φ.onVertex Finset.univ ((Tr.R _ le_rfl).le (Finset.subset_univ _)
      ((Tr.incR (hsi p.1) le_rfl).onVertex _
        ((Tr.b _ (hsi p.1) (branchSnoc p.2.1 false)).onFace _ (Tr.testFace p.1.1 (hsi p.1) p.2.1 p.2.2).2
          (Tr.test p.1.1 (hsi p.1) p.2.1 false p.2.2))))
  let A : Set (Occurrence K (glShape m) (W.asSystem hμ U)) := Set.range (fun p => Gb.topOcc U (refImg p))
  have hA : #A ≤ sc.χ := by
    have h1 := Cardinal.mk_range_le_lift (f := fun p => Gb.topOcc U (refImg p))
    have h2 := infra_12_3_sep_params sc hβ
    have h3 : Cardinal.lift.{u} #(Σ i : Set.Iio sc.ε.ord, (Set.Iio i.1 → Bool) × β) ≤
        Cardinal.lift.{u + 1} sc.χ := by
      simpa using Cardinal.lift_le.{u}.mpr h2
    exact Cardinal.lift_le.{u + 1}.mp (h1.trans h3)
  let img : (sc.ε.ord.ToType → Bool) → α → Occurrence K (glShape m) (W.asSystem hμ U) := fun b a =>
    Gb.topOcc U (φ.onVertex Finset.univ (j (leaf b) Finset.univ (Tr.copyF _ le_rfl (leaf b) a)))
  let F : OrbitFamily W hμ sc α :=
    { U := U, ρ := A, param := Subtype.val, paramCard := hA, Branch := sc.ε.ord.ToType → Bool,
      image := img }
  refine ⟨F, infra_12_3_sep_count sc, fun b1 b2 hb => ?_⟩
  have hl : leaf b1 ≠ leaf b2 := fun h => hb (funext fun y => by
    have := congrFun h (Ordinal.ToType.mk.symm y)
    simpa [leaf] using this)
  obtain ⟨i, hi, hres, hdiff⟩ := infra_12_3_sep_first _ _ hl
  let i' : Set.Iio sc.ε.ord := ⟨i, (Order.lt_succ i).trans_le hi⟩
  let ν := branchRestrict ((Order.le_succ i).trans hi) (leaf b1)
  -- the parameter part, read at the top vertex
  let pv : A → ((Gb.G U).vertex Finset.univ).carrier := fun p => refImg (Classical.choose p.2)
  have hpv : ∀ p : A, Gb.topOcc U (pv p) = p.1 := fun p => Classical.choose_spec p.2
  have hpv' : ∀ r, pv ⟨Gb.topOcc U (refImg r), ⟨r, rfl⟩⟩ = refImg r := fun r =>
    Gb.topOcc_injective U (hpv _)
  have hlist : ∀ b, Sum.elim (F.image b) F.param = fun k => Gb.topOcc U
      (Sum.elim (fun a => φ.onVertex Finset.univ (j (leaf b) Finset.univ (Tr.copyF _ le_rfl (leaf b) a))) pv k) := by
    intro b
    funext k
    cases k with
    | inl a => rfl
    | inr p => exact (hpv p).symm
  have hlen : #(α ⊕ A) < μ := by
    have hσχ : sc.σ < sc.χ := by
      have h2 : (2 : Cardinal.{u}) ^ sc.σ ≤ sc.χ ^ sc.σ :=
        Cardinal.power_le_power_right ((Cardinal.natCast_lt_aleph0 (n := 2)).le.trans sc.chi_inf)
      exact (Cardinal.cantor sc.σ).trans_le (h2.trans_eq sc.chi_pow)
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (sc.chi_inf.trans sc.chi_lt.le) ((hα.trans hσχ.le).trans_lt sc.chi_lt)
      (hA.trans_lt sc.chi_lt)
  have key : ∀ b b', branchRestrict hi (leaf b) = branchSnoc ν false →
      branchRestrict hi (leaf b') = branchSnoc ν true →
      ¬ W.DiagramEq (X := F.U) (Y := F.U) (Sum.elim (F.image b) F.param)
        (Sum.elim (F.image b') F.param) := by
    intro b b' h0 h1 hE
    obtain ⟨hjs0, hjp0, hje0, hjc0⟩ := hj (leaf b)
    obtain ⟨hjs1, hjp1, hje1, hjc1⟩ := hj (leaf b')
    obtain ⟨g0, hg0s, hg0f, hg0t⟩ :=
      infra_12_3_sep_node_arrow Tr i hi (leaf b) _ h0 (j (leaf b)) hje0 hjc0
    obtain ⟨g1, hg1s, hg1f, hg1t⟩ :=
      infra_12_3_sep_node_arrow Tr i hi (leaf b') _ h1 (j (leaf b')) hje1 hjc1
    obtain ⟨σ, hσ', hinf, c0, c1, hns⟩ := hsplit i hi ν
    let G0 := (φ.onVertex Finset.univ).comp ((j (leaf b) Finset.univ).toEmbedding.comp g0)
    let G1 := (φ.onVertex Finset.univ).comp ((j (leaf b') Finset.univ).toEmbedding.comp g1)
    have hG0 : K.Strong G0 := K.strong_trans _ _ (K.strong_trans _ _ hg0s (hjs0 _)) (φ.onVertex_strong _)
    have hG1 : K.Strong G1 := K.strong_trans _ _ (K.strong_trans _ _ hg1s (hjs1 _)) (φ.onVertex_strong _)
    obtain ⟨cN, hnN⟩ := infra_12_3_sep_transfer K SD ((Tr.C _ hi _).inK _) ((Tr.C _ hi _).inK _)
      ((Gb.G U).inK Finset.univ) hσ' hinf c0 c1 _ _ G0 G1 hG0 hG1 hns
    rw [hlist b, hlist b'] at hE
    obtain ⟨e, hes, heuv⟩ := infra_12_3_sep_bridge W Gb U hlen _ _ hE
    apply hnN
    refine SD.of_strong hσ' _ _ cN cN _ _ e hinf hes fun k => ?_
    cases k with
    | inl a =>
      have := heuv (Sum.inl a)
      simp only [Sum.elim_inl] at this
      show e (G0 (topTestList _ _ _ _ (Sum.inl a))) = G1 (topTestList _ _ _ _ (Sum.inl a))
      simp only [topTestList, Sum.elim_inl, G0, G1, Language.Embedding.comp_apply]
      rw [hg0f, hg1f]
      exact this
    | inr k =>
      let r : Σ i : Set.Iio sc.ε.ord, (Set.Iio i.1 → Bool) × β := ⟨i', ν, k⟩
      have hr := heuv (Sum.inr ⟨Gb.topOcc U (refImg r), ⟨r, rfl⟩⟩)
      simp only [Sum.elim_inr, hpv'] at hr
      show e (G0 (topTestList _ _ _ _ (Sum.inr k))) = G1 (topTestList _ _ _ _ (Sum.inr k))
      simp only [topTestList, Sum.elim_inr, G0, G1, Language.Embedding.comp_apply]
      have e0 := hg0t _ (Tr.testFace i hi ν k).2 (Tr.test i hi ν false k)
      have e1 := hg1t _ (Tr.testFace i hi ν k).2 (Tr.test i hi ν true k)
      rw [Language.Equiv.coe_toEmbedding, Language.Equiv.coe_toEmbedding, e0, e1, ← Tr.test_same i hi ν k]
      exact hr
  by_cases hc : leaf b1 i' = false
  · have hc2 : leaf b2 i' = true := by
      have := hdiff; cases h2 : leaf b2 i' <;> simp_all [i']
    refine key b1 b2 ?_ ?_
    · rw [← branchSnoc_restrict hi (leaf b1)]; exact congrArg _ hc
    · rw [← branchSnoc_restrict hi (leaf b2), ← hres]; exact congrArg _ hc2
  · have hc1 : leaf b1 i' = true := by simpa using hc
    have hc2 : leaf b2 i' = false := by
      have := hdiff; cases h2 : leaf b2 i' <;> simp_all [i']
    intro hE
    refine key b2 b1 ?_ ?_ (W.diagram_symm _ _ _ _ hE)
    · rw [← branchSnoc_restrict hi (leaf b2), ← hres]; exact congrArg _ hc2
    · rw [← branchSnoc_restrict hi (leaf b1)]; exact congrArg _ hc1

end
end AEC
end

/-! ### From infra_12_3_tree_limit_bunion -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:172-178
- step: (t2b) the union of the boundary maps: for a coherent chain of boundary isomorphisms b_k : Z_k ≅ W_k (proper faces) commuting with the inclusions, and unions U of the Z_k and V of the W_k (covered by the images), there is a prescribed boundary isomorphism U ≅ V extending every b_k (face by face from (t2a); strong as an isomorphism out of a member of K; commuting with the face inclusions because each b_k does).
- excerpt: aec.tex 4716 "At a limit i ≤ ϵ, take unions along each branch and in the reference chain. The lower-dimensional working scheme has the chain and common-upper-bound properties, and these unions have size µ. The coherent boundary maps have unions which are onto the reference boundary: each previous reference vertex was already the image of the corresponding branch vertex. Thus the invariant persists."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_tree_limit` (the union of compatible isomorphisms on one face `infra_12_3_tree_limit_face`, the union of the boundary maps `infra_12_3_tree_limit_bunion`, the union along each branch `infra_12_3_tree_limit_branch`, the union of the reference chain `infra_12_3_tree_limit_ref`, and the assembly); no hypothesis beyond `infra_12_3_tree_limit`'s own (the general lemmas need only the data they are applied to).
-/

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_limit_bunion (K : AbstractElementaryClass.{u}) {n : ℕ}
    {L : Set (Finset (Fin n))} {I : Type u} [LinearOrder I] [Nonempty I]
    {Z W : I → GeometricSystem K n L} {U V : GeometricSystem K n L}
    (incZ : ∀ i j : I, i ≤ j → GeometricArrow K (Z i) (Z j))
    (incW : ∀ i j : I, i ≤ j → GeometricArrow K (W i) (W j))
    (gZ : ∀ k, GeometricArrow K (Z k) U) (gW : ∀ k, GeometricArrow K (W k) V)
    (hgZ : ∀ i j (h : i ≤ j) t x, (gZ j).onVertex t ((incZ i j h).onVertex t x) = (gZ i).onVertex t x)
    (hgW : ∀ i j (h : i ≤ j) t x, (gW j).onVertex t ((incW i j h).onVertex t x) = (gW i).onVertex t x)
    (covZ : ∀ t (y : (U.vertex t).carrier), ∃ k x, (gZ k).onVertex t x = y)
    (covW : ∀ t (y : (V.vertex t).carrier), ∃ k x, (gW k).onVertex t x = y)
    (b : ∀ k, PrescribedBoundaryIso K (Z k) (W k))
    (hb : ∀ i j (h : i ≤ j) (s : Finset (Fin n)) (hs : s ≠ Finset.univ) x,
      (b j).onFace s hs ((incZ i j h).onVertex s x) = (incW i j h).onVertex s ((b i).onFace s hs x)) :
    ∃ B : PrescribedBoundaryIso K U V, ∀ k (s : Finset (Fin n)) (hs : s ≠ Finset.univ) x,
      B.onFace s hs ((gZ k).onVertex s x) = (gW k).onVertex s ((b k).onFace s hs x) := by
  classical
  have hface : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ),
      ∃ E : (U.vertex s).carrier ≃[K.τ] (V.vertex s).carrier,
        ∀ k x, E ((gZ k).onVertex s x) = (gW k).onVertex s ((b k).onFace s hs x) := fun s hs =>
    infra_12_3_tree_limit_face (A := fun k => (Z k).vertex s) (B := fun k => (W k).vertex s)
      (fun i j h => (incZ i j h).onVertex s) (fun i j h => (incW i j h).onVertex s)
      (fun k => (gZ k).onVertex s) (fun k => (gW k).onVertex s)
      (fun i j h x => hgZ i j h s x) (fun i j h x => hgW i j h s x) (covZ s) (covW s)
      (fun k => (b k).onFace s hs) (fun i j h x => hb i j h s hs x)
  choose E hE using hface
  refine ⟨{
    onFace := E
    onFace_strong := fun s hs => strong_of_equiv K (E s hs) (U.inK s)
    comm := ?_ }, fun k s hs x => hE s hs k x⟩
  intro s t hs ht hst
  ext y
  obtain ⟨k, x, rfl⟩ := covZ s y
  have h1 := DFunLike.congr_fun ((gZ k).comm hst) x
  have h2 := DFunLike.congr_fun ((b k).comm s t hs ht hst) x
  have h3 := DFunLike.congr_fun ((gW k).comm hst) ((b k).onFace s hs x)
  simp only [FirstOrder.Language.Embedding.comp_apply] at h1 h2 h3 ⊢
  rw [← h1]
  erw [hE, hE]
  rw [← h3]
  exact congrArg _ h2

end
end AEC
end

/-! ### From infra_12_3_tree_limit_branch -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:172-178
- step: (t2c) the union along a branch η of length ℓ: the branch worlds C_{η↾i} (i < ℓ, indexed by ℓ.ToType) with the coherent inclusions of the stage have a pointed uniform union (the chain-union property; fewer than μ levels since ℓ.card < µ).
- excerpt: aec.tex 4716 "At a limit i ≤ ϵ, take unions along each branch and in the reference chain. The lower-dimensional working scheme has the chain and common-upper-bound properties, and these unions have size µ. The coherent boundary maps have unions which are onto the reference boundary: each previous reference vertex was already the image of the corresponding branch vertex. Thus the invariant persists."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_tree_limit` (the union of compatible isomorphisms on one face `infra_12_3_tree_limit_face`, the union of the boundary maps `infra_12_3_tree_limit_bunion`, the union along each branch `infra_12_3_tree_limit_branch`, the union of the reference chain `infra_12_3_tree_limit_ref`, and the assembly); no hypothesis beyond `infra_12_3_tree_limit`'s own (the general lemmas need only the data they are applied to).
-/

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_limit_branch (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K)
    (SD : StabilizedTypeDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier} (hlim : ChainUnionAt D m L μ)
    {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f) (hℓ : Order.IsSuccLimit ℓ)
    (hcard : ℓ.card < μ) (η : Set.Iio ℓ → Bool) :
    ∃ (U : GeometricSystem K m L) (PU : U.IsPointed D) (_ : U.UniformAt μ)
      (g : ∀ k : ℓ.ToType, GeometricArrow K (T.branchC η k) U),
      (∀ k, (g k).IsPointed (T.branchPC η k) PU) ∧
      (∀ k k' (h : k ≤ k') t x, (g k').onVertex t ((T.branchInc η h).onVertex t x) =
        (g k).onVertex t x) ∧
      ∀ t (y : (U.vertex t).carrier), ∃ k x, (g k).onVertex t x = y := by
  have hℓ0 : (0 : Ordinal.{u}) < ℓ := pos_iff_ne_zero.2 hℓ.ne_bot
  haveI : Nonempty ℓ.ToType := ⟨Ordinal.ToType.mk ⟨0, hℓ0⟩⟩
  have hI : #ℓ.ToType < μ := by rw [Cardinal.mk_toType]; exact hcard
  exact hlim ℓ.ToType hI (T.branchC η) (T.branchPC η)
    (fun k => T.C_uniform _ _ _) (fun i j h => T.branchInc η h)
    (fun i j h => T.incC_pointed _ _ _)
    (fun i j k hij hjk t x => T.incC_comp (limIdx_le hij) (limIdx_le hjk) (limIdx_lt k)
      (branchRestrict (limIdx_lt k).le η) t x)

end
end AEC
end

/-! ### From infra_12_3_tree_limit_ref -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:172-178
- step: (t2d) the union of the reference chain: the reference worlds R_i (i < ℓ, indexed by ℓ.ToType) with the coherent inclusions of the stage have a pointed uniform union (the chain-union property; fewer than μ levels since ℓ.card < µ).
- excerpt: aec.tex 4716 "At a limit i ≤ ϵ, take unions along each branch and in the reference chain. The lower-dimensional working scheme has the chain and common-upper-bound properties, and these unions have size µ. The coherent boundary maps have unions which are onto the reference boundary: each previous reference vertex was already the image of the corresponding branch vertex. Thus the invariant persists."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_tree_limit` (the union of compatible isomorphisms on one face `infra_12_3_tree_limit_face`, the union of the boundary maps `infra_12_3_tree_limit_bunion`, the union along each branch `infra_12_3_tree_limit_branch`, the union of the reference chain `infra_12_3_tree_limit_ref`, and the assembly); no hypothesis beyond `infra_12_3_tree_limit`'s own (the general lemmas need only the data they are applied to).
-/

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_limit_ref (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K)
    (SD : StabilizedTypeDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier} (hlim : ChainUnionAt D m L μ)
    {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f) (hℓ : Order.IsSuccLimit ℓ)
    (hcard : ℓ.card < μ) :
    ∃ (U : GeometricSystem K m L) (PU : U.IsPointed D) (_ : U.UniformAt μ)
      (g : ∀ k : ℓ.ToType, GeometricArrow K (T.refC k) U),
      (∀ k, (g k).IsPointed (T.refPC k) PU) ∧
      (∀ k k' (h : k ≤ k') t x, (g k').onVertex t ((T.refInc h).onVertex t x) =
        (g k).onVertex t x) ∧
      ∀ t (y : (U.vertex t).carrier), ∃ k x, (g k).onVertex t x = y := by
  have hℓ0 : (0 : Ordinal.{u}) < ℓ := pos_iff_ne_zero.2 hℓ.ne_bot
  haveI : Nonempty ℓ.ToType := ⟨Ordinal.ToType.mk ⟨0, hℓ0⟩⟩
  have hI : #ℓ.ToType < μ := by rw [Cardinal.mk_toType]; exact hcard
  exact hlim ℓ.ToType hI T.refC T.refPC
    (fun k => T.R_uniform _ _) (fun i j h => T.refInc h)
    (fun i j h => T.incR_pointed _ _)
    (fun i j k hij hjk t x => T.incR_comp (limIdx_le hij) (limIdx_le hjk) (limIdx_lt k) t x)

end
end AEC
end
