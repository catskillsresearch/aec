module

public import AEC.Section11.Lemma115
public import AEC.Section2.DirectedLimit
public import AEC.Section11.PointBasis

@[expose] public section
/-! ### From infra_11_5_glue_system -/
section
/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), last-axis description, arrow to system: the glued system
- excerpt: aec.tex 4372 "Conversely, extend pieces of X to pieces of Y along such an arrow, give the old pieces labels s and their complements labels s ∪ {k}, and use X and Y as the two layers. The span identities give a system of shape L'."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

namespace Glue115

open Finset

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}

theorem le_self' (X : GeometricSystem K n L) {s : Finset (Fin n)} (h : s ⊆ s)
    (x : (X.vertex s).carrier) : X.le h x = x := by
  rw [show h = Finset.Subset.refl s from rfl, X.le_refl]; rfl

theorem le_le (X : GeometricSystem K n L) {s t u : Finset (Fin n)} (h₁ : s ⊆ t) (h₂ : t ⊆ u)
    (x : (X.vertex s).carrier) : X.le h₂ (X.le h₁ x) = X.le (h₁.trans h₂) x := by
  rw [X.le_trans h₁ h₂]; rfl

theorem comm_apply {X Y : GeometricSystem K n L} (f : GeometricArrow K X Y) {s t : Finset (Fin n)}
    (h : s ⊆ t) (x : (X.vertex s).carrier) : f.onVertex t (X.le h x) = Y.le h (f.onVertex s x) := by
  have := congrArg (fun g => g x) (f.comm h)
  simpa using this

theorem family_transport (X : GeometricSystem K n L)
    (P : ∀ s, s ∈ L → Set (X.vertex s).carrier) {u u' : Finset (Fin n)} (h : u = u')
    (e : u ⊆ u') (hu : u ∈ L) (hu' : u' ∈ L) : X.le e '' P u hu = P u' hu' := by
  subst h
  ext y; simp [le_self']

theorem indep_transport (X : GeometricSystem K n L) {u u' : Finset (Fin n)} (h : u = u')
    (e : u ⊆ u') (S : Set (X.vertex u).carrier) : X.indep u' (X.le e '' S) ↔ X.indep u S := by
  subst h
  have : X.le e '' S = S := by ext y; simp [le_self']
  rw [this]

theorem le_surjective (X : GeometricSystem K n L) {u u' : Finset (Fin n)} (h : u = u')
    (e : u ⊆ u') : Function.Surjective (X.le e) := by
  subst h
  intro y; exact ⟨y, le_self' X e y⟩

theorem PointClosureOf.image_equiv {α β : Type u} (e : α ≃ β) {iA : Set α → Prop}
    {iB : Set β → Prop} (hpres : ∀ S : Set α, iA S ↔ iB (e '' S)) (A : Set α) :
    PointClosureOf iB (e '' A) = e '' PointClosureOf iA A := by
  ext y
  constructor
  · intro hy
    have hpres' : ∀ T : Set β, iB T ↔ iA (e.symm '' T) := by
      intro T; rw [hpres, ← Set.image_comp]; simp
    have := PointClosureOf.image e.symm e.symm.injective hpres' hy
    rw [← Set.image_comp] at this
    simp only [Equiv.symm_comp_self, Set.image_id] at this
    exact ⟨e.symm y, this, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    exact PointClosureOf.image e e.injective hpres hx

/-- A substructure of a model, as a model. -/
abbrev subModel (N : Model K.τ) (S : Language.Substructure K.τ N.carrier) : Model K.τ :=
  ⟨S, inferInstance⟩

/-- A substructure that is the range of a strong embedding is strong (by isomorphism). -/
theorem strong_subtype {M N : Model K.τ} (g : Language.Embedding K.τ M.carrier N.carrier)
    (hg : K.Strong g) (S : Language.Substructure K.τ N.carrier)
    (hS : ∀ y, y ∈ S ↔ ∃ x, g x = y) :
    K.Strong (M := subModel N S) (N := N) S.subtype := by
  let g' : Language.Embedding K.τ M.carrier (subModel N S).carrier :=
    Language.Embedding.codRestrict S g (fun x => (hS _).mpr ⟨x, rfl⟩)
  have hsurj : Function.Surjective g' := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := (hS y).mp hy
    exact ⟨x, rfl⟩
  let e := embeddingEquivOfSurjective g' hsurj
  have hmem : K.Mem (subModel N S) := K.iso_closed ⟨e⟩ (K.strong_mem_dom g hg)
  have heq : S.subtype = g.comp e.symm.toEmbedding := by
    ext y
    have h1 : g' (e.symm y) = y := e.apply_symm_apply y
    calc S.subtype y = (g' (e.symm y) : S).1 := by rw [h1]; rfl
      _ = _ := rfl
  rw [heq]
  exact K.strong_trans _ _ (strong_of_equiv K e.symm hmem) hg


theorem toOld_mem {Q : Set (Finset (Fin n))} (hQ : Q ⊆ L) {t : Finset (Fin (n + 1))}
    (ht : t ∈ extendFamily n L Q) : toOld n t ∈ L := by
  rcases mem_extendFamily.mp ht with ⟨s, hs, rfl⟩ | ⟨s, hq, rfl⟩
  · rw [toOld_castUp]; exact hs
  · rw [toOld_withLast]; exact hQ hq

section construction

variable {Q : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (f : GeometricArrow K X Y)

/-- The carrier of the glued vertex `t` inside `Y_{t ∖ {k}}`: everything when `k ∈ t`, the image
of `X_{t ∖ {k}}` otherwise (the lower layer is `X`, identified with its image in `Y`). -/
def R (t : Finset (Fin (n + 1))) : Language.Substructure K.τ (Y.vertex (toOld n t)).carrier :=
  if Fin.last n ∈ t then ⊤ else (f.onVertex (toOld n t)).toHom.range

theorem mem_R {t : Finset (Fin (n + 1))} {y : (Y.vertex (toOld n t)).carrier} :
    y ∈ R f t ↔ Fin.last n ∈ t ∨ ∃ x, f.onVertex (toOld n t) x = y := by
  unfold R
  split_ifs with h
  · simp [h]
  · simp [h, Language.Hom.mem_range]

/-- The glued vertex. -/
abbrev V (t : Finset (Fin (n + 1))) : Model K.τ := subModel (Y.vertex (toOld n t)) (R f t)

theorem strongR (t : Finset (Fin (n + 1))) :
    K.Strong (M := V f t) (N := Y.vertex (toOld n t)) (R f t).subtype := by
  by_cases hl : Fin.last n ∈ t
  · exact strong_subtype (Language.Embedding.refl K.τ _) (K.strong_refl _ (Y.inK _)) _
      (fun y => by simp [mem_R, hl])
  · exact strong_subtype (f.onVertex _) (f.onVertex_strong _) _ (fun y => by simp [mem_R, hl])

/-- The glued inclusion. -/
noncomputable def le' {s t : Finset (Fin (n + 1))} (h : s ⊆ t) :
    Language.Embedding K.τ (V f s).carrier (V f t).carrier :=
  Language.Embedding.codRestrict (R f t) ((Y.le (toOld_mono h)).comp (R f s).subtype) (by
    intro c
    rcases (mem_R f).mp c.2 with hl | ⟨x, hx⟩
    · exact (mem_R f).mpr (Or.inl (h hl))
    · refine (mem_R f).mpr (Or.inr ⟨X.le (toOld_mono h) x, ?_⟩)
      rw [comm_apply, hx]; rfl)


/-- The glued pieces: `H_s` of `X` at `s`, the complement `C_s` at `s ∪ {k}`. -/
def gPiece (hQ : Q ⊆ L) (C : ∀ s, s ∈ L → Set (Y.vertex s).carrier) (t : Finset (Fin (n + 1)))
    (ht : t ∈ extendFamily n L Q) : Set (V f t).carrier :=
  if Fin.last n ∈ t then Subtype.val ⁻¹' C (toOld n t) (toOld_mem hQ ht)
  else Subtype.val ⁻¹' (f.onVertex (toOld n t) '' X.piece (toOld n t) (toOld_mem hQ ht))

/-- The glued system (aec.tex 4372). -/
noncomputable def glued (hL : Admissible n L) (hQ : Q ⊆ L) (hQu : UpwardClosed L Q)
    (C : ∀ s, s ∈ L → Set (Y.vertex s).carrier) :
    GeometricSystem K (n + 1) (extendFamily n L Q) where
  admissible := Admissible.step hL hQ hQu
  level := X.level
  vertex := V f
  inK t := K.strong_mem_dom _ (strongR f t)
  le := le' f
  le_strong {s t} h := K.coherence (M₂ := Y.vertex (toOld n t)) (le' f h)
    ((Y.le (toOld_mono h)).comp (R f s).subtype) (R f t).subtype
    (K.strong_trans _ _ (strongR f s) (Y.le_strong _)) (strongR f t)
    (Language.Embedding.ext fun c => rfl)
  le_refl s := Language.Embedding.ext fun c => Subtype.ext (le_self' Y _ _)
  le_trans h₁ h₂ := Language.Embedding.ext fun c => Subtype.ext (le_le Y _ _ _).symm
  indep t S := Y.indep (toOld n t) (Subtype.val '' S)
  inP t := PointClosureOf (fun S => Y.indep (toOld n t) (Subtype.val '' S))
    {y | ∃ s, ∃ hs : s ∈ extendFamily n L Q, ∃ hst : s ⊆ t, ∃ z,
      z ∈ gPiece f hQ C s hs ∧ le' f hst z = y}
  piece := gPiece f hQ C
  pieceRank t ht := #(gPiece f hQ C t ht)
  piece_card _ _ := rfl
  span _ := rfl

theorem glued_inP (hL : Admissible n L) (hQ : Q ⊆ L) (hQu : UpwardClosed L Q)
    (C : ∀ s, s ∈ L → Set (Y.vertex s).carrier) (t : Finset (Fin (n + 1))) :
    (glued f hL hQ hQu C).inP t =
      PointClosureOf (α := (V f t).carrier) (fun S => Y.indep (toOld n t) (Subtype.val '' S))
      {y : (V f t).carrier | ∃ s, ∃ hs : s ∈ extendFamily n L Q, ∃ hst : s ⊆ t, ∃ z,
        z ∈ gPiece f hQ C s hs ∧ le' f hst z = y} := rfl

/-- The lower identification `X_s ≅ Z_s`. -/
noncomputable def a0 (s : Finset (Fin n)) :
    Language.Embedding K.τ (X.vertex s).carrier (V f (castUp n s)).carrier :=
  Language.Embedding.codRestrict _
    ((Y.le (le_of_eq (toOld_castUp s).symm)).comp (f.onVertex s)) (fun x =>
      (mem_R f).mpr (Or.inr ⟨X.le (le_of_eq (toOld_castUp s).symm) x, comm_apply f _ x⟩))

theorem a0_surj (s : Finset (Fin n)) : Function.Surjective (a0 f s) := by
  rintro ⟨y, hy⟩
  rcases (mem_R f).mp hy with hl | ⟨x', rfl⟩
  · exact absurd hl (last_not_mem_castUp n s)
  · refine ⟨X.le (le_of_eq (toOld_castUp s)) x', Subtype.ext ?_⟩
    show Y.le _ (f.onVertex s (X.le _ x')) = _
    rw [comm_apply, le_le, le_self']

/-- The upper identification `Y_s ≅ Z_{s ∪ {k}}`. -/
noncomputable def b0 (s : Finset (Fin n)) :
    Language.Embedding K.τ (Y.vertex s).carrier (V f (withLast n s)).carrier :=
  Language.Embedding.codRestrict _ (Y.le (le_of_eq (toOld_withLast s).symm)) (fun y =>
      (mem_R f).mpr (Or.inl (last_mem_withLast n s)))

theorem b0_surj (s : Finset (Fin n)) : Function.Surjective (b0 f s) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx⟩ := le_surjective Y (toOld_withLast s).symm (le_of_eq (toOld_withLast s).symm) y
  exact ⟨x, Subtype.ext hx⟩

end construction


section facts

variable {Q : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (f : GeometricArrow K X Y)
  (hL : Admissible n L) (hQ : Q ⊆ L) (hQu : UpwardClosed L Q)
  (C : ∀ s, s ∈ L → Set (Y.vertex s).carrier)

theorem piece_castUp {s : Finset (Fin n)} (hs : s ∈ L) :
    a0 f s '' X.piece s hs = gPiece f hQ C (castUp n s) (castUp_mem_extendFamily hs) := by
  have ht := family_transport X (fun s hs => X.piece s hs) (toOld_castUp s).symm
    (le_of_eq (toOld_castUp s).symm) hs (toOld_mem hQ (castUp_mem_extendFamily (Q := Q) hs))
  ext ⟨y, hy⟩
  unfold gPiece
  simp only [last_not_mem_castUp n s, ↓reduceIte, Set.mem_preimage]
  rw [← ht]
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨X.le _ x, ⟨x, hx, rfl⟩, ?_⟩
    rw [comm_apply]; exact congrArg Subtype.val hxy
  · rintro ⟨_, ⟨x, hx, rfl⟩, hxy⟩
    refine ⟨x, hx, Subtype.ext ?_⟩
    show Y.le _ (f.onVertex s x) = y
    rw [← comm_apply]; exact hxy

theorem complement_withLast (hCn : ∀ s (hs : s ∈ L), s ∉ Q → C s hs = ∅)
    {s : Finset (Fin n)} (hs : s ∈ L) :
    b0 f s '' C s hs = (glued f hL hQ hQu C).upperComplement s hs := by
  by_cases hq : s ∈ Q
  · have ht := family_transport Y C (toOld_withLast s).symm (le_of_eq (toOld_withLast s).symm) hs
      (toOld_mem hQ (withLast_mem_extendFamily (L := L) hq))
    ext y
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨hq, ?_⟩
      show b0 f s c ∈ gPiece f hQ C _ (withLast_mem_extendFamily hq)
      unfold gPiece
      simp only [last_mem_withLast n s, ↓reduceIte]
      rw [Set.mem_preimage, ← ht]; exact ⟨c, hc, rfl⟩
    · rintro ⟨_, hy⟩
      change y ∈ gPiece f hQ C _ (withLast_mem_extendFamily hq) at hy
      unfold gPiece at hy
      simp only [last_mem_withLast n s, ↓reduceIte] at hy
      rw [Set.mem_preimage, ← ht] at hy
      obtain ⟨c, hc, hcy⟩ := hy
      exact ⟨c, hc, Subtype.ext hcy⟩
  · ext y
    simp only [hCn s hs hq, Set.image_empty, GeometricSystem.upperComplement,
      Set.mem_empty_iff_false, false_iff]
    rintro ⟨h, -⟩; exact hq h

theorem indep_castUp (s : Finset (Fin n)) (S : Set (X.vertex s).carrier) :
    (glued f hL hQ hQu C).indep (castUp n s) (a0 f s '' S) ↔ X.indep s S := by
  show Y.indep _ (Subtype.val '' (a0 f s '' S)) ↔ _
  rw [Set.image_image,
    show (fun x => (a0 f s x).1) = (fun x => Y.le (le_of_eq (toOld_castUp s).symm)
      (f.onVertex s x)) from rfl, ← Set.image_image (Y.le _),
    indep_transport Y (toOld_castUp s).symm, ← f.indep_image]

theorem indep_withLast (s : Finset (Fin n)) (S : Set (Y.vertex s).carrier) :
    (glued f hL hQ hQu C).indep (withLast n s) (b0 f s '' S) ↔ Y.indep s S := by
  show Y.indep _ (Subtype.val '' (b0 f s '' S)) ↔ _
  rw [Set.image_image,
    show (fun x => (b0 f s x).1) = Y.le (le_of_eq (toOld_withLast s).symm) from rfl,
    indep_transport Y (toOld_withLast s).symm]

theorem lower_castUp (s : Finset (Fin n)) :
    {y | ∃ u, ∃ hu : u ∈ extendFamily n L Q, ∃ hut : u ⊆ castUp n s, ∃ z,
      z ∈ gPiece f hQ C u hu ∧ le' f hut z = y} = a0 f s '' X.lower s := by
  ext y
  constructor
  · rintro ⟨u, hu, hut, z, hz, rfl⟩
    have hl : Fin.last n ∉ u := fun h => last_not_mem_castUp n s (hut h)
    unfold gPiece at hz
    simp only [hl, ↓reduceIte] at hz
    obtain ⟨p, hp, hpz⟩ := hz
    have hus : toOld n u ⊆ s := (toOld_mono hut).trans (le_of_eq (toOld_castUp s))
    refine ⟨X.le hus p, ⟨toOld n u, toOld_mem hQ hu, hus, p, hp, rfl⟩, Subtype.ext ?_⟩
    show Y.le _ (f.onVertex s (X.le hus p)) = Y.le _ z.1
    rw [← hpz, comm_apply, le_le]
  · rintro ⟨x, ⟨u', hu', hus, p, hp, rfl⟩, rfl⟩
    refine ⟨castUp n u', castUp_mem_extendFamily hu', castUp_mono hus, a0 f u' p, ?_, ?_⟩
    · rw [← piece_castUp f hQ C hu']; exact ⟨p, hp, rfl⟩
    · apply Subtype.ext
      show Y.le _ (Y.le _ (f.onVertex u' p)) = Y.le _ (f.onVertex s (X.le hus p))
      rw [comm_apply, le_le, le_le]

include hL hQu in
theorem lower_withLast (hC : IsPieceExtension f C)
    (hCn : ∀ s (hs : s ∈ L), s ∉ Q → C s hs = ∅) (s : Finset (Fin n)) :
    {y | ∃ u, ∃ hu : u ∈ extendFamily n L Q, ∃ hut : u ⊆ withLast n s, ∃ z,
      z ∈ gPiece f hQ C u hu ∧ le' f hut z = y} = b0 f s '' Y.lower s := by
  ext y
  constructor
  · rintro ⟨u, hu, hut, z, hz, rfl⟩
    have hus : toOld n u ⊆ s := (toOld_mono hut).trans (le_of_eq (toOld_withLast s))
    have hq : z.1 ∈ Y.piece (toOld n u) (toOld_mem hQ hu) := by
      unfold gPiece at hz
      split_ifs at hz with hl
      · rw [← (hC _ _).2]; exact Or.inr hz
      · exact f.extends_piece _ _ hz
    refine ⟨Y.le hus z.1, ⟨toOld n u, toOld_mem hQ hu, hus, z.1, hq, rfl⟩, Subtype.ext ?_⟩
    show Y.le _ (Y.le hus z.1) = Y.le _ z.1
    rw [le_le]
  · rintro ⟨x, ⟨u', hu', hus, q, hq, rfl⟩, rfl⟩
    rw [← (hC u' hu').2] at hq
    rcases hq with ⟨p, hp, rfl⟩ | hq
    · refine ⟨castUp n u', castUp_mem_extendFamily hu', castUp_subset_withLast_iff.mpr hus,
        a0 f u' p, ?_, ?_⟩
      · rw [← piece_castUp f hQ C hu']; exact ⟨p, hp, rfl⟩
      · apply Subtype.ext
        show Y.le _ (Y.le _ (f.onVertex u' p)) = Y.le _ (Y.le hus (f.onVertex u' p))
        rw [le_le, le_le]
    · have hQ' : u' ∈ Q := by
        by_contra h
        rw [hCn u' hu' h] at hq; exact hq
      have hmem : b0 f u' q ∈ (glued f hL hQ hQu C).upperComplement u' hu' := by
        rw [← complement_withLast f hL hQ hQu C hCn hu']; exact ⟨q, hq, rfl⟩
      obtain ⟨_, hmem⟩ := hmem
      refine ⟨withLast n u', withLast_mem_extendFamily hQ', withLast_mono hus, b0 f u' q,
        hmem, ?_⟩
      apply Subtype.ext
      show Y.le _ (Y.le _ q) = Y.le _ (Y.le hus q)
      rw [le_le, le_le]

end facts

end Glue115

open Glue115 in
/-- The glued system of shape `L'`: lower layer `X`, upper layer `Y`, old pieces at the labels `s`,
complements at the labels `s ∪ {k}`; its vertices are identified with those of `X` and `Y`
compatibly with inclusions, the arrow, independence, point sets and pieces, and it is uniform
at `µ` (aec.tex 4372). -/
theorem infra_11_5_glue_system (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (μ : Cardinal.{u})
    (Q : Set (Finset (Fin n))) (hQ : Q ⊆ L) (hQu : UpwardClosed L Q)
    (X Y : GeometricSystem K n L) (hX : X.UniformAt μ) (hY : Y.UniformAt μ)
    (f : GeometricArrow K X Y) (C : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hC : IsPieceExtension f C) (hCQ : ∀ s (hs : s ∈ L), s ∈ Q → #(C s hs) = μ)
    (hCn : ∀ s (hs : s ∈ L), s ∉ Q → C s hs = ∅) :
    ∃ (Z : GeometricSystem K (n + 1) (extendFamily n L Q))
      (a : ∀ s, (X.vertex s).carrier ≃[K.τ] (Z.vertex (castUp n s)).carrier)
      (b : ∀ s, (Y.vertex s).carrier ≃[K.τ] (Z.vertex (withLast n s)).carrier),
      Z.UniformAt μ ∧
      (∀ {s t} (h : s ⊆ t) x, a t (X.le h x) = Z.le (castUp_mono h) (a s x)) ∧
      (∀ {s t} (h : s ⊆ t) y, b t (Y.le h y) = Z.le (withLast_mono h) (b s y)) ∧
      (∀ s x, b s (f.onVertex s x) = Z.layerMap hL hQ s (a s x)) ∧
      (∀ s (S : Set (X.vertex s).carrier), Z.indep (castUp n s) (a s '' S) ↔ X.indep s S) ∧
      (∀ s (S : Set (Y.vertex s).carrier), Z.indep (withLast n s) (b s '' S) ↔ Y.indep s S) ∧
      (∀ s, Z.inP (castUp n s) = a s '' X.inP s) ∧
      (∀ s, Z.inP (withLast n s) = b s '' Y.inP s) ∧
      (∀ s (hs : s ∈ L), a s '' X.piece s hs =
        Z.piece (castUp n s) (castUp_mem_extendFamily hs)) ∧
      (∀ s (hs : s ∈ L), b s '' C s hs = Z.upperComplement s hs) := by
  -- aec.tex 4372: the lower layer is `X` (realized as its image in `Y`), the upper layer is `Y`,
  -- the old pieces keep the labels `s` and the complements `C_s` get the labels `s ∪ {k}`.
  let Z := glued f hL hQ hQu C
  let ea : ∀ s, (X.vertex s).carrier ≃ (Z.vertex (castUp n s)).carrier := fun s =>
    Equiv.ofBijective (a0 f s) ⟨(a0 f s).injective, a0_surj f s⟩
  let eb : ∀ s, (Y.vertex s).carrier ≃ (Z.vertex (withLast n s)).carrier := fun s =>
    Equiv.ofBijective (b0 f s) ⟨(b0 f s).injective, b0_surj f s⟩
  refine ⟨Z, fun s => embeddingEquivOfSurjective (a0 f s) (a0_surj f s),
    fun s => embeddingEquivOfSurjective (b0 f s) (b0_surj f s), ⟨hX.1, ?_⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro t ht
    show #(gPiece f hQ C t ht) = μ
    rcases mem_extendFamily.mp ht with ⟨s, hs, rfl⟩ | ⟨s, hq, rfl⟩
    · rw [← piece_castUp f hQ C hs, Cardinal.mk_image_eq (a0 f s).injective, X.piece_card]
      exact hX.2 s hs
    · have h := complement_withLast f hL hQ hQu C hCn (hQ hq)
      have : gPiece f hQ C (withLast n s) ht = b0 f s '' C s (hQ hq) := by
        rw [h]; ext y; exact ⟨fun hy => ⟨hq, hy⟩, fun ⟨_, hy⟩ => hy⟩
      rw [this, Cardinal.mk_image_eq (b0 f s).injective]
      exact hCQ s (hQ hq) hq
  · intro s t h x
    apply Subtype.ext
    show Y.le _ (f.onVertex t (X.le h x)) = Y.le _ (Y.le _ (f.onVertex s x))
    rw [comm_apply, le_le, le_le]
  · intro s t h y
    apply Subtype.ext
    show Y.le _ (Y.le h y) = Y.le _ (Y.le _ y)
    rw [le_le, le_le]
  · intro s x
    apply Subtype.ext
    show Y.le _ (f.onVertex s x) = Y.le _ (Y.le _ (f.onVertex s x))
    rw [le_le]
  · exact fun s S => indep_castUp f hL hQ hQu C s S
  · exact fun s S => indep_withLast f hL hQ hQu C s S
  · intro s
    change Z.inP (castUp n s) = ea s '' X.inP s
    rw [glued_inP, lower_castUp f hQ C s, X.span_lower]
    exact PointClosureOf.image_equiv (ea s)
      (fun S => (indep_castUp f hL hQ hQu C s S).symm) _
  · intro s
    change Z.inP (withLast n s) = eb s '' Y.inP s
    rw [glued_inP, lower_withLast f hL hQ hQu C hC hCn s, Y.span_lower]
    exact PointClosureOf.image_equiv (eb s)
      (fun S => (indep_withLast f hL hQ hQu C s S).symm) _
  · exact fun s hs => piece_castUp f hQ C hs
  · exact fun s hs => complement_withLast f hL hQ hQu C hCn hs

end
end AEC
end

/-! ### From infra_11_5_maps -/
section
/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), last-axis description on maps
- excerpt: aec.tex 4480 "This produces the desired isomorphism of the two-layer systems by Lemma 11.5."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal Finset

theorem infra_11_5_label_cases {n : ℕ} (t : Finset (Fin (n + 1))) :
    (Fin.last n ∉ t ∧ castUp n (toOld n t) = t) ∨ (Fin.last n ∈ t ∧ withLast n (toOld n t) = t) := by
  by_cases hl : Fin.last n ∈ t
  · refine Or.inr ⟨hl, ?_⟩
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [last_mem_withLast, hl]
    · simp [withLast, mem_toOld, Fin.castSucc_ne_last]
  · refine Or.inl ⟨hl, ?_⟩
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [last_not_mem_castUp, hl]
    · simp [castUp, mem_toOld]

theorem infra_11_5_label_rep {n : ℕ} (t : Finset (Fin (n + 1))) :
    (∃ a, t = castUp n a) ∨ ∃ a, t = withLast n a := by
  rcases infra_11_5_label_cases t with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl ⟨_, h.symm⟩
  · exact Or.inr ⟨_, h.symm⟩

section maps

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L Q : Set (Finset (Fin n))}
  {hL : Admissible n L} {hQ : Q ⊆ L} {Z Z' : GeometricSystem K (n + 1) (extendFamily n L Q)}

/-- The glued vertex map. -/
def infra_11_5_glueMap (φ : GeometricArrow K (Z.lowerLayer hL) (Z'.lowerLayer hL))
    (g : GeometricArrow K (Z.upperLayer hL hQ) (Z'.upperLayer hL hQ)) (t : Finset (Fin (n + 1))) :
    Language.Embedding K.τ (Z.vertex t).carrier (Z'.vertex t).carrier :=
  if hl : Fin.last n ∈ t then
    have h : withLast n (toOld n t) = t := by
      rcases infra_11_5_label_cases t with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd hl h1
      · exact h2
    (Z'.le h.subset).comp ((g.onVertex (toOld n t)).comp (Z.le h.symm.subset))
  else
    have h : castUp n (toOld n t) = t := by
      rcases infra_11_5_label_cases t with ⟨-, h1⟩ | ⟨h2, -⟩
      · exact h1
      · exact absurd h2 hl
    (Z'.le h.subset).comp ((φ.onVertex (toOld n t)).comp (Z.le h.symm.subset))

theorem infra_11_5_glueMap_castUp (φ : GeometricArrow K (Z.lowerLayer hL) (Z'.lowerLayer hL))
    (g : GeometricArrow K (Z.upperLayer hL hQ) (Z'.upperLayer hL hQ)) (s : Finset (Fin n)) :
    infra_11_5_glueMap φ g (castUp n s) = φ.onVertex s := by
  unfold infra_11_5_glueMap
  split_ifs with hl
  · exact absurd hl (last_not_mem_castUp n s)
  have key : ∀ s' (e : s' = s) (h1 : castUp n s ⊆ castUp n s') (h2 : castUp n s' ⊆ castUp n s),
      (Z'.le h2).comp ((φ.onVertex s').comp (Z.le h1)) = φ.onVertex s := by
    intro s' e h1 h2
    subst e
    have a : Z.le h1 = Language.Embedding.refl K.τ _ := Z.le_refl _
    have b : Z'.le h2 = Language.Embedding.refl K.τ _ := Z'.le_refl _
    rw [a, b]; ext x; rfl
  exact key _ (toOld_castUp s) _ _

theorem infra_11_5_glueMap_withLast (φ : GeometricArrow K (Z.lowerLayer hL) (Z'.lowerLayer hL))
    (g : GeometricArrow K (Z.upperLayer hL hQ) (Z'.upperLayer hL hQ)) (s : Finset (Fin n)) :
    infra_11_5_glueMap φ g (withLast n s) = g.onVertex s := by
  unfold infra_11_5_glueMap
  split_ifs with hl
  swap
  · exact absurd (last_mem_withLast n s) hl
  have key : ∀ s' (e : s' = s) (h1 : withLast n s ⊆ withLast n s')
      (h2 : withLast n s' ⊆ withLast n s),
      (Z'.le h2).comp ((g.onVertex s').comp (Z.le h1)) = g.onVertex s := by
    intro s' e h1 h2
    subst e
    have a : Z.le h1 = Language.Embedding.refl K.τ _ := Z.le_refl _
    have b : Z'.le h2 = Language.Embedding.refl K.τ _ := Z'.le_refl _
    rw [a, b]; ext x; rfl
  exact key _ (toOld_withLast s) _ _

end maps

theorem infra_11_5_maps (K : AbstractElementaryClass.{u}) {n : ℕ} {L Q : Set (Finset (Fin n))}
    (hL : Admissible n L) (hQ : Q ⊆ L) : Lemma115Maps (K := K) hL hQ := by
  intro Z Z' φ g hcomm hC
  have hc := infra_11_5_glueMap_castUp (hL := hL) (hQ := hQ) φ g
  have hw := infra_11_5_glueMap_withLast (hL := hL) (hQ := hQ) φ g
  refine ⟨{
    onVertex := infra_11_5_glueMap φ g
    onVertex_strong := ?_
    comm := ?_
    extends_piece := ?_
    indep_image := ?_ }, hc, hw⟩
  · intro t
    rcases infra_11_5_label_rep t with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [hc]; exact φ.onVertex_strong a
    · rw [hw]; exact g.onVertex_strong a
  · intro u v huv
    rcases infra_11_5_label_rep u with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases infra_11_5_label_rep v with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [hc, hc]
      exact φ.comm (castUp_subset_castUp_iff.mp huv)
    · have hab := castUp_subset_withLast_iff.mp huv
      rw [hc, hw]
      ext x
      have c := castUp_subset_withLast (n := n) a
      have w := withLast_mono (n := n) hab
      have e1 : Z.le huv x = Z.le w (Z.le c x) :=
        DFunLike.congr_fun (Z.le_trans c w) x
      have e2 : Z'.le huv (φ.onVertex a x) = Z'.le w (Z'.le c (φ.onVertex a x)) :=
        DFunLike.congr_fun (Z'.le_trans c w) _
      have gc : g.onVertex b (Z.le w (Z.le c x)) = Z'.le w (g.onVertex a (Z.le c x)) :=
        DFunLike.congr_fun (g.comm hab) _
      have hca : g.onVertex a (Z.le c x) = Z'.le c (φ.onVertex a x) :=
        DFunLike.congr_fun (hcomm a) x
      show g.onVertex b (Z.le huv x) = Z'.le huv (φ.onVertex a x)
      rw [e1, e2, gc, hca]
    · exact absurd huv (withLast_not_subset_castUp a b)
    · rw [hw, hw]
      exact g.comm (withLast_subset_withLast_iff.mp huv)
  · intro t ht
    rcases infra_11_5_label_rep t with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [hc]
      have ha : a ∈ L := by
        rcases mem_extendFamily.mp ht with ⟨b, hb, e⟩ | ⟨b, hb, e⟩
        · rw [← toOld_castUp a, e, toOld_castUp]; exact hb
        · exact absurd (e ▸ last_mem_withLast n b) (last_not_mem_castUp n a)
      exact φ.extends_piece a ha
    · rw [hw]
      have hq : a ∈ Q := by
        rcases mem_extendFamily.mp ht with ⟨b, hb, e⟩ | ⟨b, hb, e⟩
        · exact absurd (e ▸ last_mem_withLast n a) (last_not_mem_castUp n b)
        · rw [← toOld_withLast a, e, toOld_withLast]; exact hb
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hq', hz'⟩ := hC a (hQ hq) ⟨z, ⟨hq, hz⟩, rfl⟩
      exact hz'
  · intro t S
    rcases infra_11_5_label_rep t with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [hc]; exact φ.indep_image a S
    · rw [hw]; exact g.indep_image a S

end
end AEC
end

/-! ### From infra_11_5_split -/
section
/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), last-axis description, system to arrow
- excerpt: aec.tex 4364 "splitting off the last axis identifies a system of shape L' with an arrow X → Y in G_L such that the complementary piece at s has size µ for s ∈ Q and is empty for s ∉ Q"; 4372 "put X_s = Z_s and Y_s = Z_{s∪{k}}. A partition for Y is obtained by combining H_s with H_{s∪{k}} when s ∈ Q, and using H_s alone otherwise."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_5_le_le {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    (Z : GeometricSystem K n L) {a b c : Finset (Fin n)} (h1 : a ⊆ b) (h2 : b ⊆ c) (h3 : a ⊆ c)
    (x : (Z.vertex a).carrier) : Z.le h2 (Z.le h1 x) = Z.le h3 x :=
  (DFunLike.congr_fun (Z.le_trans h1 h2) x).symm

theorem infra_11_5_image_le {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (Z : GeometricSystem K n L) {a b c : Finset (Fin n)} (h1 : a ⊆ b)
    (h2 : b ⊆ c) (h3 : a ⊆ c) (A : Set (Z.vertex a).carrier) :
    Z.le h2 '' (Z.le h1 '' A) = Z.le h3 '' A := by
  rw [Set.image_image]
  exact Set.image_congr (fun x _ => infra_11_5_le_le Z h1 h2 h3 x)

/-- Independence transfers along the inclusions of a pointed system above `λ₀` (Theorem 10.5). -/
theorem infra_11_5_indep_le (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {Z : GeometricSystem K n L} (PZ : Z.IsPointed D)
    (hcard : ∀ t, D.lam0 ≤ Model.card (Z.vertex t)) {t u : Finset (Fin n)} (h : t ⊆ u)
    (S : Set (Z.vertex t).carrier) : Z.indep t S ↔ Z.indep u (Z.le h '' S) := by
  rw [PZ.indep_eq, PZ.indep_eq]
  exact pointIndep_map_iff K D hD _ _ _ _ (Z.le h) (Z.inK t) (Z.inK u) (PZ.copy_strong t)
    (Z.le_strong h) (PZ.copy_comm h) (hcard t) hls0 S

/-- A pointed system uniform at `μ ≥ λ₀` has all vertices of size at least `λ₀`. -/
theorem infra_11_5_card_vertex {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K} {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) {Z : GeometricSystem K n L} {μ : Cardinal.{u}}
    (hZ : Z.UniformAt μ) (hμ : D.lam0 ≤ μ) (t : Finset (Fin n)) :
    D.lam0 ≤ Model.card (Z.vertex t) := by
  have h1 : #(Z.piece ∅ hL.empty_mem) = μ := by rw [Z.piece_card]; exact hZ.2 _ _
  have h2 : #(Z.piece ∅ hL.empty_mem) ≤ Model.card (Z.vertex ∅) := Cardinal.mk_set_le _
  have h3 : Model.card (Z.vertex ∅) ≤ Model.card (Z.vertex t) :=
    Cardinal.mk_le_of_injective (Z.le (Finset.empty_subset t)).injective
  exact hμ.trans (h1 ▸ h2 |>.trans h3)

theorem infra_11_5_split (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ → ∀ (Q : Set (Finset (Fin n))) (hQ : Q ⊆ L),
      UpwardClosed L Q → Lemma115Split D hL hQ μ := by
  classical
  refine ⟨D.lam0 ⊔ ℵ₀, fun μ hμ Q hQ hup Z PZ hZ => ?_⟩
  have hμ0 : D.lam0 ≤ μ := le_sup_left.trans hμ
  have hμω : ℵ₀ ≤ μ := le_sup_right.trans hμ
  have hcard : ∀ t, D.lam0 ≤ Model.card (Z.vertex t) :=
    infra_11_5_card_vertex Z.admissible hZ hμ0
  have tr : ∀ {t u : Finset (Fin (n + 1))} (h : t ⊆ u) (S : Set (Z.vertex t).carrier),
      Z.indep t S ↔ Z.indep u (Z.le h '' S) := fun h S =>
    infra_11_5_indep_le K D hD hls0 PZ hcard h S
  have LL : ∀ {a b c : Finset (Fin (n + 1))} (h1 : a ⊆ b) (h2 : b ⊆ c) (h3 : a ⊆ c)
      (x : (Z.vertex a).carrier), Z.le h2 (Z.le h1 x) = Z.le h3 x := fun h1 h2 h3 x =>
    infra_11_5_le_le Z h1 h2 h3 x
  have hcu : ∀ {s t : Finset (Fin n)}, s ≠ t → castUp n s ≠ castUp n t := fun hst e =>
    hst (by simpa [toOld_castUp] using congrArg (toOld n) e)
  have hwl : ∀ {s t : Finset (Fin n)}, s ≠ t → withLast n s ≠ withLast n t := fun hst e =>
    hst (by simpa [toOld_withLast] using congrArg (toOld n) e)
  have hcw : ∀ s t : Finset (Fin n), castUp n s ≠ withLast n t := fun s t e =>
    last_not_mem_castUp n s (e ▸ last_mem_withLast n t)
  -- Pieces of `Z` in the top, as one set.
  set PS : Set (Z.vertex Finset.univ).carrier :=
    {y | ∃ s, ∃ hs : s ∈ extendFamily n L Q, ∃ z, z ∈ Z.piece s hs ∧
      Z.le (Finset.subset_univ s) z = y} with hPS
  have hlowU : castUp n (Finset.univ : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hupU : withLast n (Finset.univ : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  -- The lower layer is pointed.
  let PX : (Z.lowerLayer hL).IsPointed D :=
    { copy := fun t => PZ.copy (castUp n t)
      copy_strong := fun t => PZ.copy_strong _
      copy_delta := fun t => PZ.copy_delta _
      root_diagram := PZ.diagram _
      copy_comm := fun h => PZ.copy_comm _
      inP_eq := fun t => PZ.inP_eq _
      indep_eq := fun t S => PZ.indep_eq _ S
      piece_disjoint := by
        intro s hs t ht hst
        show Disjoint (Z.le (castUp_mono (Finset.subset_univ s)) ''
            Z.piece (castUp n s) (castUp_mem_extendFamily hs))
          (Z.le (castUp_mono (Finset.subset_univ t)) ''
            Z.piece (castUp n t) (castUp_mem_extendFamily ht))
        refine Disjoint.of_image (f := Z.le hlowU) ?_
        rw [infra_11_5_image_le Z _ _ (Finset.subset_univ _),
          infra_11_5_image_le Z _ _ (Finset.subset_univ _)]
        exact PZ.piece_disjoint _ _ _ _ (hcu hst)
      piece_indep := by
        intro F hF hsub
        refine (PZ.indep_eq _ F).mp ((tr hlowU F).mpr ?_)
        refine (PZ.indep_eq _ _).mpr (PZ.piece_indep _ (hF.image _) ?_)
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨s, hs, z, hz, rfl⟩ := hsub hx
        exact ⟨castUp n s, castUp_mem_extendFamily hs, z, hz, (LL _ _ _ z).symm⟩ }
  -- The upper layer is pointed.
  have hupper_mem : ∀ s (hs : s ∈ L) (y : (Z.vertex (withLast n s)).carrier),
      y ∈ Z.upperPiece s hs →
      (∃ z, z ∈ Z.piece (castUp n s) (castUp_mem_extendFamily hs) ∧
        Z.le (Finset.subset_univ _) z = Z.le (Finset.subset_univ _) y) ∨
      (∃ hq : s ∈ Q, y ∈ Z.piece (withLast n s) (withLast_mem_extendFamily hq)) := by
    rintro s hs y (⟨z, hz, rfl⟩ | ⟨hq, hy⟩)
    · exact Or.inl ⟨z, hz, (LL _ _ _ z).symm⟩
    · exact Or.inr ⟨hq, hy⟩
  let PY : (Z.upperLayer hL hQ).IsPointed D :=
    { copy := fun t => PZ.copy (withLast n t)
      copy_strong := fun t => PZ.copy_strong _
      copy_delta := fun t => PZ.copy_delta _
      root_diagram := PZ.diagram _
      copy_comm := fun h => PZ.copy_comm _
      inP_eq := fun t => PZ.inP_eq _
      indep_eq := fun t S => PZ.indep_eq _ S
      piece_disjoint := by
        intro s hs t ht hst
        show Disjoint (Z.le (withLast_mono (Finset.subset_univ s)) '' Z.upperPiece s hs)
          (Z.le (withLast_mono (Finset.subset_univ t)) '' Z.upperPiece t ht)
        refine Disjoint.of_image (f := Z.le hupU) ?_
        rw [Set.image_image, Set.image_image]
        rw [Set.disjoint_left]
        rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', hyy0⟩
        have hyy : Z.le (Finset.subset_univ _) y' = Z.le (Finset.subset_univ _) y :=
          (LL _ hupU _ y').symm.trans (hyy0.trans (LL _ hupU _ y))
        rcases hupper_mem s hs y hy with ⟨z, hz, ez⟩ | ⟨hq, hz⟩ <;>
          rcases hupper_mem t ht y' hy' with ⟨z', hz', ez'⟩ | ⟨hq', hz'⟩
        · exact Set.disjoint_left.mp (PZ.piece_disjoint _ _ _ _ (hcu hst)) ⟨z, hz, ez⟩
            ⟨z', hz', ez'.trans hyy⟩
        · exact Set.disjoint_left.mp (PZ.piece_disjoint _ _ _ _ (hcw s t)) ⟨z, hz, ez⟩
            ⟨y', hz', hyy⟩
        · exact Set.disjoint_left.mp (PZ.piece_disjoint _ _ _ _ (hcw t s).symm) ⟨y, hz, rfl⟩
            ⟨z', hz', ez'.trans hyy⟩
        · exact Set.disjoint_left.mp (PZ.piece_disjoint _ _ _ _ (hwl hst)) ⟨y, hz, rfl⟩
            ⟨y', hz', hyy⟩
      piece_indep := by
        intro F hF hsub
        refine (PZ.indep_eq _ F).mp ((tr hupU F).mpr ?_)
        refine (PZ.indep_eq _ _).mpr (PZ.piece_indep _ (hF.image _) ?_)
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨s, hs, y, hy, rfl⟩ := hsub hx
        show ∃ u, ∃ hu : u ∈ extendFamily n L Q, ∃ z, z ∈ Z.piece u hu ∧
          Z.le (Finset.subset_univ u) z = Z.le hupU (Z.le (withLast_mono (Finset.subset_univ s)) y)
        rcases hupper_mem s hs y hy with ⟨z, hz, ez⟩ | ⟨hq, hz⟩
        · exact ⟨castUp n s, castUp_mem_extendFamily hs, z, hz, ez.trans (LL _ _ _ y).symm⟩
        · exact ⟨withLast n s, withLast_mem_extendFamily hq, y, hz, (LL _ _ _ y).symm⟩ }
  -- Sizes.
  have hpc : ∀ u (hu : u ∈ extendFamily n L Q), #(Z.piece u hu) = μ := fun u hu => by
    rw [Z.piece_card]; exact hZ.2 _ _
  have hcomp_eq : ∀ s (hs : s ∈ L) (hq : s ∈ Q),
      Z.upperComplement s hs = Z.piece (withLast n s) (withLast_mem_extendFamily (L := L) hq) := by
    intro s hs hq
    ext y; exact ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨hq, hy⟩⟩
  have hcomp_empty : ∀ s (hs : s ∈ L), s ∉ Q → Z.upperComplement s hs = ∅ := by
    intro s hs hq
    ext y; exact ⟨fun ⟨h, _⟩ => absurd h hq, fun h => h.elim⟩
  have hcompl_le : ∀ s (hs : s ∈ L), #(Z.upperComplement s hs) ≤ μ := by
    intro s hs
    by_cases hq : s ∈ Q
    · rw [hcomp_eq s hs hq, hpc]
    · rw [hcomp_empty s hs hq]; simp
  have hold : ∀ s (hs : s ∈ L),
      #(Z.le (castUp_subset_withLast s) '' Z.piece (castUp n s) (castUp_mem_extendFamily hs)) = μ :=
    fun s hs => by
      rw [Cardinal.mk_image_eq (Z.le _).injective, hpc]
  refine ⟨PX, PY, fun t => rfl, fun t => rfl, ⟨hZ.1, fun s hs => hZ.2 _ _⟩, ⟨hZ.1, ?_⟩, ?_⟩
  · intro s hs
    show #(Z.upperPiece s hs) = μ
    refine le_antisymm ?_ ?_
    · refine (Cardinal.mk_union_le _ _).trans ?_
      rw [hold s hs]
      exact (add_le_add le_rfl (hcompl_le s hs)).trans (Cardinal.add_eq_self hμω).le
    · rw [← hold s hs]
      exact Cardinal.mk_le_mk_of_subset Set.subset_union_left
  refine ⟨{
    onVertex := Z.layerMap hL hQ
    onVertex_strong := fun s => Z.le_strong _
    comm := ?_
    extends_piece := fun s hs => Set.subset_union_left
    indep_image := fun s S => tr _ S }, fun s => rfl, fun s => PZ.copy_comm _, ?_, ?_, hcomp_empty⟩
  · intro s t h
    ext x
    show Z.le (castUp_subset_withLast t) (Z.le (castUp_mono h) x) =
      Z.le (withLast_mono h) (Z.le (castUp_subset_withLast s) x)
    exact (LL _ _ (castUp_subset_withLast_iff.mpr h) x).trans
      (LL _ _ (castUp_subset_withLast_iff.mpr h) x).symm
  · intro s hs
    refine ⟨Set.disjoint_left.mpr ?_, rfl⟩
    rintro _ ⟨z, hz, rfl⟩ ⟨hq, hy⟩
    refine Set.disjoint_left.mp (PZ.piece_disjoint _ _ _ _ (hcw s s)) ⟨z, hz, rfl⟩ ⟨_, hy, ?_⟩
    exact LL _ _ _ z
  · intro s hs hq
    rw [hcomp_eq s hs hq, hpc]

end
end AEC
end

/-! ### From infra_11_5_restrict_admissible -/
section
/-!
- result: Lemma 11.2 (Combinatorics of shapes), restriction clause, used by Lemma 11.5's restriction
- excerpt: aec.tex 4344 "Its restriction to any subset of the axes is admissible, with the inherited
  order."; proof 4348 "Restriction to a set of axes replaces L and Q, at every retained step, by
  their restrictions. The restricted Q is upward closed in the restricted L. Steps on discarded axes
  make no contribution."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem castUp_injective {n : ℕ} : Function.Injective (castUp n) := fun a b h => by
  rw [← toOld_castUp a, h, toOld_castUp]

theorem withLast_injective {n : ℕ} : Function.Injective (withLast n) := fun a b h => by
  rw [← toOld_withLast a, h, toOld_withLast]

theorem castUp_ne_withLast {n : ℕ} (a b : Finset (Fin n)) : castUp n a ≠ withLast n b :=
  fun h => last_not_mem_castUp n a (h ▸ last_mem_withLast n b)

theorem castUp_mem_extendFamily_iff {n : ℕ} {L Q : Set (Finset (Fin n))} {a : Finset (Fin n)} :
    castUp n a ∈ extendFamily n L Q ↔ a ∈ L := by
  rw [mem_extendFamily]
  constructor
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · rwa [castUp_injective h]
    · exact absurd h (castUp_ne_withLast _ _)
  · intro h; exact Or.inl ⟨a, h, rfl⟩

theorem withLast_mem_extendFamily_iff {n : ℕ} {L Q : Set (Finset (Fin n))} {a : Finset (Fin n)} :
    withLast n a ∈ extendFamily n L Q ↔ a ∈ Q := by
  rw [mem_extendFamily]
  constructor
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · exact absurd h.symm (castUp_ne_withLast _ _)
    · rwa [withLast_injective h]
  · intro h; exact Or.inr ⟨a, h, rfl⟩

theorem infra_11_5_restrict_admissible {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    {m : ℕ} (ι : Fin m ↪o Fin n) : Admissible m (restrictFamily ι L) := by
  revert m
  induction hL with
  | nil =>
    intro m ι
    cases m with
    | succ m => exact (ι 0).elim0
    | zero =>
      have h : restrictFamily ι ({∅} : Set (Finset (Fin 0))) = {∅} := by
        ext s
        simp only [Set.mem_singleton_iff, restrictFamily, Set.mem_ofPred_eq]
        rw [Finset.eq_empty_of_isEmpty s, Finset.eq_empty_of_isEmpty (Finset.map _ _)]
      rw [h]; exact Admissible.nil
  | @step n L Q hL hQ hup ih =>
    intro m ι
    by_cases hlast : ∃ j, ι j = Fin.last n
    · obtain ⟨j, hj⟩ := hlast
      cases m with
      | zero => exact j.elim0
      | succ m =>
        have hιl : ι (Fin.last m) = Fin.last n :=
          le_antisymm (Fin.le_last _) (hj ▸ ι.monotone (Fin.le_last j))
        have hne : ∀ i : Fin m, ι i.castSucc ≠ Fin.last n := fun i h =>
          (ne_of_lt (Fin.castSucc_lt_last i)) (ι.injective (h.trans hιl.symm))
        let ι₀ : Fin m ↪o Fin n := OrderEmbedding.ofStrictMono
          (fun i => (ι i.castSucc).castPred (hne i)) (fun a b hab => by
            rw [← Fin.castSucc_lt_castSucc_iff]
            simpa using ι.strictMono (Fin.castSucc_lt_castSucc_iff.2 hab))
        have k1 : ∀ a : Finset (Fin m),
            (castUp m a).map ι.toEmbedding = castUp n (a.map ι₀.toEmbedding) := by
          intro a
          simp only [castUp, Finset.map_map]
          congr 1
        have k2 : ∀ a : Finset (Fin m),
            (withLast m a).map ι.toEmbedding = withLast n (a.map ι₀.toEmbedding) := by
          intro a
          simp only [withLast, Finset.map_insert]
          rw [show ι.toEmbedding (Fin.last m) = Fin.last n from hιl]
          congr 1
          exact k1 a
        have heq : restrictFamily ι (extendFamily n L Q) =
            extendFamily m (restrictFamily ι₀ L) (restrictFamily ι₀ Q) := by
          ext s
          rcases infra_11_5_label_cases s with ⟨-, h⟩ | ⟨-, h⟩
          · rw [← h]
            show (castUp m (toOld m s)).map ι.toEmbedding ∈ extendFamily n L Q ↔
              castUp m (toOld m s) ∈ extendFamily m (restrictFamily ι₀ L) (restrictFamily ι₀ Q)
            rw [k1, castUp_mem_extendFamily_iff, castUp_mem_extendFamily_iff]
            rfl
          · rw [← h]
            show (withLast m (toOld m s)).map ι.toEmbedding ∈ extendFamily n L Q ↔
              withLast m (toOld m s) ∈ extendFamily m (restrictFamily ι₀ L) (restrictFamily ι₀ Q)
            rw [k2, withLast_mem_extendFamily_iff, withLast_mem_extendFamily_iff]
            rfl
        rw [heq]
        exact Admissible.step (ih ι₀) (fun s hs => hQ hs)
          (fun s t hs hst ht => hup _ _ hs (Finset.map_subset_map.2 hst) ht)
    · have hne : ∀ i, ι i ≠ Fin.last n := fun i h => hlast ⟨i, h⟩
      let ι₀ : Fin m ↪o Fin n := OrderEmbedding.ofStrictMono
        (fun i => (ι i).castPred (hne i)) (fun a b hab => by
          rw [← Fin.castSucc_lt_castSucc_iff]
          simpa using ι.strictMono hab)
      have k1 : ∀ a : Finset (Fin m), a.map ι.toEmbedding = castUp n (a.map ι₀.toEmbedding) := by
        intro a
        simp only [castUp, Finset.map_map]
        congr 1
      have heq : restrictFamily ι (extendFamily n L Q) = restrictFamily ι₀ L := by
        ext s
        show s.map ι.toEmbedding ∈ extendFamily n L Q ↔ s.map ι₀.toEmbedding ∈ L
        rw [k1, castUp_mem_extendFamily_iff]
      rw [heq]
      exact ih ι₀

end
end AEC
end

/-! ### From infra_11_5_glue_pointed -/
section
/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), last-axis description, arrow to system: the glued system is pointed
- excerpt: aec.tex 4372 "use X and Y as the two layers"; the copies of M₀ are those of X and Y (Definition 11.1, 4332; the arrow is pointed, 4338).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Transport of the point set and of finite independence along an isomorphism over `M₀`. -/
theorem glue_pointed_equiv {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
    {A B : Model K.τ} (e : A.carrier ≃[K.τ] B.carrier)
    (cA : Language.Embedding K.τ D.M0.carrier A.carrier)
    (cB : Language.Embedding K.τ D.M0.carrier B.carrier) (hA : K.Mem A) (hB : K.Mem B)
    (hcA : K.Strong cA) (hcomp : e.toEmbedding.comp cA = cB) (hcard : D.lam0 ≤ Model.card A)
    (inPA : Set A.carrier) (inPB : Set B.carrier) (indepA : Set A.carrier → Prop)
    (indepB : Set B.carrier → Prop) (h1 : inPA = {x | InPointSet D A cA x})
    (h2 : ∀ S, indepA S ↔ pointIndep D A cA S) (hB1 : inPB = e '' inPA)
    (hB2 : ∀ S, indepB (e '' S) ↔ indepA S) :
    inPB = {x | InPointSet D B cB x} ∧ ∀ S, indepB S ↔ pointIndep D B cB S := by
  have hs : K.Strong e.toEmbedding := strong_of_equiv K e hA
  have hmap := pointIndep_map_iff K D hD A B cA cB e.toEmbedding hA hB hcA hs hcomp hcard hls0
  refine ⟨?_, fun S => ?_⟩
  · ext x
    rw [hB1, h1]
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, hzx⟩
      have : z = y := e.injective hzx
      subst this
      rw [← pointIndep_singleton_iff D hD B cB hB, ← pointIndep_singleton_iff D hD A cA hA] at *
      have := (hmap {z}).mp hz
      simpa using this
    · intro hx
      refine ⟨y, ?_, rfl⟩
      rw [← pointIndep_singleton_iff D hD A cA hA]
      rw [← pointIndep_singleton_iff D hD B cB hB] at hx
      have := (hmap {y}).mpr (by simpa using hx)
      exact this
  · have hS : S = e '' (e ⁻¹' S) := (Set.image_preimage_eq S e.surjective).symm
    rw [hS, hB2, h2, hmap]
    rfl

/-- The glued system is pointed, with the copies of `X` on the lower layer (aec.tex 4372).
REPAIR OF STUB DECOMPOSITION (Dec 15): stated without a uniform level (the former hypotheses `X.UniformAt μ`, `Y.UniformAt μ`, `#C_s = μ` and `Z.UniformAt μ` were not used); Theorem 14.3 glues non-uniform layers (`infra_14_3_st_glue`). -/
theorem infra_11_5_glue_pointed (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (Q : Set (Finset (Fin n))) (hQ : Q ⊆ L) (hQu : UpwardClosed L Q)
    (X Y : GeometricSystem K n L)
    (f : GeometricArrow K X Y) (C : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hC : IsPieceExtension f C)
    (hCn : ∀ s (hs : s ∈ L), s ∉ Q → C s hs = ∅)
    (PX : X.IsPointed D) (PY : Y.IsPointed D) (hfP : f.IsPointed PX PY)
    (Z : GeometricSystem K (n + 1) (extendFamily n L Q))
    (a : ∀ s, (X.vertex s).carrier ≃[K.τ] (Z.vertex (castUp n s)).carrier)
    (b : ∀ s, (Y.vertex s).carrier ≃[K.τ] (Z.vertex (withLast n s)).carrier)
    (hZ :
      (∀ {s t} (h : s ⊆ t) x, a t (X.le h x) = Z.le (castUp_mono h) (a s x)) ∧
      (∀ {s t} (h : s ⊆ t) y, b t (Y.le h y) = Z.le (withLast_mono h) (b s y)) ∧
      (∀ s x, b s (f.onVertex s x) = Z.layerMap hL hQ s (a s x)) ∧
      (∀ s (S : Set (X.vertex s).carrier), Z.indep (castUp n s) (a s '' S) ↔ X.indep s S) ∧
      (∀ s (S : Set (Y.vertex s).carrier), Z.indep (withLast n s) (b s '' S) ↔ Y.indep s S) ∧
      (∀ s, Z.inP (castUp n s) = a s '' X.inP s) ∧
      (∀ s, Z.inP (withLast n s) = b s '' Y.inP s) ∧
      (∀ s (hs : s ∈ L), a s '' X.piece s hs =
        Z.piece (castUp n s) (castUp_mem_extendFamily hs)) ∧
      (∀ s (hs : s ∈ L), b s '' C s hs = Z.upperComplement s hs)) :
    ∃ PZ : Z.IsPointed D, ∀ s c, a s (PX.copy s c) = PZ.copy (castUp n s) c := by
  classical
  have hcA : ∀ s, D.lam0 ≤ Model.card (X.vertex s) := fun s => by
    have := Cardinal.mk_le_of_injective (PX.copy s).injective
    rw [← D.card_eq]; exact this
  have hcB : ∀ s, D.lam0 ≤ Model.card (Y.vertex s) := fun s => by
    have := Cardinal.mk_le_of_injective (PY.copy s).injective
    rw [← D.card_eq]; exact this
  obtain ⟨hZle, hZleY, hZlay, hZindX, hZindY, hZinPX, hZinPY, hZpX, hZpC⟩ := hZ
  have hsubU : ∀ t : Finset (Fin (n + 1)), castUp n (∅ : Finset (Fin n)) ⊆ t := fun t => by
    intro i hi; simp [castUp] at hi
  have LL : ∀ {a b c : Finset (Fin (n + 1))} (h1 : a ⊆ b) (h2 : b ⊆ c) (h3 : a ⊆ c)
      (x : (Z.vertex a).carrier), Z.le h2 (Z.le h1 x) = Z.le h3 x := fun h1 h2 h3 x =>
    infra_11_5_le_le Z h1 h2 h3 x
  have haS : ∀ s, K.Strong (a s).toEmbedding := fun s => strong_of_equiv K (a s) (X.inK s)
  have hbS : ∀ s, K.Strong (b s).toEmbedding := fun s => strong_of_equiv K (b s) (Y.inK s)
  let copy0 : Language.Embedding K.τ D.M0.carrier (Z.vertex (castUp n (∅ : Finset (Fin n)))).carrier :=
    (a ∅).toEmbedding.comp (PX.copy ∅)
  have hcopy0S : K.Strong copy0 := K.strong_trans _ _ (PX.copy_strong ∅) (haS ∅)
  have hdelta0 : D.Delta (Z.vertex (castUp n (∅ : Finset (Fin n)))) copy0 :=
    D.Delta_strong (X.vertex ∅) _ (PX.copy ∅) (a ∅).toEmbedding (X.inK ∅) (Z.inK _) (haS ∅)
      (PX.copy_delta ∅)
  have hdiag0 : D.HasDiagram (Z.vertex (castUp n (∅ : Finset (Fin n)))) copy0 :=
    D.HasDiagram_strong (X.vertex ∅) _ (PX.copy ∅) (a ∅).toEmbedding (X.inK ∅) (Z.inK _) (haS ∅)
      PX.root_diagram
  let cz : ∀ t, Language.Embedding K.τ D.M0.carrier (Z.vertex t).carrier :=
    fun t => (Z.le (hsubU t)).comp copy0
  have hczC : ∀ s, (a s).toEmbedding.comp (PX.copy s) = cz (castUp n s) := by
    intro s
    ext c
    have h1 := hZle (Finset.empty_subset s) (PX.copy ∅ c)
    have h2 : X.le (Finset.empty_subset s) (PX.copy ∅ c) = PX.copy s c :=
      DFunLike.congr_fun (PX.copy_comm (Finset.empty_subset s)) c
    rw [h2] at h1
    exact h1
  have hczL : ∀ s, (b s).toEmbedding.comp (PY.copy s) = cz (withLast n s) := by
    intro s
    ext c
    have h1 : PY.copy s c = f.onVertex s (PX.copy s c) :=
      (DFunLike.congr_fun (hfP s) c).symm
    have h2 := hZlay s (PX.copy s c)
    have h3 : a s (PX.copy s c) = cz (castUp n s) c := DFunLike.congr_fun (hczC s) c
    change b s (PY.copy s c) = Z.le (hsubU (withLast n s)) (copy0 c)
    rw [h1, h2, h3]
    exact LL _ _ _ _
  have hv : ∀ t, Z.inP t = {x | InPointSet D (Z.vertex t) (cz t) x} ∧
      ∀ S, Z.indep t S ↔ pointIndep D (Z.vertex t) (cz t) S := by
    intro t
    rcases infra_11_5_label_rep t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact glue_pointed_equiv D hD hls0 (a s) (PX.copy s) (cz (castUp n s)) (X.inK s) (Z.inK _)
        (PX.copy_strong s) (hczC s) (hcA s) (X.inP s) (Z.inP (castUp n s)) (X.indep s)
        (Z.indep (castUp n s)) (PX.inP_eq s) (fun S => PX.indep_eq s S) (hZinPX s)
        (fun S => hZindX s S)
    · exact glue_pointed_equiv D hD hls0 (b s) (PY.copy s) (cz (withLast n s)) (Y.inK s) (Z.inK _)
        (PY.copy_strong s) (hczL s) (hcB s) (Y.inP s) (Z.inP (withLast n s)) (Y.indep s)
        (Z.indep (withLast n s)) (PY.inP_eq s) (fun S => PY.indep_eq s S) (hZinPY s)
        (fun S => hZindY s S)
  let ψ : Language.Embedding K.τ (Y.vertex Finset.univ).carrier
      (Z.vertex (Finset.univ : Finset (Fin (n + 1)))).carrier :=
    (Z.le (Finset.subset_univ (withLast n (Finset.univ : Finset (Fin n))))).comp
      (b Finset.univ).toEmbedding
  have hψS : K.Strong ψ := K.strong_trans _ _ (hbS _) (Z.le_strong _)
  have hψc : ψ.comp (PY.copy Finset.univ) = cz Finset.univ := by
    ext c
    have h1 : b Finset.univ (PY.copy Finset.univ c) = cz (withLast n Finset.univ) c :=
      DFunLike.congr_fun (hczL Finset.univ) c
    change Z.le _ (b Finset.univ (PY.copy Finset.univ c)) = Z.le (hsubU _) (copy0 c)
    rw [h1]
    exact LL _ _ _ _
  have hmapψ := pointIndep_map_iff K D hD (Y.vertex Finset.univ) _ (PY.copy Finset.univ)
    (cz Finset.univ) ψ (Y.inK _) (Z.inK _) (PY.copy_strong _) hψS hψc (hcB _) hls0
  have M2 : ∀ s y, ψ (Y.le (Finset.subset_univ s) y) =
      Z.le (Finset.subset_univ (withLast n s)) (b s y) := by
    intro s y
    change Z.le _ (b Finset.univ (Y.le (Finset.subset_univ s) y)) = _
    rw [hZleY (Finset.subset_univ s) y]
    exact LL _ _ _ _
  have M1 : ∀ s x, ψ (Y.le (Finset.subset_univ s) (f.onVertex s x)) =
      Z.le (Finset.subset_univ (castUp n s)) (a s x) := by
    intro s x
    rw [M2]
    have h := hZlay s x
    change b s (f.onVertex s x) = Z.le (castUp_subset_withLast s) (a s x) at h
    rw [h]
    exact LL _ _ _ _
  have hYP : ∀ s (hs : s ∈ L), Y.piece s hs = f.onVertex s '' X.piece s hs ∪ C s hs :=
    fun s hs => ((hC s hs).2).symm
  have key : ∀ s (hs : s ∈ L) t (ht : t ∈ L), s ≠ t → ∀ y ∈ Y.piece s hs, ∀ y' ∈ Y.piece t ht,
      Y.le (Finset.subset_univ t) y' = Y.le (Finset.subset_univ s) y → False :=
    fun s hs t ht hne y hy y' hy' h =>
      Set.disjoint_left.mp (PY.piece_disjoint s hs t ht hne) ⟨y, hy, rfl⟩ ⟨y', hy', h⟩
  -- representation of the pieces of `Z` in the top vertex through `Y`
  have repC : ∀ s (hs : s ∈ L) z, z ∈ Z.piece (castUp n s) (castUp_mem_extendFamily hs) →
      ∃ x ∈ X.piece s hs, Z.le (Finset.subset_univ (castUp n s)) z =
        ψ (Y.le (Finset.subset_univ s) (f.onVertex s x)) := by
    intro s hs z hz
    have : z ∈ a s '' X.piece s hs := by rw [hZpX s hs]; exact hz
    obtain ⟨x, hx, rfl⟩ := this
    exact ⟨x, hx, (M1 s x).symm⟩
  have repL : ∀ s (hq : s ∈ Q) z, z ∈ Z.piece (withLast n s) (withLast_mem_extendFamily hq) →
      ∃ c ∈ C s (hQ hq), Z.le (Finset.subset_univ (withLast n s)) z =
        ψ (Y.le (Finset.subset_univ s) c) := by
    intro s hq z hz
    have : z ∈ b s '' C s (hQ hq) := by rw [hZpC s (hQ hq)]; exact ⟨hq, hz⟩
    obtain ⟨c, hc, rfl⟩ := this
    exact ⟨c, hc, (M2 s c).symm⟩
  have hYfx : ∀ s (hs : s ∈ L) x, x ∈ X.piece s hs → f.onVertex s x ∈ Y.piece s hs :=
    fun s hs x hx => by rw [hYP s hs]; exact Or.inl ⟨x, hx, rfl⟩
  have hYc : ∀ s (hs : s ∈ L) c, c ∈ C s hs → c ∈ Y.piece s hs :=
    fun s hs c hc => by rw [hYP s hs]; exact Or.inr hc
  have hcu : ∀ {s t : Finset (Fin n)}, castUp n s ≠ castUp n t → s ≠ t :=
    fun h e => h (e ▸ rfl)
  have hwl : ∀ {s t : Finset (Fin n)}, withLast n s ≠ withLast n t → s ≠ t :=
    fun h e => h (e ▸ rfl)
  refine ⟨{ copy := cz
            copy_strong := fun t => K.strong_trans _ _ hcopy0S (Z.le_strong _)
            copy_delta := fun t => D.Delta_strong _ _ copy0 (Z.le (hsubU t)) (Z.inK _) (Z.inK _)
              (Z.le_strong _) hdelta0
            root_diagram := D.HasDiagram_strong _ _ copy0 (Z.le (hsubU ∅)) (Z.inK _) (Z.inK _)
              (Z.le_strong _) hdiag0
            copy_comm := fun {s t} h => by
              ext c
              exact infra_11_5_le_le Z (hsubU s) h (hsubU t) _
            inP_eq := fun t => (hv t).1
            indep_eq := fun t S => (hv t).2 S
            piece_disjoint := ?_
            piece_indep := ?_ }, fun s c => DFunLike.congr_fun (hczC s) c⟩
  · intro u hu w hw huw
    rw [Set.disjoint_left]
    rintro v ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
    rcases mem_extendFamily.mp hu with ⟨s, hs, rfl⟩ | ⟨s, hq, rfl⟩ <;>
      rcases mem_extendFamily.mp hw with ⟨t, ht, rfl⟩ | ⟨t, hq', rfl⟩
    · obtain ⟨x, hx, hz1⟩ := repC s hs z hz
      obtain ⟨x', hx', hz2⟩ := repC t ht z' hz'
      rw [hz1, hz2] at hzz
      exact key s hs t ht (hcu huw) _ (hYfx s hs x hx) _ (hYfx t ht x' hx')
        (ψ.injective hzz)
    · obtain ⟨x, hx, hz1⟩ := repC s hs z hz
      obtain ⟨c, hc, hz2⟩ := repL t hq' z' hz'
      rw [hz1, hz2] at hzz
      have hY := ψ.injective hzz
      by_cases hst : s = t
      · subst hst
        have := (Y.le _).injective hY
        exact Set.disjoint_left.mp (hC s hs).1 ⟨x, hx, this.symm⟩ hc
      · exact key s hs t (hQ hq') hst _ (hYfx s hs x hx) _ (hYc t (hQ hq') c hc) hY
    · obtain ⟨c, hc, hz1⟩ := repL s hq z hz
      obtain ⟨x', hx', hz2⟩ := repC t ht z' hz'
      rw [hz1, hz2] at hzz
      have hY := ψ.injective hzz
      by_cases hst : s = t
      · subst hst
        have := (Y.le _).injective hY
        exact Set.disjoint_left.mp (hC s ht).1 ⟨x', hx', this⟩ hc
      · exact key s (hQ hq) t ht hst _ (hYc s (hQ hq) c hc) _ (hYfx t ht x' hx') hY
    · obtain ⟨c, hc, hz1⟩ := repL s hq z hz
      obtain ⟨c', hc', hz2⟩ := repL t hq' z' hz'
      rw [hz1, hz2] at hzz
      exact key s (hQ hq) t (hQ hq') (hwl huw) _ (hYc s (hQ hq) c hc) _ (hYc t (hQ hq') c' hc')
        (ψ.injective hzz)
  · intro F hF hsub
    let YP : Set (Y.vertex Finset.univ).carrier :=
      {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ Y.piece s hs ∧ Y.le (Finset.subset_univ s) z = y}
    let F' : Set (Y.vertex Finset.univ).carrier := ψ ⁻¹' F ∩ YP
    have hF'fin : F'.Finite := (hF.preimage ψ.injective.injOn).subset Set.inter_subset_left
    have hF'sub : F' ⊆ YP := Set.inter_subset_right
    have hind := PY.piece_indep F' hF'fin hF'sub
    have himg : ψ '' F' = F := by
      ext v
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy.1
      · intro hv
        obtain ⟨u, hu, z, hz, rfl⟩ := hsub hv
        rcases mem_extendFamily.mp hu with ⟨s, hs, rfl⟩ | ⟨s, hq, rfl⟩
        · obtain ⟨x, hx, hz1⟩ := repC s hs z hz
          refine ⟨Y.le (Finset.subset_univ s) (f.onVertex s x), ⟨?_, ?_⟩, hz1.symm⟩
          · show ψ _ ∈ F
            rw [← hz1]; exact hv
          · exact ⟨s, hs, _, hYfx s hs x hx, rfl⟩
        · obtain ⟨c, hc, hz1⟩ := repL s hq z hz
          refine ⟨Y.le (Finset.subset_univ s) c, ⟨?_, ?_⟩, hz1.symm⟩
          · show ψ _ ∈ F
            rw [← hz1]; exact hv
          · exact ⟨s, hQ hq, c, hYc s (hQ hq) c hc, rfl⟩
    rw [← himg]
    exact (hmapψ F').mp hind

end
end AEC
end

/-! ### From infra_11_5_restrict_systems -/
section
/-!
- result: Lemma 11.5, restriction of systems and arrows to a subset of the axes
- excerpt: aec.tex 4364 "Restriction to any subset of axes preserves systems and arrows"; proof
  4371 "On restricting to axes B ⊆ A, retain the pieces whose labels are contained in B. They are a
  basis of P(X_B) and satisfy the required span identities. For a retained vertex all its proper
  subsets are still retained; its relative independence test is therefore exactly the old test."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}

/-- The labels below `t` on the retained axes are the retained labels below `t`. -/
theorem GeometricSystem.restrictAxes_set_eq (X : GeometricSystem K n L) {m : ℕ}
    (ι : Fin m ↪o Fin n) (R : ∀ u, u ∈ L → Set (X.vertex u).carrier) (t : Finset (Fin m)) :
    {y : (X.vertex (t.map ι.toEmbedding)).carrier | ∃ s, ∃ hs : s ∈ restrictFamily ι L,
      ∃ hst : s ⊆ t, ∃ z, z ∈ R (s.map ι.toEmbedding) hs ∧ X.le (Finset.map_subset_map.2 hst) z = y} =
    {y | ∃ u, ∃ hu : u ∈ L, ∃ hut : u ⊆ t.map ι.toEmbedding, ∃ z, z ∈ R u hu ∧ X.le hut z = y} := by
  ext y
  constructor
  · rintro ⟨s, hs, hst, z, hz, rfl⟩
    exact ⟨_, hs, _, z, hz, rfl⟩
  · rintro ⟨u, hu, hut, z, hz, rfl⟩
    obtain ⟨s, hst, rfl⟩ : ∃ s, s ⊆ t ∧ s.map ι.toEmbedding = u := by
      refine ⟨t.filter (fun i => ι.toEmbedding i ∈ u), Finset.filter_subset _ _, ?_⟩
      ext x
      simp only [Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨i, ⟨-, hi⟩, rfl⟩
        exact hi
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 (hut hx)
        exact ⟨i, ⟨hi, hx⟩, rfl⟩
    exact ⟨s, hu, hst, z, hz, rfl⟩

/-- **Restriction to a set of axes** (aec.tex 4371): the vertices, maps and independence on the
retained axes, with the pieces whose labels are contained in them. -/
def GeometricSystem.restrictAxes (X : GeometricSystem K n L) {m : ℕ} (ι : Fin m ↪o Fin n)
    (hA : Admissible m (restrictFamily ι L)) : GeometricSystem K m (restrictFamily ι L) where
  admissible := hA
  level := X.level
  vertex s := X.vertex (s.map ι.toEmbedding)
  inK s := X.inK _
  le h := X.le (Finset.map_subset_map.2 h)
  le_strong h := X.le_strong _
  le_refl s := X.le_refl _
  le_trans h1 h2 := X.le_trans _ _
  indep s := X.indep _
  inP s := X.inP _
  piece s hs := X.piece _ hs
  pieceRank s hs := X.pieceRank _ hs
  piece_card s hs := X.piece_card _ hs
  span t := by
    rw [X.span (t.map ι.toEmbedding)]
    exact congrArg _ (X.restrictAxes_set_eq ι X.piece t).symm

/-- The restriction of a witnessing partition is a witnessing partition of the restriction
(aec.tex 4371 "retain the pieces whose labels are contained in B. They are a basis of P(X_B) and
satisfy the required span identities"). -/
theorem GeometricSystem.restrictAxes_witnessing [CategoricalInUnboundedlyMany K] {D : MinimalTypeData K}
    (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (hcard : ∀ t, D.lam0 ≤ Model.card (X.vertex t)) {m : ℕ} (ι : Fin m ↪o Fin n)
    (hA : Admissible m (restrictFamily ι L)) (R : ∀ u, u ∈ L → Set (X.vertex u).carrier)
    (hR : X.IsWitnessingPartition R) :
    (X.restrictAxes ι hA).IsWitnessingPartition (fun s hs => R (s.map ι.toEmbedding) hs) := by
  set T' := (Finset.univ : Finset (Fin m)).map ι.toEmbedding
  set g := X.le (Finset.subset_univ T')
  refine ⟨?_, ?_, ?_⟩
  · intro s hs t ht hst
    have hne : s.map ι.toEmbedding ≠ t.map ι.toEmbedding := fun h => hst (Finset.map_injective _ h)
    rw [Set.disjoint_left]
    rintro a ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    refine Set.disjoint_left.1 (hR.1 _ hs _ ht hne) ⟨z, hz, rfl⟩ ⟨z', hz', ?_⟩
    have e1 : g (X.le (Finset.map_subset_map.2 (Finset.subset_univ t)) z') =
        g (X.le (Finset.map_subset_map.2 (Finset.subset_univ s)) z) := congrArg g he
    simp only [g] at e1
    exact (infra_11_5_le_le X _ _ (Finset.subset_univ _)
        (z' : (X.vertex (t.map ι.toEmbedding)).carrier)).symm.trans
      (e1.trans (infra_11_5_le_le X _ _ (Finset.subset_univ _)
        (z : (X.vertex (s.map ι.toEmbedding)).carrier)))
  · intro F hF hsub
    refine (PX.indep_eq T' F).2 ?_
    refine (pointIndep_map_iff K D hD _ _ _ _ g (X.inK _) (X.inK _) (PX.copy_strong _)
      (X.le_strong _) (PX.copy_comm _) (hcard _) hls0 F).2 ?_
    refine (PX.indep_eq _ _).1 ?_
    refine hR.2.1 _ (hF.image g) ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨s, hs, z, hz, rfl⟩ := hsub ha
    exact ⟨_, hs, z, hz, (infra_11_5_le_le X _ _ _ z).symm⟩
  · intro t
    show X.inP _ = PointClosureOf (X.indep _) _
    rw [hR.2.2 (t.map ι.toEmbedding)]
    exact congrArg _ (X.restrictAxes_set_eq ι R t).symm

/-- The restriction of a pointed system is pointed. -/
def GeometricSystem.IsPointed.restrictAxes [CategoricalInUnboundedlyMany K] {D : MinimalTypeData K}
    (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hcard : ∀ t, D.lam0 ≤ Model.card (X.vertex t)) {m : ℕ} (ι : Fin m ↪o Fin n)
    (hA : Admissible m (restrictFamily ι L)) : (X.restrictAxes ι hA).IsPointed D where
  copy s := PX.copy _
  copy_strong s := PX.copy_strong _
  copy_delta s := PX.copy_delta _
  root_diagram := PX.diagram _
  copy_comm h := PX.copy_comm _
  inP_eq s := PX.inP_eq _
  indep_eq s := PX.indep_eq _
  piece_disjoint := (X.restrictAxes_witnessing hD hls0 PX hcard ι hA X.piece PX.piece_witnessing).1
  piece_indep F hF hsub := (PX.indep_eq _ F).mp
    ((X.restrictAxes_witnessing hD hls0 PX hcard ι hA X.piece PX.piece_witnessing).2.1 F hF hsub)


end
end AEC
end
