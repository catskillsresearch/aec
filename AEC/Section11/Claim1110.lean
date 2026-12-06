module

public import AEC.Section11.PointedSystem
public import AEC.Section4.BoundedDiagramLift

/-!
# Claim 11.10 — shared language

The uniqueness argument splits into a zero-axis case, bounded testing, a tree of fresh
extensions, and an orbit bound. Those four statements are the remaining `sorry`s. This file
holds the definitions they share, the cardinal scale of the tree, and the counting contradiction.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}

/-- A finite tuple of coordinates in a geometric system. -/
structure BaseTuple (X : GeometricSystem K n L) where
  len : ℕ
  label : Fin len → Finset (Fin n)
  active : ∀ i, label i ∈ L
  val : ∀ i, (X.vertex (label i)).carrier

/-- A tuple indexed by an arbitrary type, used for the reserved parameter set of size at most `χ`. -/
structure ParamTuple (U : GeometricSystem K n L) (ι : Type u) where
  label : ι → Finset (Fin n)
  active : ∀ i, label i ∈ L
  val : ∀ i, (U.vertex (label i)).carrier

/-- A finite tuple with fixed labels, the shape of the image of the distinguishing tuple `f`. -/
structure MarkTuple (U : GeometricSystem K n L) (len : ℕ)
    (label : Fin len → Finset (Fin n)) where
  val : ∀ i, (U.vertex (label i)).carrier

/-- Identity arrow of a geometric system. -/
def GeometricArrow.refl (X : GeometricSystem K n L) : GeometricArrow K X X where
  onVertex t := Language.Embedding.refl K.τ (X.vertex t).carrier
  onVertex_strong t := K.strong_refl _ (X.inK t)
  comm _ := by ext; rfl
  extends_piece s hs := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  indep_image t S := iff_of_eq (congrArg (X.indep t) (Set.image_id S).symm)

theorem GeometricArrow.refl_isPointed {D : MinimalData K} {X : GeometricSystem K n L}
    (P : X.IsPointed D) : (GeometricArrow.refl X).IsPointed P P := by
  intro t
  ext
  rfl

theorem GeometricArrow.refl_bijective (X : GeometricSystem K n L) (t : Finset (Fin n)) :
    Function.Bijective ((GeometricArrow.refl X).onVertex t) := by
  constructor
  · intro a b h
    simpa [GeometricArrow.refl, Language.Embedding.refl_apply] using h
  · intro b
    refine ⟨b, ?_⟩
    simp [GeometricArrow.refl, Language.Embedding.refl_apply]

theorem GeometricArrow.refl_piece (X : GeometricSystem K n L) (s : Finset (Fin n))
    (hs : s ∈ L) :
    (GeometricArrow.refl X).onVertex s '' X.piece s hs = X.piece s hs := by
  ext y
  simp only [Set.mem_image, GeometricArrow.refl, Language.Embedding.refl_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨y, hy, rfl⟩

/-- Composition of geometric arrows. -/
def GeometricArrow.comp {X Y Z : GeometricSystem K n L}
    (f : GeometricArrow K X Y) (g : GeometricArrow K Y Z) : GeometricArrow K X Z where
  onVertex t := (g.onVertex t).comp (f.onVertex t)
  onVertex_strong t :=
    K.strong_trans (f.onVertex t) (g.onVertex t) (f.onVertex_strong t) (g.onVertex_strong t)
  comm {s t} h := by
    ext x
    have hf := DFunLike.congr_fun (f.comm h) x
    have hg := DFunLike.congr_fun (g.comm h) (f.onVertex s x)
    simp only [Language.Embedding.comp_apply] at hf hg ⊢
    rw [hf, hg]
  extends_piece s hs z hz := by
    obtain ⟨x, hx, hxz⟩ := hz
    have hxY : f.onVertex s x ∈ Y.piece s hs :=
      f.extends_piece s hs ⟨x, hx, rfl⟩
    have hzZ : g.onVertex s (f.onVertex s x) ∈ Z.piece s hs :=
      g.extends_piece s hs ⟨f.onVertex s x, hxY, rfl⟩
    simpa only [Language.Embedding.comp_apply] using hxz ▸ hzZ
  indep_image t S := by
    have himg :
        (fun x => (g.onVertex t).comp (f.onVertex t) x) '' S =
          g.onVertex t '' (f.onVertex t '' S) := by
      ext z
      simp [Set.mem_image, Language.Embedding.comp_apply]
    constructor
    · intro hS
      have hY : Y.indep t (f.onVertex t '' S) := (f.indep_image t S).mp hS
      have hZ : Z.indep t (g.onVertex t '' (f.onVertex t '' S)) :=
        (g.indep_image t _).mp hY
      simpa [himg] using hZ
    · intro hS
      have hZ : Z.indep t (g.onVertex t '' (f.onVertex t '' S)) := by
        simpa [himg] using hS
      exact (f.indep_image t S).mpr ((g.indep_image t _).mpr hZ)

theorem GeometricArrow.comp_isPointed {D : MinimalData K}
    {X Y Z : GeometricSystem K n L} {PX : X.IsPointed D} {PY : Y.IsPointed D}
    {PZ : Z.IsPointed D} {f : GeometricArrow K X Y} {g : GeometricArrow K Y Z}
    (hf : f.IsPointed PX PY) (hg : g.IsPointed PY PZ) :
    (f.comp g).IsPointed PX PZ := by
  intro t
  rw [show (f.comp g).onVertex t = (g.onVertex t).comp (f.onVertex t) from rfl,
    Language.Embedding.comp_assoc, hf t, hg t]

theorem GeometricArrow.comp_bijective {X Y Z : GeometricSystem K n L}
    {f : GeometricArrow K X Y} {g : GeometricArrow K Y Z}
    (hf : ∀ t, Function.Bijective (f.onVertex t))
    (hg : ∀ t, Function.Bijective (g.onVertex t)) (t : Finset (Fin n)) :
    Function.Bijective ((f.comp g).onVertex t) :=
  (hg t).comp (hf t)

theorem GeometricArrow.comp_piece {X Y Z : GeometricSystem K n L}
    {f : GeometricArrow K X Y} {g : GeometricArrow K Y Z}
    (hf : ∀ s (hs : s ∈ L), f.onVertex s '' X.piece s hs = Y.piece s hs)
    (hg : ∀ s (hs : s ∈ L), g.onVertex s '' Y.piece s hs = Z.piece s hs)
    (s : Finset (Fin n)) (hs : s ∈ L) :
    (f.comp g).onVertex s '' X.piece s hs = Z.piece s hs := by
  have himg :
      ((g.onVertex s).comp (f.onVertex s)) '' X.piece s hs =
        g.onVertex s '' (f.onVertex s '' X.piece s hs) := by
    ext z
    simp [Set.mem_image, Language.Embedding.comp_apply]
  rw [show (f.comp g).onVertex s = (g.onVertex s).comp (f.onVertex s) from rfl, himg,
    hf s hs, hg s hs]

/-- The language equivalence underlying a vertexwise bijective geometric arrow. -/
noncomputable def GeometricArrow.vertexEquiv {X Y : GeometricSystem K n L}
    (f : GeometricArrow K X Y) (hbij : ∀ t, Function.Bijective (f.onVertex t))
    (t : Finset (Fin n)) : (X.vertex t).carrier ≃[K.τ] (Y.vertex t).carrier where
  toEquiv := Equiv.ofBijective (f.onVertex t) (hbij t)
  map_fun' φ x := (f.onVertex t).map_fun φ x
  map_rel' r x := (f.onVertex t).map_rel r x

@[simp] theorem GeometricArrow.vertexEquiv_apply {X Y : GeometricSystem K n L}
    (f : GeometricArrow K X Y) (hbij : ∀ t, Function.Bijective (f.onVertex t))
    (t : Finset (Fin n)) (x : (X.vertex t).carrier) :
    (f.vertexEquiv hbij t) x = f.onVertex t x := rfl

/-- A piece-bijective geometric arrow has an inverse arrow. Bijectivity of the vertex maps
makes the inverse a strong embedding and reflects independence. Onto-ness on pieces is what
makes the inverse carry pieces into pieces: a mere inclusion `f '' piece ⊆ piece` need not. -/
noncomputable def GeometricArrow.symm {X Y : GeometricSystem K n L}
    (f : GeometricArrow K X Y) (hbij : ∀ t, Function.Bijective (f.onVertex t))
    (hpiece : ∀ s (hs : s ∈ L), f.onVertex s '' X.piece s hs = Y.piece s hs) :
    GeometricArrow K Y X where
  onVertex t := (f.vertexEquiv hbij t).symm.toEmbedding
  onVertex_strong t := by
    have hEg : (f.onVertex t).comp ((f.vertexEquiv hbij t).symm.toEmbedding) =
        Language.Embedding.refl K.τ (Y.vertex t).carrier := by
      ext y
      exact (f.vertexEquiv hbij t).apply_symm_apply y
    exact K.coherence ((f.vertexEquiv hbij t).symm.toEmbedding)
      (Language.Embedding.refl K.τ (Y.vertex t).carrier) (f.onVertex t)
      (K.strong_refl _ (Y.inK t)) (f.onVertex_strong t) hEg
  comm {s t} h := by
    ext y
    apply (f.onVertex t).injective
    simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding]
    have hL : f.onVertex t ((f.vertexEquiv hbij t).symm (Y.le h y)) = Y.le h y :=
      (f.vertexEquiv hbij t).apply_symm_apply _
    have hR : f.onVertex t (X.le h ((f.vertexEquiv hbij s).symm y)) =
        Y.le h (f.onVertex s ((f.vertexEquiv hbij s).symm y)) := by
      simpa [Language.Embedding.comp_apply] using
        DFunLike.congr_fun (f.comm h) ((f.vertexEquiv hbij s).symm y)
    have hy : f.onVertex s ((f.vertexEquiv hbij s).symm y) = y :=
      (f.vertexEquiv hbij s).apply_symm_apply y
    rw [hL, hR, hy]
  extends_piece s hs z hz := by
    obtain ⟨y, hy, rfl⟩ := hz
    rw [← hpiece s hs] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have happ : (f.vertexEquiv hbij s).symm.toEmbedding ((f.onVertex s) x) = x :=
      (f.vertexEquiv hbij s).symm_apply_apply x
    rw [happ]
    exact hx
  indep_image t S := by
    have hfg : f.onVertex t '' ((f.vertexEquiv hbij t).symm.toEmbedding '' S) = S := by
      ext x
      simp only [Set.mem_image, Language.Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rw [← GeometricArrow.vertexEquiv_apply f hbij t ((f.vertexEquiv hbij t).symm z),
          (f.vertexEquiv hbij t).apply_symm_apply z]
        exact hz
      · intro hx
        refine ⟨(f.vertexEquiv hbij t).symm x, ⟨x, hx, rfl⟩, ?_⟩
        exact (f.vertexEquiv hbij t).apply_symm_apply x
    constructor
    · intro hY
      have hY' : Y.indep t (f.onVertex t '' ((f.vertexEquiv hbij t).symm.toEmbedding '' S)) := by
        rwa [hfg]
      exact (f.indep_image t _).mpr hY'
    · intro hX
      have hY := (f.indep_image t _).mp hX
      rwa [hfg] at hY

theorem GeometricArrow.symm_apply_apply {X Y : GeometricSystem K n L}
    (f : GeometricArrow K X Y) (hbij : ∀ t, Function.Bijective (f.onVertex t))
    (hpiece : ∀ s (hs : s ∈ L), f.onVertex s '' X.piece s hs = Y.piece s hs)
    (t : Finset (Fin n)) (y : (Y.vertex t).carrier) :
    f.onVertex t ((f.symm hbij hpiece).onVertex t y) = y := by
  simp only [GeometricArrow.symm, Language.Equiv.coe_toEmbedding]
  exact (f.vertexEquiv hbij t).apply_symm_apply y

theorem GeometricArrow.apply_symm_apply {X Y : GeometricSystem K n L}
    (f : GeometricArrow K X Y) (hbij : ∀ t, Function.Bijective (f.onVertex t))
    (hpiece : ∀ s (hs : s ∈ L), f.onVertex s '' X.piece s hs = Y.piece s hs)
    (t : Finset (Fin n)) (x : (X.vertex t).carrier) :
    (f.symm hbij hpiece).onVertex t (f.onVertex t x) = x := by
  simp only [GeometricArrow.symm, Language.Equiv.coe_toEmbedding]
  exact (f.vertexEquiv hbij t).symm_apply_apply x

theorem GeometricArrow.symm_isPointed {D : MinimalData K}
    {X Y : GeometricSystem K n L} {PX : X.IsPointed D} {PY : Y.IsPointed D}
    {f : GeometricArrow K X Y} (hf : f.IsPointed PX PY)
    (hbij : ∀ t, Function.Bijective (f.onVertex t))
    (hpiece : ∀ s (hs : s ∈ L), f.onVertex s '' X.piece s hs = Y.piece s hs) :
    (f.symm hbij hpiece).IsPointed PY PX := by
  intro t
  ext x
  simp only [Language.Embedding.comp_apply]
  have h := congrArg (fun e => e x) (hf t)
  simp only [Language.Embedding.comp_apply] at h
  rw [← h]
  exact GeometricArrow.apply_symm_apply f hbij hpiece t (PX.copy t x)

theorem GeometricArrow.symm_bijective {X Y : GeometricSystem K n L}
    {f : GeometricArrow K X Y} (hbij : ∀ t, Function.Bijective (f.onVertex t))
    (hpiece : ∀ s (hs : s ∈ L), f.onVertex s '' X.piece s hs = Y.piece s hs)
    (t : Finset (Fin n)) :
    Function.Bijective ((f.symm hbij hpiece).onVertex t) := by
  refine ⟨?_, ?_⟩
  · intro a b h
    have h' := congrArg (f.onVertex t) h
    simpa [GeometricArrow.symm_apply_apply f hbij hpiece t] using h'
  · intro y
    exact ⟨f.onVertex t y, GeometricArrow.apply_symm_apply f hbij hpiece t y⟩

theorem GeometricArrow.symm_piece {X Y : GeometricSystem K n L}
    {f : GeometricArrow K X Y} (hbij : ∀ t, Function.Bijective (f.onVertex t))
    (hpiece : ∀ s (hs : s ∈ L), f.onVertex s '' X.piece s hs = Y.piece s hs)
    (s : Finset (Fin n)) (hs : s ∈ L) :
    (f.symm hbij hpiece).onVertex s '' Y.piece s hs = X.piece s hs := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← hpiece s hs] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa [GeometricArrow.apply_symm_apply f hbij hpiece s x] using hx
  · intro hz
    refine ⟨f.onVertex s z, ?_, GeometricArrow.apply_symm_apply f hbij hpiece s z⟩
    rw [← hpiece s hs]
    exact ⟨z, hz, rfl⟩

/-- Two marks in `U` lie in the same orbit over the parameter tuple `c` when a pointed
automorphism of `U` fixes `c` and carries one mark to the other. The automorphism carries
each piece onto itself, so the inverse is again an arrow. This is the orbit relation
to which Lemma 6.1 is applied inside `G_L`. -/
def SameOrbit {D : MinimalData K} {U : GeometricSystem K n L} (PU : U.IsPointed D)
    {ι : Type u} (c : ParamTuple U ι) (len : ℕ) (label : Fin len → Finset (Fin n))
    (a b : MarkTuple U len label) : Prop :=
  ∃ g : GeometricArrow K U U,
    g.IsPointed PU PU ∧
    (∀ t, Function.Bijective (g.onVertex t)) ∧
    (∀ s (hs : s ∈ L), g.onVertex s '' U.piece s hs = U.piece s hs) ∧
    (∀ i, g.onVertex (c.label i) (c.val i) = c.val i) ∧
    (∀ i, g.onVertex (label i) (a.val i) = b.val i)

theorem SameOrbit.refl {D : MinimalData K} {U : GeometricSystem K n L} (PU : U.IsPointed D)
    {ι : Type u} (c : ParamTuple U ι) (len : ℕ) (label : Fin len → Finset (Fin n))
    (a : MarkTuple U len label) : SameOrbit PU c len label a a := by
  refine ⟨GeometricArrow.refl U, GeometricArrow.refl_isPointed PU,
    fun t => GeometricArrow.refl_bijective U t, fun s hs => GeometricArrow.refl_piece U s hs, ?_, ?_⟩
  · intro i
    simp [GeometricArrow.refl, Language.Embedding.refl_apply]
  · intro i
    simp [GeometricArrow.refl, Language.Embedding.refl_apply]

/-- The diagrams of `(f, b⁰)` and `(f, b¹)` differ: no pointed amalgam fixes the image of `f`
and identifies the fresh tuples. Agreement is required only on `f`, not on the rest of `X`. -/
def DiagramsDiffer {D : MinimalData K} {k : ℕ} {X Y0 Y1 : GeometricSystem K n L}
    (P0 : Y0.IsPointed D) (P1 : Y1.IsPointed D)
    (f0 : GeometricArrow K X Y0) (f1 : GeometricArrow K X Y1)
    (labs : Fin k → Finset (Fin n))
    (b0 : ∀ i, (Y0.vertex (labs i)).carrier)
    (b1 : ∀ i, (Y1.vertex (labs i)).carrier)
    (t : BaseTuple X) : Prop :=
  ¬ ∃ (Z : GeometricSystem K n L) (PZ : Z.IsPointed D)
      (g0 : GeometricArrow K Y0 Z) (g1 : GeometricArrow K Y1 Z),
      g0.IsPointed P0 PZ ∧ g1.IsPointed P1 PZ ∧
      (∀ i, g0.onVertex (t.label i) (f0.onVertex (t.label i) (t.val i)) =
        g1.onVertex (t.label i) (f1.onVertex (t.label i) (t.val i))) ∧
      ∀ i, g0.onVertex (labs i) (b0 i) = g1.onVertex (labs i) (b1 i)

/-- Cardinals for the binary tree in the proof of Claim 11.10. `ε` is least with `2^ε > χ`,
so every shorter height contributes at most `χ` nodes, and `2^ε < μ`. -/
structure TreeScale (μ : Cardinal.{u}) where
  arity : ℕ
  χ : Cardinal.{u}
  ε : Cardinal.{u}
  chi_inf : ℵ₀ ≤ χ
  chi_pow : χ ^ ((arity : Cardinal.{u}) + ℵ₀) = χ
  chi_lt : χ < μ
  eps_le : ε ≤ χ
  tall : χ < (2 : Cardinal.{u}) ^ ε
  fit : (2 : Cardinal.{u}) ^ ε < μ
  short : ∀ δ : Cardinal.{u}, δ < ε → (2 : Cardinal.{u}) ^ δ ≤ χ

/-- Below a strong limit there is a scale for any finite arity. `χ = 2^α` for `α < μ` large
enough that `χ ^ ℵ₀ = χ`, and `ε` is the least cardinal with `2^ε > χ`. -/
theorem exists_treeScale_of_strongLimit {μ : Cardinal.{u}} (hμ : μ.IsStrongLimit)
    (hμω : ℵ₀ < μ) (arity : ℕ) : ∃ sc : TreeScale μ, sc.arity = arity := by
  obtain ⟨χ, hχbig, hχμ, hpow⟩ :=
    exists_power_fixed_below hμ (le_refl ℵ₀) hμω hμω
  have hsum : (arity : Cardinal.{u}) + ℵ₀ = ℵ₀ :=
    Cardinal.add_eq_right (le_refl _) (le_of_lt (Cardinal.natCast_lt_aleph0 (n := arity)))
  have hpow' : χ ^ ((arity : Cardinal.{u}) + ℵ₀) = χ := by
    rw [hsum]
    exact hpow
  let s : Set Cardinal.{u} := {ε | χ < (2 : Cardinal.{u}) ^ ε ∧ ε ≤ χ}
  have hs : s.Nonempty := ⟨χ, cantor χ, le_rfl⟩
  let ε : Cardinal.{u} := WellFounded.min wellFounded_lt s hs
  have hmem : ε ∈ s := WellFounded.min_mem wellFounded_lt s hs
  have hshort : ∀ δ : Cardinal.{u}, δ < ε → (2 : Cardinal.{u}) ^ δ ≤ χ := by
    intro δ hδ
    by_contra hgt
    have hlt : χ < (2 : Cardinal.{u}) ^ δ := not_le.mp hgt
    have hδle : δ ≤ χ := le_of_lt (hδ.trans_le hmem.2)
    exact WellFounded.notMem_of_lt_min (wf := wellFounded_lt) (hs := hs) hδ ⟨hlt, hδle⟩
  have hfit : (2 : Cardinal.{u}) ^ ε < μ :=
    (power_le_power_left two_ne_zero hmem.2).trans_lt (hμ.isStrongPrelimit hχμ)
  refine ⟨{
    arity := arity
    χ := χ
    ε := ε
    chi_inf := le_of_lt hχbig
    chi_pow := hpow'
    chi_lt := hχμ
    eps_le := hmem.2
    tall := hmem.1
    fit := hfit
    short := hshort
  }, rfl⟩

/-- Images of `f`, in one pointed system, over a parameter tuple of size at most `χ`. -/
structure OrbitFamily (D : MinimalData K) (μ : Cardinal.{u}) (sc : TreeScale μ) where
  U : GeometricSystem K n L
  PU : U.IsPointed D
  uniform : U.UniformAt μ
  ι : Type u
  param : ParamTuple U ι
  paramCard : #ι ≤ sc.χ
  label : Fin sc.arity → Finset (Fin n)
  active : ∀ i, label i ∈ L
  Branch : Type u
  image : Branch → MarkTuple U sc.arity label

/-- Uniqueness of finite jointly fresh types over a pointed base, at one level. -/
abbrev FreshUniqueness (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) {n : ℕ} {L : Set (Finset (Fin n))} (μ : Cardinal.{u}) : Prop :=
  ∀ (X Y0 Y1 : GeometricSystem K n L) (PX : X.IsPointed D) (P0 : Y0.IsPointed D)
    (P1 : Y1.IsPointed D),
    X.UniformAt μ → Y0.UniformAt μ → Y1.UniformAt μ →
    ∀ (f0 : GeometricArrow K X Y0) (f1 : GeometricArrow K X Y1),
      f0.IsPointed PX P0 → f1.IsPointed PX P1 →
      ∀ (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
        (b0 : ∀ i, (Y0.vertex (labs i)).carrier)
        (b1 : ∀ i, (Y1.vertex (labs i)).carrier),
        JointlyFreshIndexed f0 labs hlabs b0 →
        JointlyFreshIndexed f1 labs hlabs b1 →
        SamePointedGeometricType D P0 P1 f0 f1 labs b0 b1

/-- A separated family larger than the orbit cover is impossible. Symmetry and transitivity
turn the cover into an injection from the branches into a set of size at most `χ`. -/
theorem orbitFamily_overflow {D : MinimalData K} {μ : Cardinal.{u}} {sc : TreeScale μ}
    (F : OrbitFamily (K := K) (n := n) (L := L) D μ sc)
    (hcard : #F.Branch = (2 : Cardinal.{u}) ^ sc.ε)
    (hsep : ∀ b1 b2, b1 ≠ b2 →
      ¬ SameOrbit F.PU F.param sc.arity F.label (F.image b1) (F.image b2))
    (hcov : ∃ reps : Set F.Branch, #reps ≤ sc.χ ∧ ∀ b, ∃ r, r ∈ reps ∧
      SameOrbit F.PU F.param sc.arity F.label (F.image b) (F.image r))
    (heq : (∀ a b, SameOrbit F.PU F.param sc.arity F.label a b →
        SameOrbit F.PU F.param sc.arity F.label b a) ∧
      (∀ a b c, SameOrbit F.PU F.param sc.arity F.label a b →
        SameOrbit F.PU F.param sc.arity F.label b c →
        SameOrbit F.PU F.param sc.arity F.label a c)) : False := by
  classical
  obtain ⟨reps, hreps, hcover⟩ := hcov
  let φ : F.Branch → reps := fun b =>
    ⟨Classical.choose (hcover b), (Classical.choose_spec (hcover b)).1⟩
  have hinj : Function.Injective φ := by
    intro b1 b2 h
    have hb1 := Classical.choose_spec (hcover b1)
    have hb2 := Classical.choose_spec (hcover b2)
    have hr : Classical.choose (hcover b1) = Classical.choose (hcover b2) :=
      congrArg Subtype.val h
    have horb : SameOrbit F.PU F.param sc.arity F.label (F.image b1) (F.image b2) := by
      have h1 := hb1.2
      rw [hr] at h1
      exact heq.2 _ _ _ h1 (heq.1 _ _ hb2.2)
    by_contra hne
    exact hsep b1 b2 hne horb
  have hle : (2 : Cardinal.{u}) ^ sc.ε ≤ sc.χ := by
    have hbr : #F.Branch ≤ #reps := Cardinal.mk_le_of_injective hinj
    rw [hcard] at hbr
    exact hbr.trans hreps
  exact not_lt_of_ge hle sc.tall

end
end AEC
