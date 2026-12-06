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

/-- Two marks in `U` lie in the same orbit over the parameter tuple `c` when a pointed
automorphism of `U` fixes `c` and carries one mark to the other. This is the orbit relation
to which Lemma 6.1 is applied inside `G_L`. -/
def SameOrbit {D : MinimalData K} {U : GeometricSystem K n L} (PU : U.IsPointed D)
    {ι : Type u} (c : ParamTuple U ι) (len : ℕ) (label : Fin len → Finset (Fin n))
    (a b : MarkTuple U len label) : Prop :=
  ∃ g : GeometricArrow K U U,
    g.IsPointed PU PU ∧
    (∀ t, Function.Bijective (g.onVertex t)) ∧
    (∀ i, g.onVertex (c.label i) (c.val i) = c.val i) ∧
    (∀ i, g.onVertex (label i) (a.val i) = b.val i)

theorem SameOrbit.refl {D : MinimalData K} {U : GeometricSystem K n L} (PU : U.IsPointed D)
    {ι : Type u} (c : ParamTuple U ι) (len : ℕ) (label : Fin len → Finset (Fin n))
    (a : MarkTuple U len label) : SameOrbit PU c len label a a := by
  refine ⟨GeometricArrow.refl U, GeometricArrow.refl_isPointed PU,
    fun t => GeometricArrow.refl_bijective U t, ?_, ?_⟩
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
