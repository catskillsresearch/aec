module

public import AEC.Section12.ResultsSupport
public import AEC.Section12.PrescribedBoundaryIso
public import AEC.Section12.StepOfShape

/-!
# Branch worlds and the reference chain

- result: Lemma 12.3 (Joint boundary comparisons), branch worlds and reference chain
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:119-132
- step: definition: a binary tree of branch worlds C_η (η ∈ ≤ϵ2) and an increasing reference chain (R_i : i ≤ ϵ) in G_L on a, all at level µ, starting at X⁻ with the identity boundary map; each branch world carries a copy f_η of f and a prescribed boundary isomorphism b_η : ∂C_η ≃ ∂R_i (eq. (14)) commuting with the inclusions; reference steps R_i → R_{i+1} are steps of shape Q; at each splitting node the two copies of its upper test have the same reference image.
- excerpt: aec.tex 4698 "We construct a binary tree of branch worlds $ C_{η}$ in $ G_{L},$ for η ∈ ≤ϵ2, and a single increasing reference chain $ (R_{i}: i ≤$ ϵ) in that scheme. All these objects have level µ. A branch world carries a copy $ f_{η}$ of f. For every node η of length i the invariant also includes a prescribed isomorphism $ b_{η}: ∂C_{η} ≃ ∂R_{i}.$ (14) Along a branch, these boundary maps commute with the inclusions into later branch and reference worlds. At each splitting node, the two new copies of its upper test d have the same image in the next reference boundary. Those images will be retained at all later stages."; 4706 "Start with $ C_{∅} = R_{0} = X^{-}$ and the identity boundary map. ... Choose a reference step $ R_{i} → R_{i+1}$ of shape Q."
- note: INTERPRETATION (Dec 15): a node η of length i ≤ ϵ is a function `Set.Iio i → Bool` on ordinals; ∂C ≃ ∂R is a prescribed boundary isomorphism (Definition 12.1, `PrescribedBoundaryIso`) of the two (n-axis, in Lean) systems; the start C_∅ = R_0 = X⁻ is recorded as equalities of systems with the copy f_∅ = f and b_∅ the identity (as `HEq` across those equalities). The upper test at a splitting node is an occurrence-tagged list (faces `testFace`, entries `test`) in the proper vertices of the two children. Their opposite comparisons with f_η are part of the successor step of the proof, not of the invariant (14).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- The root has length `0 ≤ ϵ`. -/
theorem branchRoot_le (ϵ : Ordinal.{u}) : (0 : Ordinal.{u}) ≤ ϵ := zero_le

/-- The restriction `η ↾ i` of a node `η` of length `j ≥ i`. -/
def branchRestrict {i j : Ordinal.{u}} (hij : i ≤ j) (η : Set.Iio j → Bool) : Set.Iio i → Bool :=
  fun x => η ⟨x.1, lt_of_lt_of_le x.2 hij⟩

/-- The child `η⌢c` of a node `η` of length `i`. -/
noncomputable def branchSnoc {i : Ordinal.{u}} (η : Set.Iio i → Bool) (c : Bool) :
    Set.Iio (Order.succ i) → Bool :=
  fun x => if h : x.1 < i then η ⟨x.1, h⟩ else c

/-- **The tree of branch worlds and the reference chain** (aec.tex 4698–4706, invariant (14)), for
a list `f` of the top of `X`, upper tests indexed by `β`, in the shape `L` on `n` axes, steps of
shape `Q`, level `μ` and height `ϵ`. -/
structure BranchTree (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K) {n : ℕ}
    (L Q : Set (Finset (Fin n))) (μ : Cardinal.{u}) (ϵ : Ordinal.{u}) {α : Type u} (β : Type u)
    (X : GeometricSystem K n L) (f : α → (X.vertex Finset.univ).carrier) where
  /-- The branch world `C_η` at a node `η` of length `i ≤ ϵ`. -/
  C : ∀ i : Ordinal.{u}, i ≤ ϵ → (Set.Iio i → Bool) → GeometricSystem K n L
  /-- The reference world `R_i`. -/
  R : ∀ i : Ordinal.{u}, i ≤ ϵ → GeometricSystem K n L
  PC : ∀ i hi η, (C i hi η).IsPointed D
  PR : ∀ i hi, (R i hi).IsPointed D
  C_uniform : ∀ i hi η, (C i hi η).UniformAt μ
  R_uniform : ∀ i hi, (R i hi).UniformAt μ
  /-- Inclusions along a branch. -/
  incC : ∀ {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j ≤ ϵ) (η : Set.Iio j → Bool),
    GeometricArrow K (C i (hij.trans hj) (branchRestrict hij η)) (C j hj η)
  /-- Inclusions of the reference chain. -/
  incR : ∀ {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j ≤ ϵ),
    GeometricArrow K (R i (hij.trans hj)) (R j hj)
  incC_pointed : ∀ {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j ≤ ϵ) (η : Set.Iio j → Bool),
    GeometricArrow.IsPointed (PC i (hij.trans hj) (branchRestrict hij η)) (PC j hj η)
      (incC hij hj η)
  incR_pointed : ∀ {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j ≤ ϵ),
    GeometricArrow.IsPointed (PR i (hij.trans hj)) (PR j hj) (incR hij hj)
  /-- Reference steps are steps of shape `Q`. -/
  R_step : ∀ (i : Ordinal.{u}) (hi : Order.succ i ≤ ϵ),
    (incR (Order.le_succ i) hi).IsStepOfShape Q μ
  /-- The copy `f_η` of `f`. -/
  copyF : ∀ i hi η, α → ((C i hi η).vertex Finset.univ).carrier
  copyF_inc : ∀ {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j ≤ ϵ) (η : Set.Iio j → Bool) (a : α),
    (incC hij hj η).onVertex Finset.univ (copyF i (hij.trans hj) (branchRestrict hij η) a) =
      copyF j hj η a
  /-- The boundary maps `b_η : ∂C_η ≃ ∂R_i` (14). -/
  b : ∀ i hi η, PrescribedBoundaryIso K (C i hi η) (R i hi)
  b_pointed : ∀ i hi η, (b i hi η).IsPointed (PC i hi η) (PR i hi)
  /-- Along a branch the boundary maps commute with the inclusions. -/
  b_comm : ∀ {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j ≤ ϵ) (η : Set.Iio j → Bool)
    (s : Finset (Fin n)) (hs : s ≠ Finset.univ)
    (x : ((C i (hij.trans hj) (branchRestrict hij η)).vertex s).carrier),
    (b j hj η).onFace s hs ((incC hij hj η).onVertex s x) =
      (incR hij hj).onVertex s ((b i (hij.trans hj) (branchRestrict hij η)).onFace s hs x)
  /-- The faces of the upper test at a splitting node. -/
  testFace : ∀ (i : Ordinal.{u}), Order.succ i ≤ ϵ → (Set.Iio i → Bool) → β →
    {s : Finset (Fin n) // s ≠ Finset.univ}
  /-- The two copies of the upper test, in the two children. -/
  test : ∀ (i : Ordinal.{u}) (hi : Order.succ i ≤ ϵ) (η : Set.Iio i → Bool) (c : Bool) (j : β),
    ((C (Order.succ i) hi (branchSnoc η c)).vertex (testFace i hi η j).1).carrier
  /-- The two copies have the same image in the next reference boundary. -/
  test_same : ∀ (i : Ordinal.{u}) (hi : Order.succ i ≤ ϵ) (η : Set.Iio i → Bool) (j : β),
    (b _ hi (branchSnoc η false)).onFace _ (testFace i hi η j).2 (test i hi η false j) =
      (b _ hi (branchSnoc η true)).onFace _ (testFace i hi η j).2 (test i hi η true j)
  /-- The start `C_∅ = R_0 = X⁻`. -/
  C_root : ∀ η, C 0 (branchRoot_le ϵ) η = X
  R_root : R 0 (branchRoot_le ϵ) = X
  copyF_root : ∀ η (a : α), HEq (copyF 0 (branchRoot_le ϵ) η a) (f a)
  /-- The identity boundary map at the root. -/
  b_root : ∀ η (s : Finset (Fin n)) (hs : s ≠ Finset.univ)
    (x : ((C 0 (branchRoot_le ϵ) η).vertex s).carrier), HEq ((b 0 (branchRoot_le ϵ) η).onFace s hs x) x

end
end AEC
