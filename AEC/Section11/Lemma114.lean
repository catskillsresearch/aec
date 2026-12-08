module

public import AEC.Section11.PointedSystem
public import AEC.Section10.PointMatroid

/-!
# Lemma 11.4: replacement and extension of relative bases

aec.tex 4354–4356: "Lemma 11.4 (Replacement and extension of relative bases). Suppose X is a
geometric system. For each active s, choose any basis B_s of P(X_s) over D_s(X). Then the B_s
form a witnessing partition for X. A componentwise strong system embedding is an arrow precisely
when it preserves the relative independence in Definition 11.1. For an arrow, every witnessing
partition of its domain extends to one of its codomain."

Definition 11.1 (4338): "An arrow X → Y is a commuting family of pointed strong embeddings for
which a witnessing partition for X extends to a witnessing partition for Y. Equivalently, after
identifying X with its image, each finite tuple from P(X_t) independent over D_t(X) remains
independent over D_t(Y)."

**Interpretation, not a repair of the English proof (Dec 8).** "Independent over D_t(X)" is the
relative independence of the pregeometry of Theorem 10.5 (4026): a set `F ⊆ P(X_t)` disjoint from
the flat `D_t(X)` such that every finite part of `F` together with any finite independent part of
`D_t(X)` is independent (`GeometricSystem.IndepOver`). A basis of `P(X_s)` over `D_s(X)` is a
relatively independent set spanning `P(X_s)` together with `D_s(X)` (`IsRelBasis`). Independence
is computed at the vertex; Theorem 10.5(2) (strong maps over M₀ preserve and reflect independence)
makes this the same as computing in the top model (4340 "All closures and independence assertions
are computed in a common containing pointed model"). The clauses are stated for pointed systems
whose vertices have size at least λ₀, the standing threshold of Section 11 (4316 "All model sizes
exceed the threshold of Corollary 10.10").
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}

/-- `F ⊆ P(X_t)` is independent over `D_t(X)` (Definition 11.1, aec.tex 4338). -/
def GeometricSystem.IndepOver (X : GeometricSystem K n L) (t : Finset (Fin n))
    (F : Set (X.vertex t).carrier) : Prop :=
  F ⊆ X.inP t ∧ Disjoint F (RelativeSpan K X t) ∧
    ∀ G ⊆ F, G.Finite → ∀ J ⊆ RelativeSpan K X t, J.Finite → X.indep t J → X.indep t (G ∪ J)

/-- `B` is a basis of `P(X_t)` over `D_t(X)` (Lemma 11.4, aec.tex 4356). -/
def GeometricSystem.IsRelBasis (X : GeometricSystem K n L) (t : Finset (Fin n))
    (B : Set (X.vertex t).carrier) : Prop :=
  X.IndepOver t B ∧ X.inP t = PointClosureOf (X.indep t) (B ∪ RelativeSpan K X t)

/-- The family `R` with its piece at `s` replaced by `B` (Lemma 11.4 proof, aec.tex 4360
"Replacing H_s by any basis of the same flat over its lower span"). -/
def GeometricSystem.replacePiece (X : GeometricSystem K n L)
    (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) (s : Finset (Fin n))
    (B : Set (X.vertex s).carrier) : ∀ u, u ∈ L → Set (X.vertex u).carrier :=
  fun u hu => if h : u = s then (by subst h; exact B) else R u hu

/-- A componentwise strong system embedding of pointed systems (aec.tex 4356 "A componentwise
strong system embedding"): commuting pointed strong embeddings at every vertex. -/
structure PointedSystemEmb {D : MinimalData K} {X Y : GeometricSystem K n L}
    (PX : X.IsPointed D) (PY : Y.IsPointed D) where
  onVertex : ∀ t, Language.Embedding K.τ (X.vertex t).carrier (Y.vertex t).carrier
  onVertex_strong : ∀ t, K.Strong (onVertex t)
  comm : ∀ {s t : Finset (Fin n)} (h : s ⊆ t),
    (onVertex t).comp (X.le h) = (Y.le h).comp (onVertex s)
  pointed : ∀ t, (onVertex t).comp (PX.copy t) = PY.copy t

/-- The embedding is an arrow (Definition 11.1, 4338): a witnessing partition for `X` extends to a
witnessing partition for `Y` (the `extends_witness` field of `PointedSystemMap`). -/
def PointedSystemEmb.IsArrow {D : MinimalData K} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} (f : PointedSystemEmb PX PY) : Prop :=
  ∃ (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) (Q : ∀ s, s ∈ L → Set (Y.vertex s).carrier),
    X.IsWitnessingPartition R ∧ Y.IsWitnessingPartition Q ∧
      ∀ s (hs : s ∈ L), f.onVertex s '' R s hs ⊆ Q s hs

/-- The embedding preserves relative independence (Definition 11.1, 4338 "each finite tuple from
P(X_t) independent over D_t(X) remains independent over D_t(Y)"). -/
def PointedSystemEmb.PreservesRelIndep {D : MinimalData K} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} (f : PointedSystemEmb PX PY) : Prop :=
  ∀ t (F : Set (X.vertex t).carrier), F.Finite → X.IndepOver t F →
    Y.IndepOver t (f.onVertex t '' F)

/-- The underlying embedding of an arrow of `G_L`. -/
def PointedSystemMap.toEmb {D : MinimalData K} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} (f : PointedSystemMap PX PY) :
    PointedSystemEmb PX PY where
  onVertex := f.onVertex
  onVertex_strong := f.onVertex_strong
  comm := f.comm
  pointed := f.pointed

/-- All vertices have size at least `λ₀` (aec.tex 4316 "All model sizes exceed the threshold"). -/
def GeometricSystem.LargeVertices (D : MinimalData K) (X : GeometricSystem K n L) : Prop :=
  ∀ t, D.lam0 ≤ Model.card (X.vertex t)

/-- Lemma 11.4, first assertion (aec.tex 4356): relative bases form a witnessing partition. -/
def Lemma114Replace (D : MinimalData K) (n : ℕ) (L : Set (Finset (Fin n))) : Prop :=
  ∀ (X : GeometricSystem K n L) (PX : X.IsPointed D), X.LargeVertices D →
    ∀ B : ∀ s, s ∈ L → Set (X.vertex s).carrier, (∀ s (hs : s ∈ L), X.IsRelBasis s (B s hs)) →
      X.IsWitnessingPartition B

/-- Lemma 11.4, second assertion (aec.tex 4356): "A componentwise strong system embedding is an
arrow precisely when it preserves the relative independence in Definition 11.1." -/
def Lemma114Criterion (D : MinimalData K) (n : ℕ) (L : Set (Finset (Fin n))) : Prop :=
  ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
    X.LargeVertices D → Y.LargeVertices D →
    ∀ f : PointedSystemEmb PX PY, f.IsArrow ↔ f.PreservesRelIndep

/-- Lemma 11.4, third assertion (aec.tex 4356): "For an arrow, every witnessing partition of its
domain extends to one of its codomain." -/
def Lemma114Extend (D : MinimalData K) (n : ℕ) (L : Set (Finset (Fin n))) : Prop :=
  ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
    X.LargeVertices D → Y.LargeVertices D →
    ∀ (f : PointedSystemMap PX PY) (R : ∀ s, s ∈ L → Set (X.vertex s).carrier),
      X.IsWitnessingPartition R →
      ∃ Q : ∀ s, s ∈ L → Set (Y.vertex s).carrier, Y.IsWitnessingPartition Q ∧
        ∀ s (hs : s ∈ L), f.onVertex s '' R s hs ⊆ Q s hs

/-- A piece-preserving arrow carries pieces into pieces and relative spans into relative spans
(the former statement of `lemma_11_4`). -/
theorem GeometricArrow.image_relativeSpan (K : AbstractElementaryClass.{u}) {n : ℕ} {L : Set (Finset (Fin n))}
    (X Y : GeometricSystem K n L) (f : GeometricArrow K X Y) :
    (∀ s (hs : s ∈ L), f.onVertex s '' X.piece s hs ⊆ Y.piece s hs) ∧
    ∀ t, f.onVertex t '' RelativeSpan K X t ⊆ RelativeSpan K Y t := by
  refine ⟨f.extends_piece, ?_⟩
  intro t y hy
  obtain ⟨x, hx, rfl⟩ := hy
  -- Pieces extend, so lower piece-spans map into the corresponding lower spans of `Y`.
  have lower_image : ∀ u, f.onVertex u '' X.lower u ⊆ Y.lower u := by
    intro u z hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨s, hs, hsu, v, hv, rfl⟩ := hw
    refine ⟨s, hs, hsu, f.onVertex s v, f.extends_piece s hs ⟨v, hv, rfl⟩, ?_⟩
    exact (DFunLike.congr_fun (f.comm hsu) v).symm
  -- Hence `inP` maps, by transporting finite independence along the arrow.
  have inP_image : ∀ u, f.onVertex u '' X.inP u ⊆ Y.inP u := by
    intro u z hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hw' : w ∈ PointClosureOf (X.indep u) (X.lower u) := by
      simpa [X.span_lower u] using hw
    have hcl : f.onVertex u w ∈
        PointClosureOf (Y.indep u) (f.onVertex u '' X.lower u) :=
      PointClosureOf.image (f.onVertex u) (f.onVertex u).injective (f.indep_image u) hw'
    have hsub : f.onVertex u '' X.lower u ⊆ Y.lower u := lower_image u
    rw [Y.span_lower u]
    simp only [PointClosureOf, Set.mem_ofPred] at hcl ⊢
    exact ⟨hcl.1, InClosure.mono hsub hcl.2⟩
  -- Relative-span generators are images of lower `inP`s; they map by `comm` and `inP_image`.
  have hpt : X.indep t {x} ∧ InClosure (X.indep t)
      {y | ∃ r, ∃ hrt : r ⊂ t, ∃ z, z ∈ X.inP r ∧ X.le (le_of_lt hrt) z = y} x := by
    simpa [RelativeSpan, PointClosureOf] using hx
  have himg : f.onVertex t x ∈ PointClosureOf (Y.indep t)
      (f.onVertex t ''
        {y | ∃ r, ∃ hrt : r ⊂ t, ∃ z, z ∈ X.inP r ∧ X.le (le_of_lt hrt) z = y}) :=
    PointClosureOf.image (f.onVertex t) (f.onVertex t).injective (f.indep_image t)
      (by simpa [PointClosureOf] using hpt)
  simp only [PointClosureOf, Set.mem_ofPred] at himg
  refine ⟨himg.1, InClosure.mono ?_ himg.2⟩
  intro z hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨r, hrt, v, hv, rfl⟩ := hw
  refine ⟨r, hrt, f.onVertex r v, inP_image r ⟨v, hv, rfl⟩, ?_⟩
  exact (DFunLike.congr_fun (f.comm (le_of_lt hrt)) v).symm

end
end AEC
