module

public import AEC.Section5.WorkingScheme
public import AEC.Section5.PackageClauses
public import AEC.Section5.EligibleSubclass
public import AEC.Section7.AllDominated
public import AEC.Section7.GeneralVocabulary
public import AEC.Section7.Primness

@[expose] public section

/-!
# Proposition 7.5 for a general ordinary working scheme — English proof leaves

English (aec.tex 2900–2904). The top theorem `general_proposition_7_5` is the sorry-free
assembly of these leaves (shared closed tail, then the three clauses). Each leaf is a board tip.

* `general_75_closed_tail` — one sufficiently closed eligible tail inside `T5`.
* `general_75_place` — one saturation / isolation step of the ω-exhaustion (clause 1 proof).
* `general_75_embed` — clause 1 (incl. prescribed bounded match rider) on a given closed tail.
* `general_75_iso` — clause 2 back-and-forth (incl. prescribed match rider) on that tail.
* `general_75_product_free` — clause 3 via Lemma 7.2 / testing on that tail.

Hypothesis `IsOrdinaryScheme W`: structural isomorphism = vertexwise bijectivity (English unmarked
schemes; excludes adversarial strengthenings of `IsStructIso`).

`general_75_place` is **same-level** (ν = μ): port of `infra_75_place` on Path-A packaging
`W = C.P.scheme` (`oneVertexShape`), with objects and arrows read on `C.P.scheme`.
-/

universe u

open Cardinal FirstOrder

namespace AEC

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Leaf: closed levels for Prop 7.5.** English “sufficiently closed eligible level”: a tail of
`T5` closed enough for the three clauses (wide bound in `σ`, recursion / amalgamation package). -/
theorem general_75_closed_tail (W : WorkingScheme K S) (_hW : IsWorkingPackage W)
    (_hord : IsOrdinaryScheme W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (_σ : Cardinal.{u}) (_hσ : ℵ₀ ≤ σ) :
    ∃ T, ∃ _hT : Tail W.eligible T, T ⊆ T5 :=
  ⟨T5, ⟨hT5.1, hT5.2.1⟩, Set.Subset.rfl⟩

/-- **Leaf: one place/saturation step** (same level ν = μ). -/
theorem general_75_place {W : WorkingScheme K oneVertexShape} (_hW : IsWorkingPackage W)
    (_hord : IsOrdinaryScheme W) [CategoricalUnbounded K]
    {μ : Cardinal.{u}} {T5 : Set Cardinal.{u}} (hT5 : EligibleSubclass W.eligible T5)
    (C : General.LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ)
    (_hPack : W = C.P.scheme) {hμ : μ ∈ C.P.eligible}
    {X Y N : C.P.scheme.Object μ hμ}
    (incl : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ X)
      (C.P.scheme.asSystem hμ Y))
    (hincl : C.P.scheme.permitted (X := X) (Y := Y) incl)
    (f : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ X)
      (C.P.scheme.asSystem hμ N))
    (hf : C.P.scheme.permitted (X := X) (Y := N) f)
    {bIdx γ δ : Type u}
    (b : bIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y))
    (b' : bIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ N))
    (c : γ → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y))
    (c' : γ → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ N))
    (s : δ → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y))
    (hγ : #(bIdx ⊕ γ) < μ) (hδ : #δ < μ)
    (hGal : SameGaloisType
      (asTuple incl hincl (seqJoint b c))
      (⟨μ, hμ, N, f, hf, bIdx ⊕ γ, seqJoint b' c'⟩ :
          TupleOver K oneVertexShape C.P.scheme hμ X)
      (Equiv.refl _) (Equiv.refl _))
    (hIso : IsRelativelyIsolated (uIdx := bIdx) (cIdx := δ)
      (asTuple incl hincl (seqJoint b s)) (Equiv.refl (bIdx ⊕ δ))) :
    ∃ s' : δ → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ N),
      SameGaloisType
        (asTuple incl hincl (seqJoint b s))
        (⟨μ, hμ, N, f, hf, bIdx ⊕ δ, seqJoint b' s'⟩ :
            TupleOver K oneVertexShape C.P.scheme hμ X)
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  have hGalB : SameGaloisType (asTuple incl hincl b) (asTuple f hf b')
      (Equiv.refl bIdx) (Equiv.refl bIdx) := by
    rcases hGal with ⟨ρ, hρ, top, fY, fN, hY, hN, hcomm, hval⟩
    exact ⟨ρ, hρ, top, fY, fN, hY, hN, hcomm, fun i => hval (Sum.inl i)⟩
  have hseq_s : seqJoint b (fun k => Y.occ (s k).2) = seqJoint b s := by
    funext i
    cases i with
    | inl _ => rfl
    | inr k =>
      simp [seqJoint, SMObject.val, oneVertexVal]
      exact (SMObject.occ_val Y (s k)).symm
  have hIsoC : IsRelativelyIsolated (uIdx := bIdx) (cIdx := δ)
      (asTuple incl hincl (seqJoint b (fun k => Y.occ (s k).2)))
      (Equiv.refl (bIdx ⊕ δ)) := by rw [hseq_s]; exact hIso
  have hseq_c : seqJoint b (fun j => Y.occ (c j).2) = seqJoint b c := by
    funext i
    cases i with
    | inl _ => rfl
    | inr j =>
      simp [seqJoint, SMObject.val, oneVertexVal]
      exact (SMObject.occ_val Y (c j)).symm
  have hseq_c' : seqJoint b' (fun j => N.occ (c' j).2) = seqJoint b' c' := by
    funext i
    cases i with
    | inl _ => rfl
    | inr j =>
      simp [seqJoint, SMObject.val, oneVertexVal]
      exact (SMObject.occ_val N (c' j)).symm
  have hGal' : SameGaloisType (asTuple incl hincl (seqJoint b c)) (asTuple f hf (seqJoint b' c'))
      (Equiv.refl _) (Equiv.refl _) := by simpa [asTuple] using hGal
  have hGalC : SameGaloisType
      (asTuple incl hincl (seqJoint b (fun j => Y.occ (c j).2)))
      (asTuple f hf (seqJoint b' (fun j => N.occ (c' j).2)))
      (Equiv.refl _) (Equiv.refl _) := by
    rw [hseq_c, hseq_c']
    exact hGal'
  obtain ⟨s'C, hG, _⟩ :=
    infra_75_place hμ incl hincl f hf b b'
      (fun j => (c j).2) (fun j => (c' j).2) (fun k => (s k).2) hγ hδ hGalB hGalC hIsoC
  have hseq_s' : seqJoint b' (fun k => N.occ (s'C k)) =
      seqJoint b' (fun k => ⟨PUnit.unit, s'C k⟩) := by
    funext i
    cases i with
    | inl _ => rfl
    | inr k => rfl
  refine ⟨fun k => ⟨PUnit.unit, s'C k⟩, ?_⟩
  rw [hseq_s, hseq_s'] at hG
  exact hG

/-- **Leaf: clause 1** on a shared closed tail (English: embed `Y → N` over `X` sending `b` to `b'`,
including a prescribed bounded tuple match). Built by ω-exhaustion using `general_75_place`,
then Def 5.2(4). -/
theorem general_75_embed (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (hord : IsOrdinaryScheme W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T) (hsub : T ⊆ T5) :
    ∀ μ (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
      (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
      (hincl : W.permitted (X := X) (Y := Y) incl) {bIdx : Type u}
      (b : bIdx → Occurrence K S (W.asSystem _ Y)),
      #bIdx ≤ σ → #bIdx < μ → AllDominated incl hincl bIdx b →
      (∀ ν (hν : ν ∈ W.eligible) (N : W.Object ν hν)
        (f : SystemArrow K S (W.asSystem _ X) (W.asSystem hν N))
        (hf : W.permitted (X := X) (Y := N) f)
        (b' : bIdx → Occurrence K S (W.asSystem hν N)),
        μ ≤ ν →
        SameGaloisType (asTuple incl hincl b) (⟨ν, hν, N, f, hf, bIdx, b'⟩ :
            TupleOver K S W (Tail.mem hT hμ) X)
          (Equiv.refl bIdx) (Equiv.refl bIdx) →
        ∃ g : SystemArrow K S (W.asSystem _ Y) (W.asSystem hν N),
          W.permitted (X := Y) (Y := N) g ∧
          SystemArrow.comp incl g = f ∧
          ∀ i, g.mapOcc (b i) = b' i) ∧
      (∀ {xIdx : Type u} (x : xIdx → Occurrence K S (W.asSystem _ Y)),
        #xIdx < μ →
        ∀ ν (hν : ν ∈ W.eligible) (N : W.Object ν hν)
          (f : SystemArrow K S (W.asSystem _ X) (W.asSystem hν N))
          (hf : W.permitted (X := X) (Y := N) f)
          (b' : bIdx → Occurrence K S (W.asSystem hν N))
          (x' : xIdx → Occurrence K S (W.asSystem hν N)),
          μ ≤ ν →
          SameGaloisType (asTuple incl hincl (seqJoint b x))
            (⟨ν, hν, N, f, hf, bIdx ⊕ xIdx, seqJoint b' x'⟩ :
              TupleOver K S W (Tail.mem hT hμ) X)
            (Equiv.refl _) (Equiv.refl _) →
          ∃ g : SystemArrow K S (W.asSystem _ Y) (W.asSystem hν N),
            W.permitted (X := Y) (Y := N) g ∧
            SystemArrow.comp incl g = f ∧
            (∀ i, g.mapOcc (b i) = b' i) ∧
            ∀ j, g.mapOcc (x j) = x' j) := by
  sorry

/-- **Leaf: clause 2** on a shared closed tail (English: two all-dominated objects are isomorphic
over the data, including a prescribed bounded match). Back-and-forth form of clause 1. -/
theorem general_75_iso (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (hord : IsOrdinaryScheme W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T) (hsub : T ⊆ T5) :
    ∀ μ (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
      (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
      (hincl : W.permitted (X := X) (Y := Y) incl) {bIdx : Type u}
      (b : bIdx → Occurrence K S (W.asSystem _ Y)),
      #bIdx ≤ σ → #bIdx < μ → AllDominated incl hincl bIdx b →
      (∀ (Y₂ : W.Object μ (Tail.mem hT hμ))
        (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
        (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
        (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂)),
        AllDominated incl₂ hincl₂ bIdx b₂ →
        SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
          (Equiv.refl bIdx) (Equiv.refl bIdx) →
        ∃ φ : SystemArrow K S (W.asSystem _ Y) (W.asSystem _ Y₂),
          W.IsStructIso (X := Y) (Y := Y₂) φ ∧
          SystemArrow.comp incl φ = incl₂ ∧
          ∀ i, φ.mapOcc (b i) = b₂ i) ∧
      (∀ {xIdx : Type u} (x : xIdx → Occurrence K S (W.asSystem _ Y)),
        #xIdx < μ →
        ∀ (Y₂ : W.Object μ (Tail.mem hT hμ))
          (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
          (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
          (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
          (x₂ : xIdx → Occurrence K S (W.asSystem _ Y₂)),
          AllDominated incl₂ hincl₂ bIdx b₂ →
          SameGaloisType (asTuple incl hincl (seqJoint b x)) (asTuple incl₂ hincl₂ (seqJoint b₂ x₂))
            (Equiv.refl _) (Equiv.refl _) →
          ∃ φ : SystemArrow K S (W.asSystem _ Y) (W.asSystem _ Y₂),
            W.IsStructIso (X := Y) (Y := Y₂) φ ∧
            SystemArrow.comp incl φ = incl₂ ∧
            (∀ i, φ.mapOcc (b i) = b₂ i) ∧
            ∀ j, φ.mapOcc (x j) = x₂ j) := by
  sorry

/-- **Leaf: clause 3** on a shared closed tail (English: product with `b` over `X` ⇒ `tp(x/Y)` free
from `X`). Uses Lemma 7.2 on each bounded test from `Y`, then the testing theorem. -/
theorem general_75_product_free (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (hord : IsOrdinaryScheme W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T) (hsub : T ⊆ T5) :
    ∀ μ (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
      (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
      (hincl : W.permitted (X := X) (Y := Y) incl) {bIdx : Type u}
      (b : bIdx → Occurrence K S (W.asSystem _ Y)),
      #bIdx ≤ σ → #bIdx < μ → AllDominated incl hincl bIdx b →
      ∀ x : TupleOver K S W (Tail.mem hT hμ) Y, x.ν = μ → #x.idx ≤ σ →
        General.IsProductTied (x.restrict incl hincl) (General.infra_75_markOver incl hincl x b)
          (General.infra_75_jointOver incl hincl x b) (Equiv.refl _) →
        General.IsTiedFree incl (x.restrict incl hincl) x (Equiv.refl _) := by
  sorry

end AEC
