module

public import AEC.Section9.ResultsSupport
public import AEC.Section9.infra_9_1_remaining
public import AEC.Section9.infra_9_2_remaining
public import AEC.Section9.infra_9_3_remaining
public import AEC.Section9.infra_9_6_remaining
public import AEC.Section9.infra_9_7_remaining
public import AEC.Section9.infra_9_8_remaining

/-!
# Parent module (assemble + paper goals)

Hole tips are in separate `infra_*.lean` modules. Shared defs/setup live in
`ResultsSupport.lean`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_1_assemble {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S S' : SystemShape.{u}}
    (C : WorkingScheme K S) (D : WorkingScheme K S')
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D)
    (P : SchemeProjection C D) (hP : P.Comparison)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧ ∃ hT : Tail C.eligible T,
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx), #q.idx < μ →
        (SameGaloisType p.toFull q.toFull e (Equiv.refl _) ↔
          SameGaloisType p.toProj q.toProj e (Equiv.refl _))) ∧
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (q : TupleOver K S' D (P.levels (Tail.mem hT hμ)) (P.obj X)), #q.idx < μ →
        ∃ (p : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx),
          SameGaloisType p.toProj q e (Equiv.refl _)) ∧
      (∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T)
        (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
        (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
        (hf : C.permitted (X := X) (Y := Y) f)
        (p : P.RetainedOver (Tail.mem hT hμ) X) (q : P.RetainedOver (Tail.mem hT hν) Y)
        (e : p.idx ≃ q.idx), #q.idx < μ →
        (SameGaloisType p.toFull (q.toFull.restrict f hf) e (Equiv.refl _) ↔
          SameGaloisType p.toProj
            (TupleOver.restrict (P.arr X Y f hf) (P.arr_permitted X Y f hf) q.toProj)
            e (Equiv.refl _))) ∧
      (∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T), μ ≤ ν →
        ∀ (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
          (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
          (hf : C.permitted (X := X) (Y := Y) f)
          (p : P.RetainedOver (Tail.mem hT hμ) X) (q : P.RetainedOver (Tail.mem hT hν) Y)
          (e : p.idx ≃ q.idx), p.ν = μ → q.ν = ν → #p.idx < μ →
          (General.IsTiedFreeMixed f p.toFull q.toFull e ↔
            General.IsTiedFreeMixed (P.arr X Y f hf) p.toProj q.toProj e)) ∧
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q joint : P.RetainedOver (Tail.mem hT hμ) X)
        (e : p.idx ⊕ q.idx ≃ joint.idx), p.ν = μ → q.ν = μ → joint.ν = μ →
        #p.idx < μ → #q.idx < μ →
        (General.IsProductTied p.toFull q.toFull joint.toFull e ↔
          General.IsProductTied p.toProj q.toProj joint.toProj e)) := by
  have := infra_9_1_setup
  have := infra_9_1_main_construction
  have := infra_9_1_key_estimate
  have := infra_9_1_coherence
  have := infra_9_1_closure
  exact infra_9_1_remaining C D hC hD P hP T5 hT5
/-- **Proposition 9.1** (Type correspondence under projection). Let `P : C → D` forget some
components, both schemes working packages, `P` taking objects and arrows (including mixed) to
objects and arrows, and the diagram comparison holding on bounded retained tuples. At
sufficiently closed levels, restriction induces a bijection `tp_C(v/X) ↦ tp_D(v/PX)` on types of
bounded tuples in retained sorts, commuting with restriction, isomorphisms, and free lifting
along arrows (including mixed), and taking witnessed free products to their projected witnessed
free products. More precisely, for a Convention 5.3 subclass `T5`, the conclusions hold on a
refined tail `T` with `EligibleSubclass T5 T`: (1)-(2) give the type correspondence
(well-definedness, injectivity, and surjectivity); (3) states that it commutes with restriction;
(4) states mixed tied free lifts correspond when the base level is at most the target level and
the tuple arity is below the base level; (5) states tied witnessed binary products correspond.
The former untied `IsFreeLift` / `IsProduct` clauses were degenerate
(`fid_91_tied_free_lifts`); the faithful formulations are `General.IsTiedFreeMixed` and
`General.IsProductTied`. -/
theorem proposition_9_1 {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S S' : SystemShape.{u}}
    (C : WorkingScheme K S) (D : WorkingScheme K S')
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D)
    (P : SchemeProjection C D) (hP : P.Comparison)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧ ∃ hT : Tail C.eligible T,
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx), #q.idx < μ →
        (SameGaloisType p.toFull q.toFull e (Equiv.refl _) ↔
          SameGaloisType p.toProj q.toProj e (Equiv.refl _))) ∧
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (q : TupleOver K S' D (P.levels (Tail.mem hT hμ)) (P.obj X)), #q.idx < μ →
        ∃ (p : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx),
          SameGaloisType p.toProj q e (Equiv.refl _)) ∧
      (∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T)
        (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
        (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
        (hf : C.permitted (X := X) (Y := Y) f)
        (p : P.RetainedOver (Tail.mem hT hμ) X) (q : P.RetainedOver (Tail.mem hT hν) Y)
        (e : p.idx ≃ q.idx), #q.idx < μ →
        (SameGaloisType p.toFull (q.toFull.restrict f hf) e (Equiv.refl _) ↔
          SameGaloisType p.toProj
            (TupleOver.restrict (P.arr X Y f hf) (P.arr_permitted X Y f hf) q.toProj)
            e (Equiv.refl _))) ∧
      (∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T), μ ≤ ν →
        ∀ (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
          (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
          (hf : C.permitted (X := X) (Y := Y) f)
          (p : P.RetainedOver (Tail.mem hT hμ) X) (q : P.RetainedOver (Tail.mem hT hν) Y)
          (e : p.idx ≃ q.idx), p.ν = μ → q.ν = ν → #p.idx < μ →
          (General.IsTiedFreeMixed f p.toFull q.toFull e ↔
            General.IsTiedFreeMixed (P.arr X Y f hf) p.toProj q.toProj e)) ∧
      -- (4) witnessed free products project (`fid_91_free_products`)
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q joint : P.RetainedOver (Tail.mem hT hμ) X)
        (e : p.idx ⊕ q.idx ≃ joint.idx), p.ν = μ → q.ν = μ → joint.ν = μ →
        #p.idx < μ → #q.idx < μ →
        (General.IsProductTied p.toFull q.toFull joint.toFull e ↔
          General.IsProductTied p.toProj q.toProj joint.toProj e)) :=
  infra_9_1_assemble C D hC hD P hP T5 hT5
theorem infra_9_2_assemble {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S S' : SystemShape.{u}}
    (C : WorkingScheme K S) (D : WorkingScheme K S')
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D)
    (P : SchemeProjection C D) (hP : P.Comparison) :
    ∃ T, ∃ hT : Tail C.eligible T,
      ∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (Z : D.Object μ (P.levels (Tail.mem hT hμ)))
        (f : SystemArrow K S' (D.asSystem _ (P.obj X)) (D.asSystem _ Z)),
        D.permitted (X := P.obj X) (Y := Z) f →
        ∃ (Xs : C.Object μ (Tail.mem hT hμ))
          (g : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Xs))
          (hg : C.permitted (X := X) (Y := Xs) g)
          (h : SystemArrow K S' (D.asSystem _ Z) (D.asSystem _ (P.obj Xs))),
          D.permitted (X := Z) (Y := P.obj Xs) h ∧
          ∀ v, (h.onVertex v).comp (f.onVertex v) = (P.arr X Xs g hg).onVertex v := by
  have := infra_9_2_setup
  have := infra_9_2_main_construction
  have := infra_9_2_key_estimate
  have := infra_9_2_coherence
  have := infra_9_2_closure
  exact infra_9_2_remaining C D hC hD P hP
/-- **Corollary 9.2** (Lifting an extension of a projection). Under the hypotheses of
Proposition 9.1, let `X` and `Z` be at the same eligible level and `PX → Z` an arrow. There are a
`C`-extension `X → X*` and a `D`-arrow `Z → PX*` whose composite on `PX` is the projection of
`X → X*`.

**Statement (restated, honest form, open):** with the explicit `SchemeProjection`; `X*` is a
`C`-object at the same level, `g : X → X*` is `C`-permitted, `h : Z → P X*` is `D`-permitted and
`f ≫ h = P g` vertexwise. The former statement had no projection (witness `X' := Z`) and was
degenerate. -/
theorem corollary_9_2 {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S S' : SystemShape.{u}}
    (C : WorkingScheme K S) (D : WorkingScheme K S')
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D)
    (P : SchemeProjection C D) (hP : P.Comparison) :
    ∃ T, ∃ hT : Tail C.eligible T,
      ∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (Z : D.Object μ (P.levels (Tail.mem hT hμ)))
        (f : SystemArrow K S' (D.asSystem _ (P.obj X)) (D.asSystem _ Z)),
        D.permitted (X := P.obj X) (Y := Z) f →
        ∃ (Xs : C.Object μ (Tail.mem hT hμ))
          (g : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Xs))
          (hg : C.permitted (X := X) (Y := Xs) g)
          (h : SystemArrow K S' (D.asSystem _ Z) (D.asSystem _ (P.obj Xs))),
          D.permitted (X := Z) (Y := P.obj Xs) h ∧
          ∀ v, (h.onVertex v).comp (f.onVertex v) = (P.arr X Xs g hg).onVertex v :=
  infra_9_2_assemble C D hC hD P hP
theorem infra_9_3_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ)
    (B : SingleModelData K) (r : StationaryPrescription K _ B.scheme) (hr : r.CommutesWithIso) :
    ∃ (C : CubeScheme K n) (p : StationaryPrescription K _ C.W),
      C.IsMarked ∧ CubeScheme.IteratedIncrement B.scheme r n C p ∧
      (r.AddsNewEntry → ∀ μ (hμ : μ ∈ C.W.eligible) (X : C.W.Object μ hμ)
        (s t : Set (Fin n)) (h : s ⊂ t), ¬ Function.Surjective ((C.faces hμ X).incl h.subset)) := by
  have := infra_9_3_setup
  have := infra_9_3_main_construction
  have := infra_9_3_key_estimate
  have := infra_9_3_coherence
  have := infra_9_3_closure
  exact infra_9_3_remaining K n B r hr
/-- **Theorem 9.3** (Finite marked systems). For each finite `n` the `n`-fold marked increment
of the single-model scheme is a working scheme at sufficiently closed levels.

Given the single-model data and its isomorphism-invariant stationary prescription `r`, `C` is
the terminal cube of a `CubeScheme.IteratedIncrement`: the zero cube presents `B.scheme`, and
each new axis presents exactly the marked pairs and mark-preserving arrows of Definition 8.1
over the preceding cube, at refined eligible levels. The prescription for the next axis lifts
the previous one. When the input mark adds a new entry, strict face inclusions are proper;
properness is not the definition of the construction. -/
theorem theorem_9_3 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ)
    (B : SingleModelData K) (r : StationaryPrescription K _ B.scheme) (hr : r.CommutesWithIso) :
    ∃ (C : CubeScheme K n) (p : StationaryPrescription K _ C.W),
      C.IsMarked ∧ CubeScheme.IteratedIncrement B.scheme r n C p ∧
      (r.AddsNewEntry → ∀ μ (hμ : μ ∈ C.W.eligible) (X : C.W.Object μ hμ)
        (s t : Set (Fin n)) (h : s ⊂ t), ¬ Function.Surjective ((C.faces hμ X).incl h.subset)) :=
  infra_9_3_assemble K n B r hr
/-- Single-face transport step toward Lemma 9.5. This proves comparisons for a list from one
proper face; it does not establish joint-diagram preservation across different faces.

Proof notes for the full (joint boundary) Lemma 9.5, board node `fid_95_joint_boundary`:
* The paper proves Lemma 9.5 and Theorem 9.6 together by induction on `n` (aec.tex, "Proof of
  Lemma 9.5 and Theorem 9.6"): for `n = 1` it uses Theorem 9.3 to identify full-scheme diagrams
  on the base with projected diagrams; for `n = m + 1` it writes the two objects as
  `(X⁻ ≤ Y⁻, b⁻)`, `(X⁺ ≤ Y⁺, b⁺)` over `C_m`, derives the type equality over `X⁻` along the
  base arrow `e`, and then uses homogeneity and the lower-dimensional completion (Theorem 9.6 at
  `m`) in the placement argument. For a particular cube, the result can be conditional on its
  `CubeScheme.IteratedIncrement` witness; the still-open existence proof in Theorem 9.3 is not a
  blocker for that conditional result.
* The generic `FaceFamily` statement is refuted by the audit counterexample, so any restatement
  must be over `CubeScheme.IteratedIncrement` (or an explicit joint-coherence invariant), with
  `BoundaryElt`-indexed tuples on the boundary union and equality data on the overlaps.
* Statement repair needed first: `BoundaryMap` only records compatible strong face maps, but the
  paper's boundary map consists of arrows `h_s : P_s J → P_s K` of `C_{|s|}`, which carry marks
  to marks. The newest mark of `C_{m+1}` sits at the singleton face of the new axis, a proper
  face once `m + 1 ≥ 2`; permitted arrows, hence `IsStructIso` matches and `DiagramEq`, preserve
  it. A face map moving that mark (vector spaces: `X ⊕ ⟨b⟩` with `b ↦ 2b` on that face and the
  identity elsewhere) falsifies the joint Lemma 9.5 and the current `infra_9_6_above`. Restate
  both with face maps that are projected-scheme arrows (at least mark-preserving).
* `BoundaryMap.toSystemArrow` packages the compatible strong maps as an arrow of the proper-face
  diagram, but it does not prove that the arrow is permitted by a projected marked scheme.
  At a successor, `Layer.lowerSystemArrow` and `Layer.upperBoundaryMap` now extract the full
  lower-layer system arrow and the upper-layer boundary map from `IteratedIncrement`'s layer
  projections. At the zero root, `AtZero.markData_none` now records the required absence of
  marks; thus the 1-dimensional lower-layer strong arrow is permitted by the predecessor's
  `IsMarked.arrows`. The remaining 1-dimensional bridge is to identify retained tuples under
  the layer projection when its vertex map is only propositionally, not definitionally, the
  empty face. In higher dimensions, the upper-layer boundary still does not derive the required
  projected permission or new-mark matching. Do not assume either obligation or the desired
  joint-diagram conclusion.
* `lemma_9_5_joint_fin_zero` proves the empty-boundary case, and
  `lemma_9_5_joint_fin_one` handles arbitrary tagged boundary lists by reducing them to the unique
  proper face. These low-dimensional cases do not perform the successor return-tree step.
* The remaining mathematical dependency is the return-tree type argument using lower-dimensional
  completion, followed by the pair-diagram comparison and compact-placement completion. -/
theorem lemma_9_5 (K : AbstractElementaryClass.{u}) (n : ℕ)
    (J Kf : FaceFamily K n) (h : BoundaryMap K J Kf) (D : StableDiagram K)
    (hpres : ∀ {M N : Model K.τ} {β : Type u}
        (f : Language.Embedding K.τ M.carrier N.carrier) (zs : β → M.carrier)
        (σ : Cardinal.{u}) (hσ : #β ≤ σ) (hM : K.Mem M) (hN : K.Mem N)
        (hMcard : D.t σ ≤ Model.card M) (hNcard : D.t σ ≤ Model.card N),
        K.Strong f → D.same hσ hM hN hMcard hNcard zs (fun i => f (zs i)))
    (htrans : ∀ {M N P : Model K.τ} {β : Type u}
        (xs : β → M.carrier) (ys : β → N.carrier) (zs : β → P.carrier)
        (σ : Cardinal.{u}) (hσ : #β ≤ σ)
        (hM : K.Mem M) (hN : K.Mem N) (hP : K.Mem P)
        (hMcard : D.t σ ≤ Model.card M) (hNcard : D.t σ ≤ Model.card N)
        (hPcard : D.t σ ≤ Model.card P),
        D.same hσ hM hN hMcard hNcard xs ys →
        D.same hσ hN hP hNcard hPcard ys zs →
        D.same hσ hM hP hMcard hPcard xs zs) :
    ∀ {α : Type u} (s : Set (Fin n)) (hs : IsProper s)
      (xs : α → (J.obj s).carrier) (σ : Cardinal.{u})
      (hσ : #α ≤ σ)
      (hfaceJ : D.t σ ≤ Model.card (J.obj s))
      (hfaceK : D.t σ ≤ Model.card (Kf.obj s))
      (htopJ : D.t σ ≤ Model.card (J.obj Set.univ))
      (htopK : D.t σ ≤ Model.card (Kf.obj Set.univ)),
      D.same hσ (J.inK Set.univ) (Kf.inK Set.univ) htopJ htopK
        (fun i => J.incl (Set.subset_univ s) (xs i))
        (fun i => Kf.incl (Set.subset_univ s) (h.onFace hs (xs i))) := by
  intro α s hs xs σ hσ hfaceJ hfaceK htopJ htopK
  have h1 := hpres (J.incl (Set.subset_univ s)) xs σ hσ (J.inK s) (J.inK Set.univ)
    hfaceJ htopJ (J.incl_strong _)
  have h2 := hpres (h.onFace hs) xs σ hσ (J.inK s) (Kf.inK s) hfaceJ hfaceK
    (h.onFace_strong hs)
  have h3 := hpres (Kf.incl (Set.subset_univ s)) (fun i => h.onFace hs (xs i)) σ hσ
    (Kf.inK s) (Kf.inK Set.univ) hfaceK htopK (Kf.incl_strong _)
  exact htrans _ _ _ σ hσ _ _ _ _ _ _
    (htrans _ _ _ σ hσ _ _ _ _ _ _
      (D.symm hσ _ _ _ _ _ _ h1) h2) h3

/-- In dimension zero, joint boundary-diagram preservation is vacuous because the boundary has
no occurrences. -/
theorem lemma_9_5_joint_fin_zero (K : AbstractElementaryClass.{u})
    (C : CubeScheme K 0) {μ ν : Cardinal.{u}}
    {hμ : μ ∈ C.W.eligible} {hν : ν ∈ C.W.eligible}
    (J : C.W.Object μ hμ) (Kf : C.W.Object ν hν) {α : Type u}
    (xs : α → BoundaryElt (C.faces hμ J))
    (ys : α → BoundaryElt (C.faces hν Kf)) :
    C.W.DiagramEq (X := J) (Y := Kf)
      (fun i => C.boundaryOcc J (xs i).1.1 (xs i).2)
      (fun i => C.boundaryOcc Kf (ys i).1.1 (ys i).2) := by
  letI : IsEmpty α :=
    ⟨fun i => (boundaryElt_isEmpty_fin_zero (C.faces hμ J)).false (xs i)⟩
  let e : α ≃ PEmpty.{u + 1} := Equiv.equivOfIsEmpty _ _
  let xso : α → Occurrence K (cubeShape.{u} 0) (C.W.asSystem hμ J) :=
    fun i => C.boundaryOcc J (xs i).1.1 (xs i).2
  let yso : α → Occurrence K (cubeShape.{u} 0) (C.W.asSystem hν Kf) :=
    fun i => C.boundaryOcc Kf (ys i).1.1 (ys i).2
  apply (C.W.diagram_reindex J Kf e xso yso).2
  have hx : (fun b : PEmpty.{u + 1} => xso (e.symm b)) = fun b => b.elim := by
    funext b
    exact b.elim
  have hy : (fun b : PEmpty.{u + 1} => yso (e.symm b)) = fun b => b.elim := by
    funext b
    exact b.elim
  rw [hx, hy]
  exact C.W.diagram_empty J Kf

/-- In dimension one, the facewise transport lemma covers arbitrary tagged boundary lists:
there is only one proper face, namely the base. -/
theorem lemma_9_5_joint_fin_one (K : AbstractElementaryClass.{u})
    (J Kf : FaceFamily K 1) (h : BoundaryMap K J Kf) (D : StableDiagram K)
    (hpres : ∀ {M N : Model K.τ} {β : Type u}
        (f : Language.Embedding K.τ M.carrier N.carrier) (zs : β → M.carrier)
        (σ : Cardinal.{u}) (hσ : #β ≤ σ) (hM : K.Mem M) (hN : K.Mem N)
        (hMcard : D.t σ ≤ Model.card M) (hNcard : D.t σ ≤ Model.card N),
        K.Strong f → D.same hσ hM hN hMcard hNcard zs (fun i => f (zs i)))
    (htrans : ∀ {M N P : Model K.τ} {β : Type u}
        (xs : β → M.carrier) (ys : β → N.carrier) (zs : β → P.carrier)
        (σ : Cardinal.{u}) (hσ : #β ≤ σ)
        (hM : K.Mem M) (hN : K.Mem N) (hP : K.Mem P)
        (hMcard : D.t σ ≤ Model.card M) (hNcard : D.t σ ≤ Model.card N)
        (hPcard : D.t σ ≤ Model.card P),
        D.same hσ hM hN hMcard hNcard xs ys →
        D.same hσ hN hP hNcard hPcard ys zs →
        D.same hσ hM hP hMcard hPcard xs zs)
    {α : Type u} (xs : α → BoundaryElt J) (σ : Cardinal.{u})
    (hσ : #α ≤ σ)
    (hfaceJ : D.t σ ≤ Model.card (J.obj ∅))
    (hfaceK : D.t σ ≤ Model.card (Kf.obj ∅))
    (htopJ : D.t σ ≤ Model.card (J.obj Set.univ))
    (htopK : D.t σ ≤ Model.card (Kf.obj Set.univ)) :
    D.same hσ (J.inK Set.univ) (Kf.inK Set.univ) htopJ htopK
      (fun i => J.incl (Set.subset_univ ∅) (BoundaryElt.finOneEquiv J (xs i)))
      (fun i => Kf.incl (Set.subset_univ ∅)
        (BoundaryElt.finOneEquiv Kf (h.mapBoundary (xs i)))) := by
  have hs0 : IsProper (∅ : Set (Fin 1)) := IsProper.empty_fin_one
  have hface := lemma_9_5 K 1 J Kf h D hpres htrans
    (s := (∅ : Set (Fin 1))) hs0
    (xs := fun i => BoundaryElt.finOneEquiv J (xs i)) σ hσ
    hfaceJ hfaceK htopJ htopK
  have hmap (i : α) :
      BoundaryElt.finOneEquiv Kf (h.mapBoundary (xs i)) =
        h.onFace hs0 (BoundaryElt.finOneEquiv J (xs i)) := by
    rcases xs i with ⟨⟨s, hs⟩, x⟩
    have hface' := IsProper.fin_one_eq_empty hs
    subst s
    rfl
  have htuples :
      (fun i => Kf.incl (Set.subset_univ ∅)
        (BoundaryElt.finOneEquiv Kf (h.mapBoundary (xs i)))) =
      (fun i => Kf.incl (Set.subset_univ ∅)
        (h.onFace hs0 (BoundaryElt.finOneEquiv J (xs i)))) := by
    funext i
    rw [hmap i]
  rw [htuples]
  exact hface

theorem infra_9_6_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ) (C : CubeScheme K n)
    (hC : C.IsMarked) {B : SingleModelData K} {r : StationaryPrescription K _ B.scheme}
    {p : StationaryPrescription K _ C.W} (hIter : CubeScheme.IteratedIncrement B.scheme r n C p) :
    ∃ T, ∃ hT : Tail C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J Kf : C.W.Object μ (Tail.mem hT hμ))
        (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)),
        ∃ (Star : C.W.Object μ (Tail.mem hT hμ))
          (toJ : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ J) (C.W.asSystem _ Star))
          (toK : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ Kf) (C.W.asSystem _ Star)),
          C.W.permitted (X := J) (Y := Star) toJ ∧ C.W.permitted (X := Kf) (Y := Star) toK ∧
          ∀ (s : Set (Fin n)) (hs : IsProper s) (x : ((C.faces _ J).obj s).carrier),
            toJ.onVertex ⟨s⟩ x = toK.onVertex ⟨s⟩ (h.onFace hs x) := by
  have := infra_9_6_setup
  have := infra_9_6_main_construction
  have := infra_9_6_key_estimate
  have := infra_9_6_coherence
  have := infra_9_6_closure
  exact infra_9_6_remaining K n C hC hIter
/-- **Theorem 9.6** (Amalgamated boundary completion). For each finite `n`, at sufficiently
closed levels: if `J`, `K` are `C_n`-objects at the same level and `h : ∂J → ∂K` is a boundary
map, there are arrows `J → K*`, `K → K*` in `C_n` (same scheme, same level) such that the
first restricts to the composite of `h` with the second on every proper projection.

**Statement (restated, honest form, open):** `C_n` is the output of the iterated
construction (`CubeScheme.IteratedIncrement`, Theorem 9.3), `J`, `Kf`, `Star` are its objects at one level, and `toJ`, `toK` are
permitted system arrows of the whole cube, tops included. The former statement asked only for
boundary maps into a face family (no top arrows) and was proved degenerately by `Star := Kf`. -/
theorem theorem_9_6 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ) (C : CubeScheme K n)
    (hC : C.IsMarked) {B : SingleModelData K} {r : StationaryPrescription K _ B.scheme}
    {p : StationaryPrescription K _ C.W} (hIter : CubeScheme.IteratedIncrement B.scheme r n C p) :
    ∃ T, ∃ hT : Tail C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J Kf : C.W.Object μ (Tail.mem hT hμ))
        (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)),
        ∃ (Star : C.W.Object μ (Tail.mem hT hμ))
          (toJ : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ J) (C.W.asSystem _ Star))
          (toK : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ Kf) (C.W.asSystem _ Star)),
          C.W.permitted (X := J) (Y := Star) toJ ∧ C.W.permitted (X := Kf) (Y := Star) toK ∧
          ∀ (s : Set (Fin n)) (hs : IsProper s) (x : ((C.faces _ J).obj s).carrier),
            toJ.onVertex ⟨s⟩ x = toK.onVertex ⟨s⟩ (h.onFace hs x) :=
  infra_9_6_assemble K n C hC hIter
theorem infra_9_7_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ) (C : CubeScheme K n)
    (hC : C.IsMarked) {B : SingleModelData K} {r : StationaryPrescription K _ B.scheme}
    {p : StationaryPrescription K _ C.W} (hIter : CubeScheme.IteratedIncrement B.scheme r n C p) :
    ∃ T, ∃ hT : Tail C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J : C.W.Object μ (Tail.mem hT hμ)) {α : Type u}
        (z : α → Occurrence K (cubeShape.{u} n) (C.W.asSystem _ J)) (σ : Cardinal.{u}),
        #α < μ → aleph0 ≤ σ → σ < μ →
        ∃ (β : Type u) (a : β → BoundaryElt (C.faces _ J)), #β < μ ∧
          ∀ (h : BoundaryMap K (C.faces _ J) (C.faces _ J)), IsBoundaryIso h →
            (∀ i, h.onFace (a i).1.2 (a i).2 = (a i).2) →
            ∀ {ι : Type u} (t : ι → BoundaryElt (C.faces _ J)), #ι ≤ σ →
              C.W.DiagramEq (X := J) (Y := J)
                (Sum.elim z (fun k => C.boundaryOcc J (t k).1.1 (t k).2))
                (Sum.elim z (fun k => C.boundaryOcc J (t k).1.1 (h.onFace (t k).1.2 (t k).2))) := by
  have := infra_9_7_setup
  have := infra_9_7_main_construction
  have := infra_9_7_key_estimate
  have := infra_9_7_coherence
  have := infra_9_7_closure
  exact infra_9_7_remaining K n C hC hIter
/-- **Lemma 9.7** (Fixed parameters for a boundary test function). Fix `n`. At further
sufficiently closed levels, let `J ∈ C_n`, `z` a bounded tuple of `J`, `σ` a bounded infinite
test arity. There is a bounded list `a` in `∂J` such that every boundary automorphism fixing
`a` pointwise satisfies `D_J(z, u) = D_J(z, α(u))` for every boundary tuple `u` of length at
most `σ`.

**Statement (restated, honest form, open):** `C` is the output of the iterated
construction (`CubeScheme.IteratedIncrement`, Theorem 9.3; `IsMarked` alone does not pin down
the marks), `J` is an object of it, boundary tuples are occurrences in proper projections, and `D_J` is the
scheme's `DiagramEq` on occurrences of `J`. The former statement was about an arbitrary
`FaceFamily` with a `StableDiagram` on its top, where faces can be glued along a non-face overlap
(`AEC.Audit.lemma_9_7_false`). -/
theorem lemma_9_7 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ) (C : CubeScheme K n)
    (hC : C.IsMarked) {B : SingleModelData K} {r : StationaryPrescription K _ B.scheme}
    {p : StationaryPrescription K _ C.W} (hIter : CubeScheme.IteratedIncrement B.scheme r n C p) :
    ∃ T, ∃ hT : Tail C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J : C.W.Object μ (Tail.mem hT hμ)) {α : Type u}
        (z : α → Occurrence K (cubeShape.{u} n) (C.W.asSystem _ J)) (σ : Cardinal.{u}),
        #α < μ → aleph0 ≤ σ → σ < μ →
        ∃ (β : Type u) (a : β → BoundaryElt (C.faces _ J)), #β < μ ∧
          ∀ (h : BoundaryMap K (C.faces _ J) (C.faces _ J)), IsBoundaryIso h →
            (∀ i, h.onFace (a i).1.2 (a i).2 = (a i).2) →
            ∀ {ι : Type u} (t : ι → BoundaryElt (C.faces _ J)), #ι ≤ σ →
              C.W.DiagramEq (X := J) (Y := J)
                (Sum.elim z (fun k => C.boundaryOcc J (t k).1.1 (t k).2))
                (Sum.elim z (fun k => C.boundaryOcc J (t k).1.1 (h.onFace (t k).1.2 (t k).2))) :=
  infra_9_7_assemble K n C hC hIter
theorem infra_9_8_assemble (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ) (C : CubeScheme K n)
    (hC : C.IsMarked) {B : SingleModelData K} {r : StationaryPrescription K _ B.scheme}
    {p : StationaryPrescription K _ C.W} (hIter : CubeScheme.IteratedIncrement B.scheme r n C p) :
    ∃ T, ∃ hT : Tail C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J Kf : C.W.Object μ (Tail.mem hT hμ))
        (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)), IsBoundaryIso h →
        ∃ e : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ J) (C.W.asSystem _ Kf),
          C.W.IsStructIso (X := J) (Y := Kf) e ∧
          ∀ (s : Set (Fin n)) (hs : IsProper s) (x : ((C.faces _ J).obj s).carrier),
            e.onVertex ⟨s⟩ x = h.onFace hs x := by
  have := infra_9_8_setup
  have := infra_9_8_main_construction
  have := infra_9_8_key_estimate
  have := infra_9_8_coherence
  have := infra_9_8_closure
  exact infra_9_8_remaining K n C hC hIter
/-- **Theorem 9.8** (Exact boundary lifting). For each finite `n`, at further sufficiently
closed levels every boundary isomorphism `h : ∂J ≃ ∂K` between `C_n`-objects at the same level
extends to an isomorphism `J ≃ K` onto the given target, preserving marks and named data.

**Statement (restated, honest form, open):** `C` is the output of the iterated
construction (`CubeScheme.IteratedIncrement`, Theorem 9.3), `J`, `Kf` are objects at one level
of it, and the extension is a structural isomorphism of the scheme
(`IsStructIso`, which carries the marks/names) agreeing with `h` on every proper projection.
The former statement was about arbitrary face families and failed already on `0` axes
(`AEC.Audit.theorem_9_8_arbitrary_false`). -/
theorem theorem_9_8 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ) (C : CubeScheme K n)
    (hC : C.IsMarked) {B : SingleModelData K} {r : StationaryPrescription K _ B.scheme}
    {p : StationaryPrescription K _ C.W} (hIter : CubeScheme.IteratedIncrement B.scheme r n C p) :
    ∃ T, ∃ hT : Tail C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J Kf : C.W.Object μ (Tail.mem hT hμ))
        (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)), IsBoundaryIso h →
        ∃ e : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ J) (C.W.asSystem _ Kf),
          C.W.IsStructIso (X := J) (Y := Kf) e ∧
          ∀ (s : Set (Fin n)) (hs : IsProper s) (x : ((C.faces _ J).obj s).carrier),
            e.onVertex ⟨s⟩ x = h.onFace hs x :=
  infra_9_8_assemble K n C hC hIter

end
end AEC
