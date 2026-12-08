module

public import AEC.Section14.ResultsSupport
public import AEC.Section11.Repiece
public import AEC.Section14.infra_14_2_su_small
public import AEC.Section14.infra_14_2_su_ls_closure
public import AEC.Section14.infra_14_2_su_system

/-!
- result: Lemma 14.2 (Choosing subcubes with prescribed supports)
- source: AEC/Section14/text.md:40
- step: We construct the desired subsystems by a countable closure process, on both sides and at all the finitely many vertices.
- excerpt: We construct the desired subsystems by a countable closure process, on both sides and at all the finitely many vertices. Begin with the requested sets, the fixed point, and any specified old subsystems. At every growing active label s ∈ Q, also request χ basis coordinates. In the extension version choose these outside the old selected piece.

Hypotheses (fidelity, aec.tex 5278–5330): the partitions are the fixed *witnessing global basis
partitions* ("One can choose witnessing global basis partitions ... Fix such partitions"), and the
proof uses that they are bases: "The selected pieces are subsets of the single global independent
basis and hence are independent together", "Being subsets of the same global basis proves the
relative independence requirement for their inclusions" (`hbasX`, `hbasY`). The Löwenheim–Skolem
step needs `LS(K) ≤ λ₀ < γ ≤ χ`: "Their sizes are at most χ: the LS bound, point, retained
smaller vertices, and requested data all fit within that cardinal" and Section 14's "In
particular γ > λ₀" (`hγ`, `hls0`, `hγ0`). The retained smaller vertices fit within `χ` by (16)
and Section 14's choice of `γ` above Corollary 10.10's threshold (aec.tex 5266: "In every pointed
model of cardinality at least γ, model cardinality equals the cardinality of a basis of its point
geometry", `hγbasis`; interpretation, not a repair).

Assembled (aec.tex 5302–5326) from `infra_14_2_su_small` (retained vertices have size ≤ χ),
`infra_14_2_su_ls_closure` (the countable Löwenheim–Skolem closure of the requests under the
inclusions, finite supports, and `h_t` and its inverse) and `infra_14_2_su_system` (the closed
submodels form pointed subsystems with pieces `H_s ∩ U_s`). Fresh coordinates at `s ∈ Q` are
chosen outside all requests, so outside every old subsystem: "There are enough coordinates since
|H_s±| = κ and the old piece has size at most χ < κ."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_2_subcubes (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (γ χ κ : Cardinal.{u})
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (htop : Finset.univ ∈ L) (hγ : aleph0 ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    (hχ : γ ≤ χ) (hχκ : χ < κ)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (hsmall : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hspanY : ∀ t, Y.inP t = PointClosureOf (Y.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (hface : ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
      (h.onFace s ht).toEmbedding '' HX s hs = HY s hs)
    (reqX : ∀ t : Finset (Fin n), Set (X.vertex t).carrier)
    (reqY : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier)
    (hreqX : #(Σ t, {x // x ∈ reqX t}) ≤ χ)
    (hreqY : #(Σ t, {x // x ∈ reqY t}) ≤ χ) :
    ∃ (UX UY : GeometricSystem K n L) (PUX : UX.IsPointed D) (PUY : UY.IsPointed D)
      (intoX : GeometricArrow K UX (X.repiece HX)) (intoY : GeometricArrow K UY (Y.repiece HY)),
      (∀ t, (intoX.onVertex t).comp (PUX.copy t) = PX.copy t) ∧
      (∀ t, (intoY.onVertex t).comp (PUY.copy t) = PY.copy t) ∧
      (∀ t, Function.Injective (intoX.onVertex t)) ∧
      (∀ t, Function.Injective (intoY.onVertex t)) ∧
      (∀ t x, x ∈ reqX t → ∃ y, intoX.onVertex t y = x) ∧
      (∀ t y, y ∈ reqY t → ∃ z, intoY.onVertex t z = y) ∧
      (∀ t, Model.card (X.vertex t) < κ → Function.Surjective (intoX.onVertex t)) ∧
      (∀ t, Model.card (Y.vertex t) < κ → Function.Surjective (intoY.onVertex t)) ∧
      (∀ s (hs : s ∈ L),
        intoX.onVertex s '' UX.piece s hs ⊆ HX s hs ∧
        intoY.onVertex s '' UY.piece s hs ⊆ HY s hs ∧
        (A.kappa s < κ →
          intoX.onVertex s '' UX.piece s hs = HX s hs ∧
          intoY.onVertex s '' UY.piece s hs = HY s hs) ∧
        (A.kappa s = κ → #(UX.piece s hs) = χ ∧ #(UY.piece s hs) = χ)) ∧
      (∀ s (ht : s ≠ Finset.univ),
        (h.onFace s ht).toEmbedding '' Set.range (intoX.onVertex s) =
          Set.range (intoY.onVertex s)) ∧
      ∀ (OldX OldY : GeometricSystem K n L) (POX : OldX.IsPointed D) (POY : OldY.IsPointed D)
        (oldX : GeometricArrow K OldX (X.repiece HX)) (oldY : GeometricArrow K OldY (Y.repiece HY)),
        (∀ t, (oldX.onVertex t).comp (POX.copy t) = PX.copy t) →
        (∀ t, (oldY.onVertex t).comp (POY.copy t) = PY.copy t) →
        (∀ t, Model.card (OldX.vertex t) ≤ χ) →
        (∀ t, Model.card (OldY.vertex t) ≤ χ) →
        (∀ s (hs : s ∈ L), oldX.onVertex s '' OldX.piece s hs ⊆ HX s hs) →
        (∀ s (hs : s ∈ L), oldY.onVertex s '' OldY.piece s hs ⊆ HY s hs) →
        (∀ t x, x ∈ Set.range (oldX.onVertex t) → x ∈ reqX t) →
        (∀ t y, y ∈ Set.range (oldY.onVertex t) → y ∈ reqY t) →
        ∃ (keepX : GeometricArrow K OldX UX) (keepY : GeometricArrow K OldY UY),
          keepX.IsPointed POX PUX ∧ keepY.IsPointed POY PUY ∧
          (∀ t, (intoX.onVertex t).comp (keepX.onVertex t) = oldX.onVertex t) ∧
          (∀ t, (intoY.onVertex t).comp (keepY.onVertex t) = oldY.onVertex t) ∧
          ∀ s (hs : s ∈ L), A.kappa s = κ →
            ∃ freshX : Set (X.vertex s).carrier, ∃ freshY : Set (Y.vertex s).carrier,
              #freshX = χ ∧ #freshY = χ ∧
              freshX ⊆ intoX.onVertex s '' UX.piece s hs ∧
              freshY ⊆ intoY.onVertex s '' UY.piece s hs ∧
              (∀ a ∈ freshX, ∀ b, oldX.onVertex s b ≠ a) ∧
              (∀ a ∈ freshY, ∀ b, oldY.onVertex s b ≠ a) := by
  classical
  have hχ0 : aleph0 ≤ χ := hγ.trans hχ
  have hlsχ : ls K ≤ χ := hls0.trans (hγ0.le.trans hχ)
  have hlam : D.lam0 ≤ χ := hγ0.le.trans hχ
  have hsmX := infra_14_2_su_small K D hD γ χ κ A X PX hγ hls0 hγ0 hγbasis hχ hχκ hsmall
    HX (fun s hs => (hcard s hs).1) hspanX hbasX
  have hsmY := infra_14_2_su_small K D hD γ χ κ A Y PY hγ hls0 hγ0 hγbasis hχ hχκ hsmall
    HY (fun s hs => (hcard s hs).2) hspanY hbasY
  -- requests at one vertex
  have hreqXt : ∀ t, #(reqX t) ≤ χ := fun t =>
    (mk_le_of_injective (f := fun x : reqX t => (⟨t, x⟩ : Σ t, {x // x ∈ reqX t}))
      (fun a b hab => by simpa using hab)).trans hreqX
  have hreqYt : ∀ t, #(reqY t) ≤ χ := fun t =>
    (mk_le_of_injective (f := fun x : reqY t => (⟨t, x⟩ : Σ t, {x // x ∈ reqY t}))
      (fun a b hab => by simpa using hab)).trans hreqY
  -- fresh coordinates outside all requests ("There are enough coordinates since |H_s±| = κ
  -- and the old piece has size at most χ < κ")
  have hfresh : ∀ {β : Type u} (H R : Set β), #H = κ → #R ≤ χ →
      ∃ F : Set β, F ⊆ H ∧ #F = χ ∧ Disjoint F R := by
    intro β H R hH hR
    have hdiff : χ ≤ #(↥(H \ R)) := by
      by_contra hlt
      push Not at hlt
      have h1 : #H ≤ #(↥((H \ R) ∪ R)) :=
        mk_le_mk_of_subset (fun x hx => by by_cases h : x ∈ R <;> simp [hx, h])
      have h2 := h1.trans (su_card_union hχ0 hlt.le hR)
      rw [hH] at h2
      exact absurd hχκ (not_lt.2 h2)
    obtain ⟨F, hF, hFc⟩ := Cardinal.le_mk_iff_exists_subset.mp hdiff
    exact ⟨F, hF.trans Set.sdiff_subset, hFc,
      Set.disjoint_left.2 fun a ha har => (hF ha).2 har⟩
  let FX : ∀ t, Set (X.vertex t).carrier := fun t =>
    if h : t ∈ L ∧ A.kappa t = κ then
      Classical.choose (hfresh (HX t h.1) (reqX t) ((hcard t h.1).1.trans h.2) (hreqXt t))
    else ∅
  let FY : ∀ t, Set (Y.vertex t).carrier := fun t =>
    if h : t ∈ L ∧ A.kappa t = κ then
      Classical.choose (hfresh (HY t h.1) (reqY t) ((hcard t h.1).2.trans h.2) (hreqYt t))
    else ∅
  have hFX : ∀ t (h : t ∈ L ∧ A.kappa t = κ),
      FX t ⊆ HX t h.1 ∧ #(FX t) = χ ∧ Disjoint (FX t) (reqX t) := by
    intro t h
    simp only [FX, dite_eq_left h]
    exact Classical.choose_spec (hfresh (HX t h.1) (reqX t) ((hcard t h.1).1.trans h.2) (hreqXt t))
  have hFY : ∀ t (h : t ∈ L ∧ A.kappa t = κ),
      FY t ⊆ HY t h.1 ∧ #(FY t) = χ ∧ Disjoint (FY t) (reqY t) := by
    intro t h
    simp only [FY, dite_eq_left h]
    exact Classical.choose_spec (hfresh (HY t h.1) (reqY t) ((hcard t h.1).2.trans h.2) (hreqYt t))
  have hFXc : ∀ t, #(FX t) ≤ χ := by
    intro t
    by_cases h : t ∈ L ∧ A.kappa t = κ
    · exact (hFX t h).2.1.le
    · simp only [FX, dite_eq_right h]; simp
  have hFYc : ∀ t, #(FY t) ≤ χ := by
    intro t
    by_cases h : t ∈ L ∧ A.kappa t = κ
    · exact (hFY t h).2.1.le
    · simp only [FY, dite_eq_right h]; simp
  -- the seed: requests, the point, retained smaller vertices, nongrowing pieces, fresh coordinates
  let seedX : ∀ t, Set (X.vertex t).carrier := fun t =>
    reqX t ∪ Set.range (PX.copy t) ∪ {_a | Model.card (X.vertex t) < κ} ∪ FX t ∪
      {a | ∃ hs : t ∈ L, A.kappa t < κ ∧ a ∈ HX t hs}
  let seedY : ∀ t, Set (Y.vertex t).carrier := fun t =>
    reqY t ∪ Set.range (PY.copy t) ∪ {_a | Model.card (Y.vertex t) < κ} ∪ FY t ∪
      {a | ∃ hs : t ∈ L, A.kappa t < κ ∧ a ∈ HY t hs}
  have hcopyc : ∀ {N : Model K.τ} (c : Language.Embedding K.τ D.M0.carrier N.carrier),
      #(Set.range c) ≤ χ := fun c =>
    mk_range_le.trans (by simpa [Model.card] using (D.card_eq.trans_le hlam))
  have hseedXc : ∀ t, #(seedX t) ≤ χ := by
    intro t
    refine su_card_union hχ0 (su_card_union hχ0 (su_card_union hχ0
      (su_card_union hχ0 (hreqXt t) (hcopyc _)) ?_) (hFXc t)) ?_
    · by_cases hlt : Model.card (X.vertex t) < κ
      · rw [show {_a : (X.vertex t).carrier | Model.card (X.vertex t) < κ} = Set.univ from
          Set.eq_univ_of_forall fun _ => hlt, mk_univ]
        simpa [Model.card] using hsmX t hlt
      · simp [hlt]
    · by_cases hs : t ∈ L ∧ A.kappa t < κ
      · refine (mk_le_mk_of_subset (t := HX t hs.1) ?_).trans
          (((hcard t hs.1).1).le.trans (hsmall t hs.1 hs.2))
        rintro a ⟨hs', -, ha⟩
        exact ha
      · have : {a : (X.vertex t).carrier | ∃ hs : t ∈ L, A.kappa t < κ ∧ a ∈ HX t hs} = ∅ := by
          ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hs', hk, -⟩; exact hs ⟨hs', hk⟩
        rw [this]; simp
  have hseedYc : ∀ t, #(seedY t) ≤ χ := by
    intro t
    refine su_card_union hχ0 (su_card_union hχ0 (su_card_union hχ0
      (su_card_union hχ0 (hreqYt t) (hcopyc _)) ?_) (hFYc t)) ?_
    · by_cases hlt : Model.card (Y.vertex t) < κ
      · rw [show {_a : (Y.vertex t).carrier | Model.card (Y.vertex t) < κ} = Set.univ from
          Set.eq_univ_of_forall fun _ => hlt, mk_univ]
        simpa [Model.card] using hsmY t hlt
      · simp [hlt]
    · by_cases hs : t ∈ L ∧ A.kappa t < κ
      · refine (mk_le_mk_of_subset (t := HY t hs.1) ?_).trans
          (((hcard t hs.1).2).le.trans (hsmall t hs.1 hs.2))
        rintro a ⟨hs', -, ha⟩
        exact ha
      · have : {a : (Y.vertex t).carrier | ∃ hs : t ∈ L, A.kappa t < κ ∧ a ∈ HY t hs} = ∅ := by
          ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hs', hk, -⟩; exact hs ⟨hs', hk⟩
        rw [this]; simp
  -- both sides at all vertices
  let M : Finset (Fin n) ⊕ Finset (Fin n) → Model K.τ := Sum.elim X.vertex Y.vertex
  let E := Σ j, (M j).carrier
  let inX : ∀ t, (X.vertex t).carrier → E := fun t a => ⟨Sum.inl t, a⟩
  let inY : ∀ t, (Y.vertex t).carrier → E := fun t b => ⟨Sum.inr t, b⟩
  let seed : Set E := Set.range (fun p : Σ t, seedX t => inX p.1 p.2.1) ∪
    Set.range (fun p : Σ t, seedY t => inY p.1 p.2.1)
  have hseed : #seed ≤ χ :=
    su_card_union hχ0 (mk_range_le.trans (su_card_sigma seedX hχ0 hseedXc))
      (mk_range_le.trans (su_card_sigma seedY hχ0 hseedYc))
  -- finite supports ("choose a finite support for it from the union of the global basis pieces
  -- below that vertex")
  have hsuppX : ∀ t (a : (X.vertex t).carrier), a ∈ X.inP t → ∃ F : Set (X.vertex t).carrier,
      F ⊆ {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y} ∧
        F.Finite ∧ InFiniteClosure (X.indep t) F a := by
    intro t a ha
    rw [hspanX t] at ha
    exact ha.2
  have hsuppY : ∀ t (b : (Y.vertex t).carrier), b ∈ Y.inP t → ∃ F : Set (Y.vertex t).carrier,
      F ⊆ {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y} ∧
        F.Finite ∧ InFiniteClosure (Y.indep t) F b := by
    intro t b hb
    rw [hspanY t] at hb
    exact hb.2
  let SX : ∀ t, (X.vertex t).carrier → Set (X.vertex t).carrier := fun t a =>
    if ha : a ∈ X.inP t then Classical.choose (hsuppX t a ha) else ∅
  let SY : ∀ t, (Y.vertex t).carrier → Set (Y.vertex t).carrier := fun t b =>
    if hb : b ∈ Y.inP t then Classical.choose (hsuppY t b hb) else ∅
  have hSXfin : ∀ t a, (SX t a).Finite := by
    intro t a
    by_cases ha : a ∈ X.inP t
    · simp only [SX, dite_eq_left ha]; exact (Classical.choose_spec (hsuppX t a ha)).2.1
    · simp only [SX, dite_eq_right ha]; exact Set.finite_empty
  have hSYfin : ∀ t b, (SY t b).Finite := by
    intro t b
    by_cases hb : b ∈ Y.inP t
    · simp only [SY, dite_eq_left hb]; exact (Classical.choose_spec (hsuppY t b hb)).2.1
    · simp only [SY, dite_eq_right hb]; exact Set.finite_empty
  -- the request rule: inclusions, `h_t` and its inverse, supports
  let RX : ∀ t, (X.vertex t).carrier → Set E := fun t a =>
    Set.range (fun p : {t' : Finset (Fin n) // t ⊆ t'} => inX p.1 (X.le p.2 a)) ∪
      Set.range (fun ht : t ≠ Finset.univ => inY t (h.onFace t ht a)) ∪
      ⋃ (s : {s : Finset (Fin n) // s ⊆ t}) (hs : s.1 ∈ L),
        inX s.1 '' (HX s.1 hs ∩ X.le s.2 ⁻¹' SX t a)
  let RY : ∀ t, (Y.vertex t).carrier → Set E := fun t b =>
    Set.range (fun p : {t' : Finset (Fin n) // t ⊆ t'} => inY p.1 (Y.le p.2 b)) ∪
      Set.range (fun ht : t ≠ Finset.univ => inX t ((h.onFace t ht).symm b)) ∪
      ⋃ (s : {s : Finset (Fin n) // s ⊆ t}) (hs : s.1 ∈ L),
        inY s.1 '' (HY s.1 hs ∩ Y.le s.2 ⁻¹' SY t b)
  let R : E → Set E := fun x => match x with
    | ⟨Sum.inl t, a⟩ => RX t a
    | ⟨Sum.inr t, b⟩ => RY t b
  have hRfin : ∀ x, (R x).Finite := by
    rintro ⟨j | j, a⟩
    · refine ((Set.finite_range _).union (Set.finite_range _)).union ?_
      refine Set.finite_iUnion fun s => Set.finite_iUnion fun hs => ?_
      refine Set.Finite.image _ ((hSXfin j a).preimage ?_ |>.subset Set.inter_subset_right)
      exact (X.le s.2).injective.injOn
    · refine ((Set.finite_range _).union (Set.finite_range _)).union ?_
      refine Set.finite_iUnion fun s => Set.finite_iUnion fun hs => ?_
      refine Set.Finite.image _ ((hSYfin j a).preimage ?_ |>.subset Set.inter_subset_right)
      exact (Y.le s.2).injective.injOn
  obtain ⟨UU, iU, hUmem, hiU, hcov, hclosed, hUcard⟩ :=
    infra_14_2_su_ls_closure K M (fun j => by cases j <;> simp [M, X.inK, Y.inK]) χ hχ0 hlsχ
      R hRfin seed hseed
  let iX : ∀ t, Language.Embedding K.τ (UU (Sum.inl t)).carrier (X.vertex t).carrier :=
    fun t => iU (Sum.inl t)
  let iY : ∀ t, Language.Embedding K.τ (UU (Sum.inr t)).carrier (Y.vertex t).carrier :=
    fun t => iU (Sum.inr t)
  have hseedX : ∀ t a, a ∈ seedX t → a ∈ Set.range (iX t) := by
    intro t a ha
    obtain ⟨y, hy⟩ := hcov (inX t a) (Or.inl ⟨⟨t, a, ha⟩, rfl⟩)
    exact ⟨y, hy⟩
  have hseedY : ∀ t b, b ∈ seedY t → b ∈ Set.range (iY t) := by
    intro t b hb
    obtain ⟨y, hy⟩ := hcov (inY t b) (Or.inr ⟨⟨t, b, hb⟩, rfl⟩)
    exact ⟨y, hy⟩
  have hRX : ∀ t (y : (UU (Sum.inl t)).carrier), ∀ x ∈ RX t (iX t y),
      ∃ y', iU x.1 y' = x.2 := fun t y => hclosed (Sum.inl t) y
  have hRY : ∀ t (y : (UU (Sum.inr t)).carrier), ∀ x ∈ RY t (iY t y),
      ∃ y', iU x.1 y' = x.2 := fun t y => hclosed (Sum.inr t) y
  -- closure properties on each side
  have hleX : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (y : (UU (Sum.inl s)).carrier),
      X.le hst (iX s y) ∈ Set.range (iX t) := by
    intro s t hst y
    obtain ⟨y', hy'⟩ := hRX s y (inX t (X.le hst (iX s y)))
      (Or.inl (Or.inl ⟨⟨t, hst⟩, rfl⟩))
    exact ⟨y', hy'⟩
  have hleY : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (y : (UU (Sum.inr s)).carrier),
      Y.le hst (iY s y) ∈ Set.range (iY t) := by
    intro s t hst y
    obtain ⟨y', hy'⟩ := hRY s y (inY t (Y.le hst (iY s y)))
      (Or.inl (Or.inl ⟨⟨t, hst⟩, rfl⟩))
    exact ⟨y', hy'⟩
  have hsuppUX : ∀ t (y : (UU (Sum.inl t)).carrier), iX t y ∈ X.inP t →
      InClosure (X.indep t)
        {w | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ z ∈ Set.range (iX s) ∧
          X.le hst z = w} (iX t y) := by
    intro t y hy
    have hspec := Classical.choose_spec (hsuppX t (iX t y) hy)
    have hSX : SX t (iX t y) = Classical.choose (hsuppX t (iX t y) hy) := by
      simp only [SX, dite_eq_left hy]
    refine ⟨SX t (iX t y), ?_, hSXfin t _, hSX ▸ hspec.2.2⟩
    intro w hw
    obtain ⟨s, hs, hst, z, hz, rfl⟩ := hspec.1 (hSX ▸ hw)
    obtain ⟨y', hy'⟩ := hRX t y (inX s z) (Or.inr (Set.mem_iUnion.2 ⟨⟨s, hst⟩,
      Set.mem_iUnion.2 ⟨hs, ⟨z, ⟨hz, hw⟩, rfl⟩⟩⟩))
    exact ⟨s, hs, hst, z, hz, ⟨y', hy'⟩, rfl⟩
  have hsuppUY : ∀ t (y : (UU (Sum.inr t)).carrier), iY t y ∈ Y.inP t →
      InClosure (Y.indep t)
        {w | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ z ∈ Set.range (iY s) ∧
          Y.le hst z = w} (iY t y) := by
    intro t y hy
    have hspec := Classical.choose_spec (hsuppY t (iY t y) hy)
    have hSY : SY t (iY t y) = Classical.choose (hsuppY t (iY t y) hy) := by
      simp only [SY, dite_eq_left hy]
    refine ⟨SY t (iY t y), ?_, hSYfin t _, hSY ▸ hspec.2.2⟩
    intro w hw
    obtain ⟨s, hs, hst, z, hz, rfl⟩ := hspec.1 (hSY ▸ hw)
    obtain ⟨y', hy'⟩ := hRY t y (inY s z) (Or.inr (Set.mem_iUnion.2 ⟨⟨s, hst⟩,
      Set.mem_iUnion.2 ⟨hs, ⟨z, ⟨hz, hw⟩, rfl⟩⟩⟩))
    exact ⟨s, hs, hst, z, hz, ⟨y', hy'⟩, rfl⟩
  have hcopyX : ∀ t a, PX.copy t a ∈ Set.range (iX t) := fun t a =>
    hseedX t _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))))
  have hcopyY : ∀ t a, PY.copy t a ∈ Set.range (iY t) := fun t a =>
    hseedY t _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))))
  obtain ⟨UX, PUX, intoX, hptX, hrangeX, hpieceX, hkeepX⟩ :=
    infra_14_2_su_system K D hD hls0 X PX HX hbasX (fun t => UU (Sum.inl t)) iX
      (fun t => hUmem _) (fun t => hiU _) hleX hcopyX hsuppUX
  obtain ⟨UY, PUY, intoY, hptY, hrangeY, hpieceY, hkeepY⟩ :=
    infra_14_2_su_system K D hD hls0 Y PY HY hbasY (fun t => UU (Sum.inr t)) iY
      (fun t => hUmem _) (fun t => hiU _) hleY hcopyY hsuppUY
  have hcardX : ∀ t, #(Set.range (iX t)) ≤ χ := fun t =>
    mk_range_le.trans (by simpa [Model.card] using hUcard (Sum.inl t))
  have hcardY : ∀ t, #(Set.range (iY t)) ≤ χ := fun t =>
    mk_range_le.trans (by simpa [Model.card] using hUcard (Sum.inr t))
  refine ⟨UX, UY, PUX, PUY, intoX, intoY, hptX, hptY, fun t => (intoX.onVertex t).injective,
    fun t => (intoY.onVertex t).injective, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x hx
    change x ∈ Set.range (intoX.onVertex t)
    erw [hrangeX t]
    exact hseedX t x (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  · intro t y hy
    change y ∈ Set.range (intoY.onVertex t)
    erw [hrangeY t]
    exact hseedY t y (Or.inl (Or.inl (Or.inl (Or.inl hy))))
  · intro t hlt x
    change x ∈ Set.range (intoX.onVertex t)
    erw [hrangeX t]
    exact hseedX t x (Or.inl (Or.inl (Or.inr hlt)))
  · intro t hlt y
    change y ∈ Set.range (intoY.onVertex t)
    erw [hrangeY t]
    exact hseedY t y (Or.inl (Or.inl (Or.inr hlt)))
  · intro s hs
    refine ⟨(hpieceX s hs).trans_subset Set.inter_subset_left,
      (hpieceY s hs).trans_subset Set.inter_subset_left, ?_, ?_⟩
    · intro hk
      rw [hpieceX s hs, hpieceY s hs]
      exact ⟨Set.inter_eq_left.2 fun a ha => hseedX s a (Or.inr ⟨hs, hk, ha⟩),
        Set.inter_eq_left.2 fun b hb => hseedY s b (Or.inr ⟨hs, hk, hb⟩)⟩
    · intro hk
      have hsk : s ∈ L ∧ A.kappa s = κ := ⟨hs, hk⟩
      have eX : #(UX.piece s hs) = #(↥(HX s hs ∩ Set.range (iX s))) := by
        rw [← hpieceX s hs]; exact (mk_image_eq (intoX.onVertex s).injective).symm
      have eY : #(UY.piece s hs) = #(↥(HY s hs ∩ Set.range (iY s))) := by
        rw [← hpieceY s hs]; exact (mk_image_eq (intoY.onVertex s).injective).symm
      refine ⟨eX ▸ le_antisymm ((mk_le_mk_of_subset Set.inter_subset_right).trans (hcardX s)) ?_,
        eY ▸ le_antisymm ((mk_le_mk_of_subset Set.inter_subset_right).trans (hcardY s)) ?_⟩
      · rw [← (hFX s hsk).2.1]
        exact mk_le_mk_of_subset fun a ha =>
          ⟨(hFX s hsk).1 ha, hseedX s a (Or.inl (Or.inr ha))⟩
      · rw [← (hFY s hsk).2.1]
        exact mk_le_mk_of_subset fun b hb =>
          ⟨(hFY s hsk).1 hb, hseedY s b (Or.inl (Or.inr hb))⟩
  · intro s ht
    erw [hrangeX s, hrangeY s]
    ext b
    constructor
    · rintro ⟨a, ⟨y, rfl⟩, rfl⟩
      obtain ⟨y', hy'⟩ := hRX s y (inY s (h.onFace s ht (iX s y))) (Or.inl (Or.inr ⟨ht, rfl⟩))
      exact ⟨y', hy'⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨y', hy'⟩ := hRY s y (inX s ((h.onFace s ht).symm (iY s y)))
        (Or.inl (Or.inr ⟨ht, rfl⟩))
      refine ⟨iX s y', ⟨y', rfl⟩, ?_⟩
      change h.onFace s ht (iX s y') = iY s y
      rw [show iX s y' = (h.onFace s ht).symm (iY s y) from hy']
      exact (h.onFace s ht).apply_symm_apply _
  · intro OldX OldY POX POY oldX oldY hpX hpY _ _ _ _ hreqOX hreqOY
    have hsubX : ∀ t, Set.range (oldX.onVertex t) ⊆ Set.range (iX t) := fun t x hx =>
      hseedX t x (Or.inl (Or.inl (Or.inl (Or.inl (hreqOX t x hx)))))
    have hsubY : ∀ t, Set.range (oldY.onVertex t) ⊆ Set.range (iY t) := fun t y hy =>
      hseedY t y (Or.inl (Or.inl (Or.inl (Or.inl (hreqOY t y hy)))))
    obtain ⟨keepX, hkX, hcX⟩ := hkeepX OldX POX oldX hpX hsubX
    obtain ⟨keepY, hkY, hcY⟩ := hkeepY OldY POY oldY hpY hsubY
    refine ⟨keepX, keepY, hkX, hkY, hcX, hcY, ?_⟩
    intro s hs hk
    have hsk : s ∈ L ∧ A.kappa s = κ := ⟨hs, hk⟩
    refine ⟨FX s, FY s, (hFX s hsk).2.1, (hFY s hsk).2.1, ?_, ?_, ?_, ?_⟩
    · erw [hpieceX s hs]
      exact fun a ha => ⟨(hFX s hsk).1 ha, hseedX s a (Or.inl (Or.inr ha))⟩
    · erw [hpieceY s hs]
      exact fun b hb => ⟨(hFY s hsk).1 hb, hseedY s b (Or.inl (Or.inr hb))⟩
    · intro a ha b hb
      exact Set.disjoint_left.1 (hFX s hsk).2.2 ha (hb ▸ hreqOX s _ ⟨b, rfl⟩)
    · intro a ha b hb
      exact Set.disjoint_left.1 (hFY s hsk).2.2 ha (hb ▸ hreqOY s _ ⟨b, rfl⟩)

end
end AEC
