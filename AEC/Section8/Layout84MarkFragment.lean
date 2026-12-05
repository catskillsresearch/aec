module

public import AEC.Section8.Layout84Single

@[expose] public section

/-!
# A bounded chart fragment for layout (8)

The prescription matches finite marks along arrows *up to a coordinate equivalence*.
There are only finitely many permutations of the mark. By Theorem 6.6 one bounded
list of base parameters therefore detects all permutations that change its type.
Adjoining that list to the isolating fragment of `(b,t)` lets us read `(b,t)` in
any chart agreeing there. In particular we need neither a common subobject of the
two ambients nor a new tied-freeness hypothesis on the prescription.
-/

universe u
open Cardinal
namespace AEC

variable {K : AbstractElementaryClass.{u}} {P : SingleModelData K}

private theorem sum_lt_level {ν : Cardinal.{u}} {α β : Type u}
    (hν : ν ∈ P.eligible) (hα : #α < ν) (hβ : #β < ν) : #(α ⊕ β) < ν := by
  simpa only [mk_sum, lift_id] using add_lt_of_lt (P.aleph0_le hν) hα hβ

/-- A single bounded list detects the stabilizer of the coordinate-labelled type. -/
theorem infra_84_mark_permutation_fragment {ν : Cardinal.{u}} {hν : ν ∈ P.eligible}
    {A : P.scheme.Object ν hν} (m : TupleOver K oneVertexShape P.scheme hν A)
    (hm : m.ν = ν) [Finite m.idx] :
    ∃ (δ : Type u) (F : δ → Occurrence K oneVertexShape (P.scheme.asSystem hν A)), #δ < ν ∧
      ∀ π : Equiv.Perm m.idx,
        P.scheme.DiagramEq (X := m.host) (Y := m.host)
          (alignJoint (Equiv.refl _) (typeJoint (p := m) F))
          (alignJoint π (typeJoint (p := m) F)) →
        SameGaloisType m m (Equiv.refl _) π := by
  classical
  let Bad := {π : Equiv.Perm m.idx // ¬ SameGaloisType m m (Equiv.refl _) π}
  have h0 := P.aleph0_lt hν
  have hi := (lt_aleph0_of_finite m.idx).le
  choose β Z hβ hbad using fun π : Bad => infra_72_mixed_differing_test P ℵ₀ le_rfl hν
    (Order.succ_le_of_lt h0) m m (Equiv.refl _) π.val hm hm hi (hi.trans_lt h0) π.property
  let χ := P.g ℵ₀ + ls K
  have hχ0 : ℵ₀ ≤ χ := (isLSBound_ls K).1.trans le_add_self
  have hχν : χ < ν := add_lt_of_lt h0.le
    ((hν.1.closed P.g (Set.mem_insert_of_mem _ rfl)).below _ le_rfl h0) hν.2
  have hδ : #(Σ π, β π) < ν := by
    rw [mk_sigma]
    refine lt_of_le_of_lt ((Cardinal.sum_le_sum _ (fun _ : Bad => χ) hβ).trans ?_) hχν
    simpa using mul_le_of_le hχ0 ((lt_aleph0_of_finite Bad).le.trans hχ0) (le_refl χ)
  refine ⟨Σ π, β π, fun z => Z z.1 z.2, hδ, fun π d => ?_⟩
  by_contra hn
  let b : Bad := ⟨π, hn⟩
  apply hbad b
  have h := infra_73_scheme_comp d (Sum.map id (Sigma.mk b))
  exact infra_73_diagramEq_of_eq h (fun k => by cases k <;> rfl) (fun k => by cases k <;> rfl)

/-- Correct a possibly unlabelled match using the finite-mark fragment. -/
private theorem pin_mark {ν : Cardinal.{u}} {hν : ν ∈ P.eligible} {A : P.scheme.Object ν hν}
    (m r : TupleOver K oneVertexShape P.scheme hν A) (hm : m.ν = ν) [Finite m.idx]
    (e d : r.idx ≃ m.idx) (hd : SameGaloisType r m d (Equiv.refl _))
    {δ : Type u} (F : δ → Occurrence K oneVertexShape (P.scheme.asSystem hν A)) (hδ : #δ < ν)
    (hF : ∀ π : Equiv.Perm m.idx,
      P.scheme.DiagramEq (X := m.host) (Y := m.host)
        (alignJoint (Equiv.refl _) (typeJoint (p := m) F))
        (alignJoint π (typeJoint (p := m) F)) → SameGaloisType m m (Equiv.refl _) π)
    (hmatch : P.scheme.DiagramEq (X := m.host) (Y := r.host)
      (alignJoint (Equiv.refl _) (typeJoint (p := m) F)) (alignJoint e (typeJoint (p := r) F))) :
    SameGaloisType r m e (Equiv.refl _) := by
  let π := d.symm.trans e
  have hdπ : d.trans π = e := by ext; simp [π]
  have H := infra_612_sameGalois_trans_equiv hd π
  rw [hdπ] at H
  have hs := sum_lt_level hν ((lt_aleph0_of_finite m.idx).trans (P.aleph0_lt hν)) hδ
  have hD := infra_78_diagramEq_of_sameGalois H F (hs.trans_le (infra_82_host_level_ge r))
    (hm.symm ▸ hs)
  have hsym := hF π (P.scheme.diagram_trans _ _ _ _ _ _ hmatch hD)
  have hr : #r.idx ≤ ℵ₀ := (mk_congr d).le.trans (lt_aleph0_of_finite m.idx).le
  have h := infra_612_galois_trans_last_base hd hsym.symm.swap_refl ℵ₀ le_rfl (P.aleph0_lt hν) hr hm
  exact hdπ ▸ h

/-- Read a bounded tuple from a dominated pair in any chart of its base which
agrees on the displayed fragment. `f` need not agree with the original base
map elsewhere. The mark over `C` need only be prescribed up to reindexing. -/
theorem infra_84_marked_chart_fragment
    {Pr : StationaryPrescription K oneVertexShape P.scheme}
    (M : MarkedPair K oneVertexShape P.scheme Pr) {ι : Type u}
    (t : ι → Occurrence K oneVertexShape (P.scheme.asSystem M.hμ M.Y)) (ht : #ι < M.μ) :
    ∃ (γ : Type u) (W : γ → Occurrence K oneVertexShape (P.scheme.asSystem M.hμ M.X)), #γ < M.μ ∧
      ∀ {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible} (C T : P.scheme.Object μ hμ)
        (f : SystemArrow K oneVertexShape (P.scheme.asSystem M.hμ M.X) (P.scheme.asSystem hμ C))
        (c : SystemArrow K oneVertexShape (P.scheme.asSystem hμ C) (P.scheme.asSystem hμ T))
        (d : SystemArrow K oneVertexShape (P.scheme.asSystem M.hμ M.Y) (P.scheme.asSystem hμ T)),
        (∃ e, SameGaloisType (asTuple c (by trivial) (fun j => d.mapOcc (M.b j)))
          (Pr.assign hμ C) e (Equiv.refl _)) →
        (∀ j, d.mapOcc (M.incl.mapOcc (W j)) = c.mapOcc (f.mapOcc (W j))) →
        ∀ {κ : Type u} (Z : κ → Occurrence K oneVertexShape (P.scheme.asSystem M.hμ M.X)),
          #κ < M.μ → P.scheme.DiagramEq (X := M.Y) (Y := T)
            (seqJoint t (fun j => M.incl.mapOcc (Z j)))
            (seqJoint (fun i => d.mapOcc (t i)) (fun j => c.mapOcc (f.mapOcc (Z j)))) := by
  let m := asTuple M.incl M.incl_arrow M.b
  let q := asTuple M.incl M.incl_arrow (seqJoint M.b t)
  have : Finite m.idx := Finite.of_equiv _ (M.realEq.trans (Pr.arity M.hμ M.X)).symm
  have hi := (lt_aleph0_of_finite m.idx).le
  have h0 := P.aleph0_lt M.hμ
  have hiν := hi.trans_lt h0
  have hq : #q.idx < M.μ := sum_lt_level M.hμ hiν ht
  obtain ⟨β, F, hβ, hF⟩ := infra_84_mark_permutation_fragment m rfl
  obtain ⟨α, V, hα, hV⟩ := M.dominated ι t ht
  refine ⟨β ⊕ α, Sum.elim F V, sum_lt_level M.hμ hβ hα, ?_⟩
  intro μ hμ C T f c d ⟨e, he⟩ hfix κ Z hκ
  let rC := asTuple c (by trivial : P.scheme.permitted (X := C) (Y := T) c)
    (fun j => d.mapOcc (M.b j))
  let r : TupleOver K oneVertexShape P.scheme M.hμ M.X :=
    ⟨μ, hμ, T, f.comp c, trivial, q.idx, fun i => d.mapOcc (q.val i)⟩
  have hle : M.μ ≤ μ := infra_82_host_level_ge r
  -- The prescribed marginal read along the chart matches the original mark,
  -- initially with an arbitrary permutation.
  obtain ⟨a, ha, -⟩ := Pr.along f trivial
  have : Finite (Pr.assign hμ C).idx := Finite.of_equiv _ (Pr.arity hμ C).symm
  have H := infra_612_galois_trans_last_base ha.symm.unswap_refl M.realizes.symm ℵ₀
    le_rfl h0 (lt_aleph0_of_finite (Pr.assign hμ C).idx).le rfl
  have HR := infra_612_galois_trans_last_base (infra_82_sgt_restrict f trivial he)
    H.swap_refl ℵ₀ le_rfl h0 hi rfl
  have hmatch := P.scheme.diagram_preserved M.Y T d trivial (typeJoint (p := m) F)
    (sum_lt_level M.hμ hiν hβ) ((sum_lt_level M.hμ hiν hβ).trans_le hle)
  have hmarg := pin_mark m (rC.restrict f trivial) rfl (Equiv.refl _) _ HR F hβ hF
    (infra_73_diagramEq_of_eq hmatch (fun k => by cases k <;> rfl) (fun k => by
      rcases k with i | j
      · rfl
      · exact hfix (Sum.inl j)))
  -- Isolation is stated for same-level hosts. Take a level-sized copy of the
  -- joint over the chart, apply isolation there, then read the test back.
  obtain ⟨B, iB, hiB, ys, hcopy⟩ := infra_612_exists_level_copy r hq.le
  let s := asTuple iB hiB ys
  have hsm := (infra_72_sgt_marginal hcopy (Equiv.refl (M.bIdx ⊕ ι))).symm
  have hm' := infra_612_galois_trans_last_base hsm hmarg.swap_refl ℵ₀ le_rfl h0 hi rfl
  have hv := sum_lt_level M.hμ hq hα
  have d₀ := P.scheme.diagram_preserved M.Y T d trivial (typeJoint (p := q) V) hv (hv.trans_le hle)
  have d₁ := infra_78_diagramEq_of_sameGalois hcopy V (hv.trans_le hle) hv
  have d₂ : P.scheme.DiagramEq (X := M.Y) (Y := r.host)
      (alignJoint (Equiv.refl _) (typeJoint (p := q) V))
      (alignJoint (Equiv.refl _) (typeJoint (p := r) V)) :=
    infra_73_diagramEq_of_eq d₀ (fun k => by cases k <;> rfl) (fun k => by
      rcases k with i | j
      · rfl
      · exact hfix (Sum.inr j))
  have hqs := hV s (Equiv.refl _) rfl hm'.symm (P.scheme.diagram_trans _ _ _ _ _ _ d₂ d₁)
  have hz := sum_lt_level M.hμ hq hκ
  have hfull := P.scheme.diagram_trans _ _ _ _ _ _
    (infra_78_diagramEq_of_sameGalois hqs Z hz hz)
    (infra_78_diagramEq_of_sameGalois hcopy.symm Z hz (hz.trans_le hle))
  have htest := infra_73_scheme_comp hfull (Sum.map (Sum.inr : ι → M.bIdx ⊕ ι) (id : κ → κ))
  exact infra_73_diagramEq_of_eq htest (fun k => by cases k <;> rfl) (fun k => by cases k <;> rfl)

end AEC
