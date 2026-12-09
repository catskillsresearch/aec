module

public import AEC.Section6.FreeExtension
public import AEC.Section6.GaloisCrossLevel
public import AEC.Section7.GeneralIsolation
public import AEC.Section7.infra_79s_galois_trans
public import AEC.Section7.infra_79s_tied_congr

/-!
- result: Theorem 6.10, internal lemma
- source: aec.tex:2710
- step: move a free lift across a Galois identification of the source tuple.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (not a paper statement). Replacing the source by a
Galois-equivalent tuple is transitivity of Galois types (`infra_79s_trans_at`), which
needs `IsWorkingPackage` and `General.AmalgamationAt` at the common host level, and the
sequence moves by `infra_79s_diagramEq_of_sameGalois`, which needs `#p.idx < μ` and
`I.τ < μ`. Both hosts sit at the base level `μ`, and the target host is at most `μ`.
At Lemma 8.4's ready levels the tuples are shorter than `ν` and amalgamation holds on
the retraction subclass. The sequence is named so the bound on `τ` can be assumed. -/
theorem infra_freeLift_congr_src {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    {p p' : TupleOver K S W hμ A} {q : TupleOver K S W hν B}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    (e : p.idx ≃ q.idx) (e' : p.idx ≃ p'.idx)
    (hap : General.AmalgamationAt W p.hν)
    (hpν : p.ν = μ) (hp'ν : p'.ν = μ) (hqν : q.ν ≤ μ)
    (hidx : #p.idx < μ)
    (I : ApproximationSequence p) (hτ : I.τ < μ)
    (hmaj : ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hν B)),
      #ι ≤ I.τ →
      ∃ (Z0 : ι → Occurrence K S (W.asSystem hμ A))
        (xs : p.idx ⊕ ι → Occurrence K S (W.asSystem q.hν q.host)),
        IsMajorityValue I Z0 q.hν q.host xs)
    (hGal : SameGaloisType p (q.restrict f hf) e (Equiv.refl q.idx))
    (hs : SameGaloisType p p' e' (Equiv.refl p'.idx)) :
    IsFreeLift p' q f hf (e'.symm.trans e) := by
  classical
  have hp'le : p'.ν ≤ p.ν := by rw [hp'ν, hpν]
  have hqle : (q.restrict f hf).ν ≤ p.ν := by
    change q.ν ≤ p.ν
    exact hqν.trans (le_of_eq hpν.symm)
  have h1 : SameGaloisType p' p e'.symm (Equiv.refl p.idx) :=
    SameGaloisType.unswap_refl hs.symm
  have h2 : SameGaloisType p (q.restrict f hf) (Equiv.refl p.idx) e.symm :=
    SameGaloisType.swap_refl hGal
  have hTrans := infra_79s_trans_at (W := W) hW hap rfl hp'le hqle h1 h2
  have hGal' : SameGaloisType p' (q.restrict f hf) (e'.symm.trans e) (Equiv.refl q.idx) := by
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩ := hTrans
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun j => ?_⟩
    have hvj := hv (e.symm j)
    have hL : (e'.symm.trans e).symm j = e'.symm.symm (e.symm j) :=
      Equiv.symm_trans_apply _ _ _
    have hR : (Equiv.refl (q.restrict f hf).idx).symm j = (e.symm).symm (e.symm j) := by
      rw [Equiv.refl_symm, Equiv.symm_symm, Equiv.apply_symm_apply]
      exact (Equiv.refl_apply j).symm
    let ψ (t : p'.idx) : Occurrence K S (W.asSystem hρ top) :=
      ⟨(p'.val t).1, f1.onVertex (p'.val t).1 (p'.val t).2⟩
    let φ (t : (q.restrict f hf).idx) : Occurrence K S (W.asSystem hρ top) :=
      ⟨((q.restrict f hf).val t).1,
        f2.onVertex ((q.restrict f hf).val t).1 ((q.restrict f hf).val t).2⟩
    exact (congrArg ψ hL).trans (hvj.trans (congrArg φ hR).symm)
  have hsum : ∀ {β : Type u}, #β ≤ I.τ → #(p'.idx ⊕ β) < μ := by
    intro β hβ
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, ← Cardinal.mk_congr e']
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hidx (hβ.trans_lt hτ)
  let I' : ApproximationSequence p' :=
    infra_79s_seq_diagram_transfer e' I (fun {β} Z hβ => by
      have D := infra_79s_diagramEq_of_sameGalois hs Z
        (by rw [hpν]; exact hsum hβ) (by rw [hp'ν]; exact hsum hβ)
      have DR := (W.diagram_reindex p.host p'.host
        (Equiv.sumCongr e'.symm (Equiv.refl β))
        (alignJoint e' (typeJoint (p := p) Z))
        (alignJoint (Equiv.refl p'.idx) (typeJoint (p := p') Z))).mp D
      refine infra_79s_dEq_transport DR (Equiv.refl _) ?_ ?_
      · rintro (k | x)
        · change p.val k = p.val (e'.symm (e' k))
          rw [Equiv.symm_apply_apply]
        · rfl
      · rintro (k | x)
        · change p'.val (e' k) = p'.val (e' k)
          rfl
        · rfl)
  refine ⟨hGal', I', ?_⟩
  intro ι Z hι
  obtain ⟨Z0, xs, hxs⟩ := hmaj Z hι
  refine ⟨Z0, reindexJoint e' xs, ?_⟩
  have hiff : ∀ i : I.κIndex,
      W.DiagramEq (X := A) (Y := q.host) (seqJoint (I'.family i) Z0) (reindexJoint e' xs) ↔
      W.DiagramEq (X := A) (Y := q.host) (seqJoint (I.family i) Z0) xs := by
    intro i
    have hre := W.diagram_reindex A q.host (Equiv.sumCongr e' (Equiv.refl ι))
      (seqJoint (I.family i) Z0) xs
    have hL : (fun b => seqJoint (I.family i) Z0 ((Equiv.sumCongr e' (Equiv.refl ι)).symm b)) =
        seqJoint (I'.family i) Z0 := by
      funext b
      cases b with
      | inl k =>
        simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, seqJoint,
          Equiv.refl_symm, Equiv.symm_symm, I', infra_79s_seq_diagram_transfer]
      | inr j =>
        simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr, seqJoint,
          Equiv.refl_symm, Equiv.refl_apply]
    have hR : (fun b => xs ((Equiv.sumCongr e' (Equiv.refl ι)).symm b)) =
        reindexJoint e' xs := by
      funext b
      cases b with
      | inl k =>
        simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, reindexJoint,
          Equiv.refl_symm]
      | inr j =>
        simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr, reindexJoint,
          Equiv.refl_symm, Equiv.refl_apply]
    rw [hL, hR] at hre
    exact hre.symm
  have hcard : #{i : I.κIndex //
      ¬ W.DiagramEq (X := A) (Y := q.host) (seqJoint (I'.family i) Z0) (reindexJoint e' xs)} =
      #{i : I.κIndex //
      ¬ W.DiagramEq (X := A) (Y := q.host) (seqJoint (I.family i) Z0) xs} := by
    apply Cardinal.mk_congr
    refine ⟨fun s => ⟨s.1, fun hgood => s.2 ((hiff s.1).mpr hgood)⟩,
      fun s => ⟨s.1, fun hgood => s.2 ((hiff s.1).mp hgood)⟩, ?_, ?_⟩
    · intro s
      cases s
      rfl
    · intro s
      cases s
      rfl
  unfold IsMajorityValue at hxs ⊢
  exact hcard.symm ▸ hxs

end
end AEC
