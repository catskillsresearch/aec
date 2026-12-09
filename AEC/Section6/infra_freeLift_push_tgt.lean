module

public import AEC.Section6.FreeExtension
public import AEC.Section5.NamedWorkingScheme
public import AEC.Section7.GeneralIsolation
public import AEC.Section7.infra_79s_galois_trans

/-!
- result: Theorem 6.10, internal lemma
- source: aec.tex:2710
- step: push a free lift along a permitted arrow of the target host.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (not a paper statement). The old
`infra_freeLift_congr_tgt` replaced the target by a Galois-equivalent tuple on an
unrelated host. The step that Lemma 8.4 uses is a permitted arrow of the host.
aec.tex 2105: an arrow "sends every list to a D-equal list". `diagram_preserved` needs the
joint list shorter than both levels of that arrow, so the index and the sequence's `τ`
are bounded at `q.ν` and at the level of `H'`. The sequence is named because
`IsFreeLift` hides it. No Lemma 6.9. The host arrow is same-level (`ρ = q.ν`):
`General.AmalgamationAt` is same-level amalgamation (aec.tex 2643), and
`infra_79s_trans_at` composes the Galois witnesses there. `layU` in Lemma 8.4 is
such an arrow, both ends at `M.μ`. -/
theorem infra_freeLift_push_tgt {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {μ ν ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible} {hρ : ρ ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    {p : TupleOver K S W hμ A} {q : TupleOver K S W hν B}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (hf : W.permitted (X := A) (Y := B) f)
    (e : p.idx ≃ q.idx)
    (hGal : SameGaloisType p (q.restrict f hf) e (Equiv.refl q.idx))
    (I : ApproximationSequence p)
    (hmaj : ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hν B)),
      #ι ≤ I.τ →
      ∃ (Z0 : ι → Occurrence K S (W.asSystem hμ A))
        (xs : p.idx ⊕ ι → Occurrence K S (W.asSystem q.hν q.host)),
        IsMajorityValue I Z0 q.hν q.host xs)
    {H' : W.Object ρ hρ}
    (g : SystemArrow K S (W.asSystem q.hν q.host) (W.asSystem hρ H'))
    (hg : W.permitted (X := q.host) (Y := H') g)
    (hap : General.AmalgamationAt W q.hν)
    (hlevel : ρ = q.ν) (hpq : p.ν ≤ q.ν)
    (hidxν : #p.idx < q.ν) (hidxρ : #p.idx < ρ)
    (hτν : I.τ < q.ν) (hτρ : I.τ < ρ) :
    IsFreeLift p
      (⟨ρ, hρ, H', SystemArrow.comp q.incl g, W.comp q.incl g q.incl_arrow hg, q.idx,
          fun i => g.mapOcc (q.val i)⟩ : TupleOver K S W hν B)
      f hf e := by
  classical
  let qR := q.restrict f hf
  let qPush : TupleOver K S W hν B :=
    ⟨ρ, hρ, H', SystemArrow.comp q.incl g, W.comp q.incl g q.incl_arrow hg, q.idx,
      fun i => g.mapOcc (q.val i)⟩
  let qPR := qPush.restrict f hf
  have hMove : SameGaloisType qR qPR (Equiv.refl q.idx) (Equiv.refl q.idx) := by
    dsimp only [qR, qPR]
    refine ⟨ρ, hρ, H', g, SystemArrow.refl (W.asSystem hρ H'), hg,
      W.structural_iso _ _ _ (W.isStructIso_refl _), ?_, ?_⟩
    · intro v
      dsimp only [TupleOver.restrict, SystemArrow.comp, SystemArrow.refl, qPush]
      have hr := Language.Embedding.refl_comp
        (((g.onVertex v).comp (q.incl.onVertex v)).comp (f.onVertex v))
      refine Eq.trans hr.symm ?_
      exact (Language.Embedding.comp_assoc (f.onVertex v) (q.incl.onVertex v) (g.onVertex v)).symm
    · intro i
      simp only [Equiv.refl_symm, SystemArrow.refl, SystemArrow.mapOcc, TupleOver.restrict]
      exact Sigma.ext rfl (heq_of_eq (Language.Embedding.refl_apply _).symm)
  have hhost : qR.ν = q.ν := rfl
  have hpush : qPR.ν ≤ q.ν := le_of_eq hlevel
  have hGal' := infra_79s_trans_at (W := W) hW hap hhost hpq hpush hGal hMove
  refine ⟨hGal', I, ?_⟩
  intro ι Z hι
  obtain ⟨Z0, xs, hxs⟩ := hmaj Z hι
  refine ⟨Z0, fun t => g.mapOcc (xs t), ?_⟩
  unfold IsMajorityValue at hxs ⊢
  have hjointν : #(p.idx ⊕ ι) < q.ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite _ q.hν) hidxν (hι.trans_lt hτν)
  have hjointρ : #(p.idx ⊕ ι) < ρ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite _ hρ) hidxρ (hι.trans_lt hτρ)
  have hpres := W.diagram_preserved q.host H' g hg xs hjointν hjointρ
  have hlist : (fun t => ⟨(xs t).1, g.onVertex (xs t).1 (xs t).2⟩) =
      fun t => g.mapOcc (xs t) := by
    funext t
    simp [SystemArrow.mapOcc]
  rw [hlist] at hpres
  refine le_trans ?_ hxs
  refine Cardinal.mk_le_of_injective
    (f := fun s : {i : I.κIndex // ¬ W.DiagramEq (X := A) (Y := H')
        (seqJoint (I.family i) Z0) (fun t => g.mapOcc (xs t))} =>
      ⟨s.1, fun hgood => s.2 (W.diagram_trans A q.host H'
        (seqJoint (I.family s.1) Z0) xs (fun t => g.mapOcc (xs t)) hgood hpres)⟩)
    ?_
  intro s₁ s₂ hs
  apply Subtype.ext
  have hval := congrArg Subtype.val hs
  exact hval

end
end AEC
