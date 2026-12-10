module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.infra_84_joint_U_ext
public import AEC.Section8.infra_84_joint_U_marg
public import AEC.Section7.GeneralPackage
public import AEC.Section7.infra_72s_same_level_congr

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3412
- step: Inside the layout, the joint with the mark is the free lift over A_{H'}.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3412): inside layout (8), all at level `ν`, Lemma 7.2 gives the free lift
of `tp(b, u/A)` over `A_{H'}`. The extension and the free marginal are
`infra_84_joint_U_ext` and `infra_84_joint_U_marg`. Membership `F.ν ∈ F.T` is the chained
tail (`F.ready.same`). One `IsFreeLift`, not the joint with a tuple `z` and not the reading
in `T`. `ℵ₀ < M.μ` is `(TT.mem (F.ready.hembed)).2.1`. `A_{H'}` is an object at `B.base.hμ`;
`hlev'` equates the cardinals, and `▸` does not retarget `W.Object`. -/
theorem infra_84_joint_U {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hpack : IsWorkingPackage W) {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (hiso : IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)) (Equiv.refl (F.M.bIdx ⊕ ι)))
    (hext : SameGaloisType
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      ((⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx ⊕ ι,
          Sum.elim (fun j => B.layU.mapOcc (F.M.b j)) (fun i => B.layU.mapOcc (u i))⟩ :
          TupleOver K S W B.base.hμ B.AH).restrict B.aAH B.haAH)
      (Equiv.refl _) (Equiv.refl _))
    (hmarg : IsFreeLift
      (asTuple F.M.incl F.M.incl_arrow F.M.b)
      (⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx,
          fun j => B.layU.mapOcc (F.M.b j)⟩ : TupleOver K S W B.base.hμ B.AH)
      B.aAH B.haAH (Equiv.refl F.M.bIdx)) :
    IsFreeLift
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      (⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => B.layU.mapOcc (F.M.b j)) (fun i => B.layU.mapOcc (u i))⟩ :
        TupleOver K S W B.base.hμ B.AH)
      B.aAH B.haAH (Equiv.refl (F.M.bIdx ⊕ ι)) := by
  classical
  obtain ⟨TT, hsub⟩ := F.ready.hembed
  have hbig : ℵ₀ < F.M.μ := F.hM.symm ▸ (TT.mem (hsub F.hνT)).2.1
  let q := asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)
  let qB : TupleOver K S W B.base.hμ B.AH :=
    ⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx ⊕ ι,
      Sum.elim (fun j => B.layU.mapOcc (F.M.b j)) (fun i => B.layU.mapOcc (u i))⟩
  have hbFin : #F.M.bIdx < ℵ₀ := by
    haveI : Finite F.M.bIdx :=
      Finite.of_equiv (Fin P.n) (F.M.realEq.trans (P.arity F.M.hμ F.M.X)).symm
    exact Cardinal.lt_aleph0_of_finite _
  have hι : #ι < F.M.μ := F.hM.symm ▸ hu
  have hlen : #q.idx < F.M.μ := by
    change #(F.M.bIdx ⊕ ι) < F.M.μ
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite _ F.M.hμ)
      (hbFin.trans_le (W.eligible_infinite _ F.M.hμ)) hι
  let σ : Cardinal.{u} := #q.idx + ℵ₀
  have hσℵ : ℵ₀ ≤ σ := le_add_left (le_refl ℵ₀)
  have hσidx : #q.idx ≤ σ := le_add_right (le_refl #q.idx)
  have hσlt : σ < F.M.μ :=
    Cardinal.add_lt_of_lt (W.eligible_infinite _ F.M.hμ) hlen hbig
  have hmem : F.M.μ ∈ F.T := F.hM.symm ▸ F.hνT
  have h72 := infra_72s_same_level_congr B.hlev'
    (hν := B.base.hμ) (hμ := F.M.hμ)
    (F.ready.same F.M.μ hmem σ hσℵ hσlt)
  have hsrc : q.marginal (Equiv.refl (F.M.bIdx ⊕ ι)) =
      asTuple F.M.incl F.M.incl_arrow F.M.b := by
    unfold TupleOver.marginal
    congr
  have htgt : qB.marginal
      ((Equiv.refl (F.M.bIdx ⊕ ι)).symm.trans (Equiv.refl (F.M.bIdx ⊕ ι))) =
      (⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx,
          fun j => B.layU.mapOcc (F.M.b j)⟩ : TupleOver K S W B.base.hμ B.AH) := by
    unfold TupleOver.marginal
    congr
  have hmarg' : IsFreeLift
      (q.marginal (Equiv.refl (F.M.bIdx ⊕ ι)))
      (qB.marginal ((Equiv.refl (F.M.bIdx ⊕ ι)).symm.trans (Equiv.refl (F.M.bIdx ⊕ ι))))
      B.aAH B.haAH (Equiv.refl F.M.bIdx) := by
    cases hsrc
    cases htgt
    exact hmarg
  suffices key :
      ∀ (κ : Cardinal.{u}) (hκ : κ = B.base.μ) (hμM : κ ∈ W.eligible)
        (hpackX : W.Object κ hμM) (hq : TupleOver K S W hμM hpackX)
        (harr : SystemArrow K S (W.asSystem hμM hpackX) (W.asSystem B.base.hμ B.AH))
        (hperm : W.permitted (X := hpackX) (Y := B.AH) harr)
        (e : hq.idx ≃ F.M.bIdx ⊕ ι),
        hq.ν = κ → qB.ν = κ → #hq.idx ≤ σ → #hq.idx < κ →
        IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι) hq e →
        SameGaloisType hq (qB.restrict harr hperm) e (Equiv.refl qB.idx) →
        IsFreeLift (hq.marginal e)
          (qB.marginal (e.symm.trans e)) harr hperm (Equiv.refl F.M.bIdx) →
        IsFreeLift hq qB harr hperm e by
    exact key F.M.μ B.hlev'.symm F.M.hμ F.M.X q B.aAH B.haAH
      (Equiv.refl (F.M.bIdx ⊕ ι)) rfl rfl hσidx hlen hiso hext hmarg'
  intro κ hκ hμM hpackX hq harr hperm e hqν hqBν hcard hlenκ hiso' hext' hmarg''
  subst hκ
  have hp : hμM = B.base.hμ := proof_irrel hμM B.base.hμ
  subst hp
  exact (h72 B.base.hμ hpackX hq e hqν hcard hlenκ hiso' B.AH harr hperm qB e
    hqBν hext' hmarg'').1

end
end AEC
