module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.infra_82_mark_tied_general

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3405
- step: The marginal of b over C is the mixed free lift of b/A.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (aec.tex 3405 "b/C and b′/C are the prescribed free
extensions"). `Infra84Frame.hb` is only `SameGaloisType` with `P.assign` of `C`.
`StationaryPrescription.along` is the untied `IsFreeLift` of the assignment, which does not
give `General.IsTiedFreeMixed`. The tied reading is `P.TiedAlongGeneral` (aec.tex 3303 "for
every arrow X → X', including an arrow between eligible levels, p_{X'} is the free extension
of p_X"), already a hypothesis of `lemma_8_4`. With `MarkedPair.realizes` and the commuting
square `hsq`, `infra_82_mark_tied_general` is the marginal. No new mixed-transport stub. -/
theorem infra_84_joint_C_marg {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hTA : P.TiedAlongGeneral) (F : Infra84Frame W P) :
    General.IsTiedFreeMixed F.aC
      (asTuple F.M.incl F.M.incl_arrow F.M.b)
      (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx, fun j => F.uT.mapOcc (F.M.b j)⟩ :
        TupleOver K S W F.hμ F.C)
      (Equiv.refl F.M.bIdx) := by
  obtain ⟨e, hb⟩ := F.hb
  have hle : F.M.μ ≤ F.μ := F.hM.symm ▸ F.hνμ.le
  exact infra_82_mark_tied_general P hTA hle F.M.incl F.M.incl_arrow F.cT F.hcT F.aC F.haC
    F.uT F.huT F.hsq F.M.b (fun j => F.uT.mapOcc (F.M.b j)) (Equiv.refl _) F.M.realEq
    F.M.realizes e hb (fun i => by simp only [Equiv.refl_apply])

/-- The same marginal inside `T'`, through `U ≃ U'`. `Infra84Frame.hb'` is the prescribed
type of `b'` over `C`. The source list is the image of `b` under `iso.onY`, matched with
`M'.b` by `iso.preserves_mark`. -/
theorem infra_84_joint_C_marg_prime {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hTA : P.TiedAlongGeneral) (F : Infra84Frame W P) :
    General.IsTiedFreeMixed F.aC'
      (asTuple F.M'.incl F.M'.incl_arrow (fun j => F.iso.onY.mapOcc (F.M.b j)))
      (⟨F.μ, F.hμ, F.Tt', F.cT', F.hcT', F.M.bIdx,
          fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j))⟩ :
        TupleOver K S W F.hμ F.C)
      (Equiv.refl F.M.bIdx) := by
  obtain ⟨e, hb⟩ := F.hb'
  have hle : F.M'.μ ≤ F.μ := F.hM'.symm ▸ F.hνμ.le
  let bimg : F.M.bIdx → Occurrence K S (W.asSystem F.M'.hμ F.M'.Y) :=
    fun j => F.iso.onY.mapOcc (F.M.b j)
  have hA : SameGaloisType (asTuple F.M'.incl F.M'.incl_arrow bimg)
      (P.assign F.M'.hμ F.M'.X) (F.iso.markMap.trans F.M'.realEq) (Equiv.refl _) := by
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩ := F.M'.realizes
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun i => ?_⟩
    have hidx : F.iso.markMap ((F.iso.markMap.trans F.M'.realEq).symm i) =
        F.M'.realEq.symm i := by
      rw [Equiv.symm_trans_apply]
      exact Equiv.apply_symm_apply F.iso.markMap (F.M'.realEq.symm i)
    have hpm := F.iso.preserves_mark ((F.iso.markMap.trans F.M'.realEq).symm i)
    rw [hidx] at hpm
    have hocc : (asTuple F.M'.incl F.M'.incl_arrow bimg).val
        ((F.iso.markMap.trans F.M'.realEq).symm i) =
        (asTuple F.M'.incl F.M'.incl_arrow F.M'.b).val (F.M'.realEq.symm i) := by
      change bimg _ = F.M'.b _
      unfold bimg
      rw [SystemArrow.mapOcc]
      exact hpm
    let φ : Occurrence K S (W.asSystem (asTuple F.M'.incl F.M'.incl_arrow F.M'.b).hν
        (asTuple F.M'.incl F.M'.incl_arrow F.M'.b).host) →
        Occurrence K S (W.asSystem hρ top) :=
      fun x => ⟨x.1, f1.onVertex x.1 x.2⟩
    refine (congrArg φ hocc).trans ?_
    exact hv i
  exact infra_82_mark_tied_general P hTA hle F.M'.incl F.M'.incl_arrow F.cT' F.hcT' F.aC'
    F.haC' F.uT' F.huT' F.hsq' bimg
    (fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j))) (Equiv.refl _)
    (F.iso.markMap.trans F.M'.realEq) hA e hb (fun i => by simp only [bimg, Equiv.refl_apply])

end
end AEC
