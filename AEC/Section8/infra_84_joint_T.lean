module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.infra_84_joint_C_marg
public import AEC.Section8.infra_84_joint_restrict
public import AEC.Section8.infra_84_layout_tiedFree
public import AEC.Section8.infra_84_T_section
public import AEC.Section8.infra_84_joint_params
public import AEC.Section7.infra_79s_tied_type
public import AEC.Section7.infra_79s_galois_trans

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3412
- step: Lemma 7.2 gives the joint type inside T.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3412): "Lemma 7.2 determines its joint type." For a bounded tuple `u` of
`U` and a bounded tuple `z` of `A_{H'}`, the joint type of `(u, b, z)` inside `T` equals its
type in layout (8). REPAIR OF STUB DECOMPOSITION (aec.tex 2710 "There is a specified actual
type p_B over B, called its free lift"). `infra_84_joint_restrict` is the `T` reading as
`IsTiedFreeMixed` along `aAH`. `infra_84_T_section` replaces that reading by one hosted at
`B.base.μ` (aec.tex 2802). `infra_84_layout_tiedFree` is the layout tuple at that same level.
`F.ready.unique` identifies those two lifts. Their witness compresses to the level of
`A_{H'}`, and Corollary 6.7 (`F.ready.h67`) pushes that amalgam into `Tt` along the section
arrow, which is the equality of the `T` reading with the layout. `infra_84_joint_params`
adjoins `z`. `hTA` is the hypothesis already on `infra_84_built`. One `SameGaloisType`,
not the `T'` reading. -/
theorem infra_84_joint_T {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (_hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    {F : Infra84Frame W P} (B : Infra84Built F)
    (_hmarg : Infra84Marg B) {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (_hiso : IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)) (Equiv.refl (F.M.bIdx ⊕ ι)))
    {β : Type u} (z : β → Occurrence K S (W.asSystem B.base.hμ B.AH)) (hz : #β < F.ν) :
    SameGaloisType (B.jointT u z) (B.jointUH u z) (Equiv.refl _) (Equiv.refl _) := by
  classical
  have hfact : SystemArrow.comp B.aAH B.jAH = F.aC := by
    apply SystemArrow.ext
    intro v
    have htri := congrArg (fun g => g.onVertex v) B.htri
    have hcor := congrArg (fun g => g.onVertex v) B.hcor
    have hV := congrArg (fun g => g.onVertex v) B.hV
    change (B.emb.onVertex v).comp (B.iAV.onVertex v) = B.aAH.onVertex v at htri
    change (B.jAH.onVertex v).comp (B.emb.onVertex v) = B.jVC.onVertex v at hcor
    change (B.jVC.onVertex v).comp (B.iAV.onVertex v) = F.aC.onVertex v at hV
    change (B.jAH.onVertex v).comp (B.aAH.onVertex v) = F.aC.onVertex v
    rw [← htri, (Language.Embedding.comp_assoc (B.iAV.onVertex v) (B.emb.onVertex v)
      (B.jAH.onVertex v)).symm, hcor, hV]
  have hmargC := infra_84_joint_C_marg hTA F
  have hC := infra_84_joint_C _hpack B u hu _hiso hmargC
  have hrest := infra_84_joint_restrict B u hu hC hfact
  obtain ⟨hostS, -, incl, -, hincl, -, jS, -, hjS, -, val, -, hcS, -, hvS, -, hgal, -⟩ :=
    infra_84_T_section _hpack B u hu
  let p := asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)
  let qS : TupleOver K S W B.base.hμ B.AH :=
    ⟨B.base.μ, B.base.hμ, hostS, incl, hincl, F.M.bIdx ⊕ ι, val⟩
  let qU : TupleOver K S W B.base.hμ B.AH :=
    ⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx ⊕ ι,
      Sum.elim (fun j => B.layU.mapOcc (F.M.b j)) (fun i => B.layU.mapOcc (u i))⟩
  have hidx : #p.idx < F.M.μ := by
    have hι : #ι < F.M.μ := F.hM.symm ▸ hu
    haveI : Finite F.M.bIdx :=
      Finite.of_equiv (Fin P.n) (F.M.realEq.trans (P.arity F.M.hμ F.M.X)).symm
    have hb : #F.M.bIdx < ℵ₀ := Cardinal.lt_aleph0_of_finite _
    change #(F.M.bIdx ⊕ ι) < F.M.μ
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite _ F.M.hμ)
      (hb.trans_le (W.eligible_infinite _ F.M.hμ)) hι
  have hleT : F.M.μ ≤ F.μ := F.hM.symm ▸ F.hνμ.le
  have hleS : F.M.μ ≤ B.base.μ := le_of_eq B.hlev'.symm
  let qT0 :=
    (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
      TupleOver K S W F.hμ F.C).restrict B.jAH B.hjAH
  have htiedS : General.IsTiedFreeMixed B.aAH p qS (Equiv.refl (F.M.bIdx ⊕ ι)) := by
    have hmove := infra_79s_tiedFreeMixed_right_congr (q := p) (qB := qT0) (qB' := qS)
      B.aAH (Equiv.refl p.idx) (Equiv.refl qT0.idx) hrest hgal hidx hleT hleS
    rw [← Equiv.trans_refl (Equiv.refl (F.M.bIdx ⊕ ι))]
    exact hmove
  have hlay := infra_84_layout_tiedFree _hpack hTA B u hu _hiso
  have hmemM : F.M.μ ∈ F.T := F.hM.symm ▸ F.hνT
  have hmemB : B.base.μ ∈ F.T := B.hlev'.symm ▸ hmemM
  have huniq := F.ready.unique F.M.μ B.base.μ hmemM hmemB F.M.hμ B.base.hμ hleS
    B.aAH B.haAH p qS qU (Equiv.refl _) (Equiv.refl _) rfl hidx rfl B.hlev'.symm htiedS hlay
  rcases huniq with ⟨ρ, hρ, top, fS, fU, hfS, hfU, hcomm, hvalU⟩
  obtain ⟨D, _jD, fU', fS', hfU', hfS', hUj, hSj⟩ :=
    infra_79s_compress _hpack fU fS hfU hfS hleS
  have hlt : B.base.μ < F.μ := B.hlev'.symm ▸ (F.hM.symm ▸ F.hνμ)
  obtain ⟨k, hk, hfk⟩ := F.ready.h67 hmemB F.hμT B.base.hμ F.hμ hlt
    hostS D F.Tt fS' jS hfS' hjS
  have hTU : SameGaloisType qT0 qU (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨F.μ, F.hμ, F.Tt, SystemArrow.refl _, fU'.comp k,
      W.structural_iso _ _ _ (W.isStructIso_refl _), W.comp _ _ hfU' hk, ?_, ?_⟩
    · intro v
      ext x
      change qT0.incl.onVertex v x =
        k.onVertex v (fU'.onVertex v (qU.incl.onVertex v x))
      have hsec := DFunLike.congr_fun (congrArg (fun g => g.onVertex v) hcS) x
      have hpush := DFunLike.congr_fun (congrArg (fun g => g.onVertex v) hfk) (incl.onVertex v x)
      have hfacS := DFunLike.congr_fun (congrArg (fun g => g.onVertex v) hSj) (incl.onVertex v x)
      have hfacU := DFunLike.congr_fun (congrArg (fun g => g.onVertex v) hUj)
        (qU.incl.onVertex v x)
      have hsq := DFunLike.congr_fun (hcomm v) x
      change jS.onVertex v (incl.onVertex v x) = qT0.incl.onVertex v x at hsec
      change k.onVertex v (fS'.onVertex v (incl.onVertex v x)) = jS.onVertex v (incl.onVertex v x)
        at hpush
      change _jD.onVertex v (fS'.onVertex v (incl.onVertex v x)) =
        fS.onVertex v (qS.incl.onVertex v x) at hfacS
      change _jD.onVertex v (fU'.onVertex v (qU.incl.onVertex v x)) =
        fU.onVertex v (qU.incl.onVertex v x) at hfacU
      change fS.onVertex v (qS.incl.onVertex v x) = fU.onVertex v (qU.incl.onVertex v x) at hsq
      change qT0.incl.onVertex v x = k.onVertex v (fU'.onVertex v (qU.incl.onVertex v x))
      have hmid : fS'.onVertex v (incl.onVertex v x) =
          fU'.onVertex v (qU.incl.onVertex v x) := by
        apply (_jD.onVertex v).injective
        exact hfacS.trans (hsq.trans hfacU.symm)
      exact hsec.symm.trans (hpush.symm.trans (congrArg (k.onVertex v) hmid))
    · intro i
      have hv := hvS i
      have htop := hvalU i
      change fS.mapOcc (qS.val i) = fU.mapOcc (qU.val i) at htop
      change qT0.val i = (fU'.comp k).mapOcc (qU.val i)
      rw [SystemArrow.mapOcc_comp]
      have hsec : jS.mapOcc (qS.val i) = qT0.val i := hv
      have hpush : k.mapOcc (fS'.mapOcc (qS.val i)) = jS.mapOcc (qS.val i) := by
        rw [← SystemArrow.mapOcc_comp, hfk]
      have heq : fS'.mapOcc (qS.val i) = fU'.mapOcc (qU.val i) := by
        apply SystemArrow.mapOcc_injective _jD
        rw [← SystemArrow.mapOcc_comp, ← SystemArrow.mapOcc_comp, hSj, hUj]
        exact htop
      rw [← heq, hpush, hsec]
  exact infra_84_joint_params B u hu z hz hTU

end
end AEC
