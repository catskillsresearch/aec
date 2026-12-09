module

public import AEC.Section8.Lemma84Layout
public import AEC.Section7.RelativeIsolation

/-!
- result: Lemma 8.4, internal lemma
- source: aec.tex:3412
- step: the image of an isolated joint under U ≃ U' is isolated over A.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

private noncomputable def vertexEquiv {L : Language} {M N : Type u} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) (hb : Function.Bijective (f : M → N)) : M ≃[L] N where
  toFun := f
  invFun := (Equiv.ofBijective (f : M → N) hb).invFun
  left_inv := (Equiv.ofBijective (f : M → N) hb).left_inv
  right_inv := (Equiv.ofBijective (f : M → N) hb).right_inv
  map_fun' := f.map_fun'
  map_rel' := f.map_rel'

/-- Inverse of a vertexwise bijective permitted arrow. Each inverse embedding is strong by
coherence with the identity, and the arrow is permitted by scheme coherence. The round trip
is `Language.Equiv.self_comp_symm_toEmbedding`. -/
private noncomputable def arrowInv {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    (hb : ∀ v, Function.Bijective (f.onVertex v)) :
    SystemArrow K S (W.asSystem hν Y) (W.asSystem hμ X) where
  onVertex v := (vertexEquiv (f.onVertex v) (hb v)).symm.toEmbedding
  onVertex_strong v := by
    let e := vertexEquiv (f.onVertex v) (hb v)
    have hround : (f.onVertex v).comp e.symm.toEmbedding =
        Language.Embedding.refl K.τ ((W.asSystem hν Y).obj v).carrier :=
      e.self_comp_symm_toEmbedding
    exact K.coherence e.symm.toEmbedding (Language.Embedding.refl K.τ _) (f.onVertex v)
      (K.strong_refl _ ((W.asSystem hν Y).inK v)) (f.onVertex_strong v) hround
  comm := by
    intro i j h
    ext x
    let ei := vertexEquiv (f.onVertex i) (hb i)
    let ej := vertexEquiv (f.onVertex j) (hb j)
    have hfcomm := DFunLike.congr_fun (f.comm h) (ei.symm x)
    simp only [Language.Embedding.comp_apply] at hfcomm
    have hEi : (f.onVertex i) (ei.symm x) = x := by
      change ei (ei.symm x) = x
      exact ei.apply_symm_apply x
    rw [hEi] at hfcomm
    have hEj : ej.symm ((f.onVertex j) (((W.asSystem hμ X).edge h) (ei.symm x))) =
        ((W.asSystem hμ X).edge h) (ei.symm x) := by
      change ej.symm (ej _) = _
      exact ej.symm_apply_apply _
    have hgoal := congrArg ej.symm hfcomm
    rw [hEj] at hgoal
    exact hgoal.symm

private theorem arrowInv_perm {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    (hf : W.permitted (X := X) (Y := Y) f)
    (hb : ∀ v, Function.Bijective (f.onVertex v)) :
    W.permitted (X := Y) (Y := X) (arrowInv f hb) := by
  have hround : ∀ v, (f.onVertex v).comp ((arrowInv f hb).onVertex v) =
      (SystemArrow.refl (W.asSystem hν Y)).onVertex v := by
    intro v
    let e := vertexEquiv (f.onVertex v) (hb v)
    dsimp [arrowInv, SystemArrow.refl]
    exact e.self_comp_symm_toEmbedding
  exact W.coherent (arrowInv f hb) (SystemArrow.refl (W.asSystem hν Y)) f
    (W.structural_iso _ _ _ (W.isStructIso_refl _)) hf hround

/-- REPAIR OF STUB DECOMPOSITION (aec.tex 3412 "each bounded tuple of U, together with b,
is isolated over A", and 3413 "The argument applies both to (8) and to the specified image
inside T'"). `F.iso` is the specified isomorphism `U ≃ U'` over `A`. Parameters travel by
`iso.onX` and entries by `iso.onY`; the inverse direction is `arrowInv`. -/
theorem infra_84_iso_isolated {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (F : Infra84Frame W P)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (hiso : IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      (Equiv.refl (F.M.bIdx ⊕ ι))) :
    IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M'.incl F.M'.incl_arrow
        (seqJoint (fun j => F.iso.onY.mapOcc (F.M.b j))
          (fun i => F.iso.onY.mapOcc (u i))))
      (Equiv.refl (F.M.bIdx ⊕ ι)) := by
  classical
  obtain ⟨β, Z, hβ, hfrag⟩ := hiso
  let q := asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)
  let bImg := fun j => F.iso.onY.mapOcc (F.M.b j)
  let uImg := fun i => F.iso.onY.mapOcc (u i)
  let qI := asTuple F.M'.incl F.M'.incl_arrow (seqJoint bImg uImg)
  let Z' : β → Occurrence K S (W.asSystem F.M'.hμ F.M'.X) :=
    fun a => F.iso.onX.mapOcc (Z a)
  refine ⟨β, Z', ?_, ?_⟩
  · exact F.hM'.symm ▸ (F.hM ▸ hβ)
  · intro q' e' hqν hmarg hD
    let q0 : TupleOver K S W F.M.hμ F.M.X :=
      ⟨q'.ν, q'.hν, q'.host, SystemArrow.comp F.iso.onX q'.incl,
        W.comp F.iso.onX q'.incl F.iso.onX_arrow q'.incl_arrow, q'.idx, q'.val⟩
    have hq0ν : q0.ν = F.M.μ := by
      change q'.ν = F.M.μ
      exact F.hM.symm ▸ (F.hM' ▸ hqν)
    have hmarg0 : SameGaloisType (q.marginal (Equiv.refl (F.M.bIdx ⊕ ι)))
        (q0.marginal e') (Equiv.refl F.M.bIdx) (Equiv.refl F.M.bIdx) := by
      rcases hmarg with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
      refine ⟨ρ, hρ, top, SystemArrow.comp F.iso.onY f1, f2,
        W.comp F.iso.onY f1 F.iso.onY_arrow hf1, hf2, ?_, ?_⟩
      · intro v
        have hc' := hc v
        have hcomm := congrArg (fun g => g.onVertex v) F.iso.comm
        dsimp only [TupleOver.marginal, SystemArrow.comp] at hc' ⊢
        have hassoc := Language.Embedding.comp_assoc (q.incl.onVertex v)
          (F.iso.onY.onVertex v) (f1.onVertex v)
        have hassoc' := Language.Embedding.comp_assoc (F.iso.onX.onVertex v)
          (q'.incl.onVertex v) (f2.onVertex v)
        have hstep : ((f1.onVertex v).comp (F.iso.onY.onVertex v)).comp (q.incl.onVertex v) =
            (f2.onVertex v).comp ((q'.incl.onVertex v).comp (F.iso.onX.onVertex v)) := by
          refine hassoc.symm.trans ?_
          refine (congrArg (fun emb => (f1.onVertex v).comp emb) hcomm).trans ?_
          refine (Language.Embedding.comp_assoc (F.iso.onX.onVertex v) (F.M'.incl.onVertex v)
            (f1.onVertex v)).trans ?_
          refine (congrArg (fun emb => emb.comp (F.iso.onX.onVertex v)) hc').trans ?_
          exact hassoc'
        exact hstep
      · intro i
        have hv' := hv i
        simp only [TupleOver.marginal, SystemArrow.comp, SystemArrow.mapOcc, Equiv.refl_symm,
          Equiv.refl_apply, q, qI, q0, bImg, seqJoint] at hv' ⊢
        exact hv'
    have hD0 : W.DiagramEq (X := q.host) (Y := q0.host)
        (alignJoint (Equiv.refl (F.M.bIdx ⊕ ι)) (typeJoint (p := q) Z))
        (alignJoint e' (typeJoint (p := q0) Z)) := by
      let L := alignJoint (Equiv.refl (F.M.bIdx ⊕ ι)) (typeJoint (p := q) Z)
      have hbFin : #F.M.bIdx < ℵ₀ := by
        haveI : Finite F.M.bIdx :=
          Finite.of_equiv (Fin P.n) (F.M.realEq.trans (P.arity F.M.hμ F.M.X)).symm
        exact Cardinal.lt_aleph0_of_finite _
      have hιμ : #ι < F.M.μ := F.hM.symm ▸ hu
      have hidx : #(F.M.bIdx ⊕ ι) < F.M.μ := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite _ F.M.hμ)
          (hbFin.trans_le (W.eligible_infinite _ F.M.hμ)) hιμ
      have hsize : #((F.M.bIdx ⊕ ι) ⊕ β) < F.M.μ := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite _ F.M.hμ) hidx hβ
      have hsize' : #((F.M.bIdx ⊕ ι) ⊕ β) < F.M'.μ := F.hM'.symm ▸ (F.hM ▸ hsize)
      have hpres := W.diagram_preserved F.M.Y F.M'.Y F.iso.onY F.iso.onY_arrow L hsize hsize'
      have himg : (fun t => ⟨(L t).1, F.iso.onY.onVertex (L t).1 (L t).2⟩) =
          alignJoint (Equiv.refl (F.M.bIdx ⊕ ι)) (typeJoint (p := qI) Z') := by
        funext t
        cases t with
        | inl j =>
          cases j with
          | inl a =>
            simp [L, q, qI, bImg, alignJoint, typeJoint, seqJoint, SystemArrow.mapOcc,
              Equiv.refl_symm, Equiv.refl_apply]
            rfl
          | inr b =>
            simp [L, q, qI, uImg, alignJoint, typeJoint, seqJoint, SystemArrow.mapOcc,
              Equiv.refl_symm, Equiv.refl_apply]
            rfl
        | inr a =>
          have hcomm := congrArg (fun g => g.onVertex (Z a).1) F.iso.comm
          apply Sigma.ext
          · rfl
          · exact heq_of_eq (DFunLike.congr_fun hcomm (Z a).2)
      have hpres' := himg ▸ hpres
      have hright : alignJoint e' (typeJoint (p := q') Z') =
          alignJoint e' (typeJoint (p := q0) Z) := by
        funext t
        cases t with
        | inl j =>
          simp [alignJoint, typeJoint, q0, Equiv.refl_apply]
        | inr a =>
          simp [alignJoint, typeJoint, q0, Z', SystemArrow.comp, SystemArrow.mapOcc]
          rfl
      have hD' : W.DiagramEq (X := F.M'.Y) (Y := q'.host)
          (alignJoint (Equiv.refl (F.M.bIdx ⊕ ι)) (typeJoint (p := qI) Z'))
          (alignJoint e' (typeJoint (p := q0) Z)) :=
        hright ▸ hD
      exact W.diagram_trans F.M.Y F.M'.Y q'.host L _ _ hpres' hD'
    have hwhole := hfrag q0 e' hq0ν hmarg0 hD0
    rcases hwhole with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
    let gY := arrowInv F.iso.onY F.isoY
    have hgY := arrowInv_perm F.iso.onY F.iso.onY_arrow F.isoY
    let gBack : SystemArrow K S (W.asSystem qI.hν qI.host) (W.asSystem q.hν q.host) := gY
    have hgBack : W.permitted (X := qI.host) (Y := q.host) gBack := hgY
    refine ⟨ρ, hρ, top, SystemArrow.comp gBack f1, f2,
      W.comp gBack f1 hgBack hf1, hf2, ?_, ?_⟩
    · intro v
      have hc' := hc v
      let e := vertexEquiv (F.iso.onY.onVertex v) (F.isoY v)
      have hback : ∀ z, gBack.onVertex v (F.iso.onY.onVertex v z) = z := by
        intro z
        change e.symm (e z) = z
        exact e.symm_apply_apply z
      have hcomm := congrArg (fun g => g.onVertex v) F.iso.comm
      apply Language.Embedding.ext
      intro y
      obtain ⟨x, hx⟩ := (F.isoX v).2 y
      have happ := DFunLike.congr_fun hc' x
      have hcomm' := DFunLike.congr_fun hcomm x
      dsimp only [SystemArrow.comp] at hcomm'
      rw [Language.Embedding.comp_apply, Language.Embedding.comp_apply] at hcomm'
      rw [← hx]
      change (f1.onVertex v)
          (gBack.onVertex v (F.M'.incl.onVertex v ((F.iso.onX.onVertex v) x))) =
          (f2.onVertex v) ((q'.incl.onVertex v) ((F.iso.onX.onVertex v) x))
      have harg :
          gBack.onVertex v (F.M'.incl.onVertex v ((F.iso.onX.onVertex v) x)) =
            F.M.incl.onVertex v x :=
        (congrArg (gBack.onVertex v) hcomm'.symm).trans (hback (F.M.incl.onVertex v x))
      have happ' :
          (f1.onVertex v) (F.M.incl.onVertex v x) =
            (f2.onVertex v) ((q'.incl.onVertex v) ((F.iso.onX.onVertex v) x)) := by
        change (f1.onVertex v) (q.incl.onVertex v x) =
          (f2.onVertex v) (q0.incl.onVertex v x) at happ
        simp only [q, q0, Language.Embedding.comp_apply] at happ
        exact happ
      exact (congrArg (f1.onVertex v) harg).trans happ'
    · intro i
      have hv' := hv i
      let occ := q.val ((Equiv.refl (F.M.bIdx ⊕ ι)).symm i)
      let e := vertexEquiv (F.iso.onY.onVertex occ.1) (F.isoY occ.1)
      have hback : gBack.onVertex occ.1 (F.iso.onY.onVertex occ.1 occ.2) = occ.2 := by
        change e.symm (e occ.2) = occ.2
        exact e.symm_apply_apply occ.2
      have hfst := (Sigma.ext_iff.mp hv').1
      have hsnd := (Sigma.ext_iff.mp hv').2
      cases i with
      | inl j =>
          apply Sigma.ext
          · simp only [qI, asTuple, bImg, seqJoint, SystemArrow.mapOcc, Equiv.refl_symm,
              Equiv.refl_apply] at hfst ⊢
            exact hfst
          · change (f1.onVertex (F.M.b j).1)
                (gBack.onVertex (F.M.b j).1
                  (F.iso.onY.onVertex (F.M.b j).1 (F.M.b j).2)) ≍
                (f2.onVertex (q'.val (e'.symm (Sum.inl j))).1)
                  (q'.val (e'.symm (Sum.inl j))).2
            have hback' :
                gBack.onVertex (F.M.b j).1 (F.iso.onY.onVertex (F.M.b j).1 (F.M.b j).2) =
                  (F.M.b j).2 := hback
            exact HEq.trans (heq_of_eq (congrArg (f1.onVertex (F.M.b j).1) hback')) hsnd
      | inr j =>
          apply Sigma.ext
          · simp only [qI, asTuple, uImg, seqJoint, SystemArrow.mapOcc, Equiv.refl_symm,
              Equiv.refl_apply] at hfst ⊢
            exact hfst
          · change (f1.onVertex (u j).1)
                (gBack.onVertex (u j).1 (F.iso.onY.onVertex (u j).1 (u j).2)) ≍
                (f2.onVertex (q'.val (e'.symm (Sum.inr j))).1)
                  (q'.val (e'.symm (Sum.inr j))).2
            have hback' :
                gBack.onVertex (u j).1 (F.iso.onY.onVertex (u j).1 (u j).2) = (u j).2 := hback
            exact HEq.trans (heq_of_eq (congrArg (f1.onVertex (u j).1) hback')) hsnd

end
end AEC
