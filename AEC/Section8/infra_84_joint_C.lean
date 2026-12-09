module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.infra_84_joint_C_marg
public import AEC.Section7.general_lemma_7_2_mixed

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3412
- step: Inside T, the joint with the mark is the mixed free lift over C.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3405, 3412): `b/C` is the prescribed free extension, and Lemma 7.2's
mixed-level form gives `tp(b, u/C)` as the free lift of `tp(b, u/A)`. `A` is at level `ν`
and `C` is at level `μ`. One `IsTiedFreeMixed`, not the joint with a tuple of `A_{H'}`. -/
theorem infra_84_joint_C {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hpack : IsWorkingPackage W) {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (hiso : IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)) (Equiv.refl (F.M.bIdx ⊕ ι)))
    (hmarg : General.IsTiedFreeMixed F.aC
      (asTuple F.M.incl F.M.incl_arrow F.M.b)
      (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx, fun j => F.uT.mapOcc (F.M.b j)⟩ :
        TupleOver K S W F.hμ F.C)
      (Equiv.refl F.M.bIdx)) :
    General.IsTiedFreeMixed F.aC
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT.mapOcc (F.M.b j)) (fun i => F.uT.mapOcc (u i))⟩ :
        TupleOver K S W F.hμ F.C)
      (Equiv.refl (F.M.bIdx ⊕ ι)) := by
  sorry

/-- The same mixed free lift inside `T'`, through `U ≃ U'`. -/
theorem infra_84_joint_Cprime {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hpack : IsWorkingPackage W) {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (hiso : IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)) (Equiv.refl (F.M.bIdx ⊕ ι)))
    (hmarg : General.IsTiedFreeMixed F.aC'
      (asTuple F.M'.incl F.M'.incl_arrow (fun j => F.iso.onY.mapOcc (F.M.b j)))
      (⟨F.μ, F.hμ, F.Tt', F.cT', F.hcT', F.M.bIdx,
          fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j))⟩ :
        TupleOver K S W F.hμ F.C)
      (Equiv.refl F.M.bIdx)) :
    General.IsTiedFreeMixed F.aC'
      (asTuple F.M'.incl F.M'.incl_arrow
        (seqJoint (fun j => F.iso.onY.mapOcc (F.M.b j)) (fun i => F.iso.onY.mapOcc (u i))))
      (⟨F.μ, F.hμ, F.Tt', F.cT', F.hcT', F.M.bIdx ⊕ ι,
        Sum.elim (fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j)))
          (fun i => F.uT'.mapOcc (F.iso.onY.mapOcc (u i)))⟩ :
        TupleOver K S W F.hμ F.C)
      (Equiv.refl (F.M.bIdx ⊕ ι)) := by
  sorry

end
end AEC
