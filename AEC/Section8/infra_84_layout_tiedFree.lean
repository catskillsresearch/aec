module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.infra_84_joint_U
public import AEC.Section8.infra_84_joint_restrict
public import AEC.Section8.infra_84_joint_C

/-!
- result: Lemma 8.4, internal lemma
- source: aec.tex:3412
- step: the layout tuple is tied-free along A → A_{H'}, the same arrow as the T reading.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (aec.tex 3412 "Lemma 7.2 determines its joint type";
aec.tex 2710 "There is a specified actual type p_B over B, called its free lift").
`infra_84_joint_restrict` is `IsTiedFreeMixed` of the `T` reading along `aAH`, once
`B.aAH ≫ B.jAH = F.aC`. This is the layout tuple in `U_{H'}` as `IsTiedFreeMixed` along
that same arrow, built from `infra_84_joint_U` (`IsFreeLift` along `aAH`), that restriction,
and `infra_84_joint_C`. `hTA` is the tied reading of the prescribed extension, already assumed by
`infra_84_built`. It is not the joint with a tuple `z`. -/
theorem infra_84_layout_tiedFree {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    {F : Infra84Frame W P} (B : Infra84Built F)
    {ι : Type u} (u : ι → Occurrence K S (W.asSystem F.M.hμ F.M.Y))
    (hu : #ι < F.ν)
    (hiso : IsRelativelyIsolated (uIdx := F.M.bIdx) (cIdx := ι)
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u)) (Equiv.refl (F.M.bIdx ⊕ ι))) :
    General.IsTiedFreeMixed B.aAH
      (asTuple F.M.incl F.M.incl_arrow (seqJoint F.M.b u))
      (⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx ⊕ ι,
          Sum.elim (fun j => B.layU.mapOcc (F.M.b j)) (fun i => B.layU.mapOcc (u i))⟩ :
        TupleOver K S W B.base.hμ B.AH)
      (Equiv.refl (F.M.bIdx ⊕ ι)) := by
  sorry

end
end AEC
