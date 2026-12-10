module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.infra_84_iso_over_A
public import AEC.Section8.infra_84_built_marg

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
`F.ready.unique` identifies those two lifts. `infra_79s_trans_at` carries the equality back
to the reading hosted in `Tt`, and `infra_84_joint_params` adjoins `z`. `hTA` is the
hypothesis already on `infra_84_built`. One `SameGaloisType`, not the `T'` reading. -/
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
  sorry

end
end AEC
