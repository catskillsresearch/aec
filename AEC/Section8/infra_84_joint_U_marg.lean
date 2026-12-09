module

public import AEC.Section8.Lemma84Layout

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3412
- step: The marginal of b over A_{H'} is the free lift of b/A.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (aec.tex 3412 "the marginal of b over A_{H'} is the
prescribed free extension"). `MarkedPair.realizes` identifies `b/A` with `P.assign` of `A`,
`StationaryPrescription.along` is the free lift of that assignment along `B.aAH`, and
`Infra84Built.hfree` identifies the marginal in `U_{H'}` with `P.assign` of `A_{H'}`.
`infra_freeLift_congr_src` and `infra_freeLift_congr_tgt` move the free lift across those
two type equalities. This statement is that one marginal instance. -/
theorem infra_84_joint_U_marg {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {F : Infra84Frame W P} (B : Infra84Built F) :
    IsFreeLift
      (asTuple F.M.incl F.M.incl_arrow F.M.b)
      (⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx,
          fun j => B.layU.mapOcc (F.M.b j)⟩ : TupleOver K S W B.base.hμ B.AH)
      B.aAH B.haAH (Equiv.refl F.M.bIdx) := by
  sorry

end
end AEC
