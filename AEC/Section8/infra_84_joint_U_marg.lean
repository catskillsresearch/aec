module

public import AEC.Section8.Lemma84Layout
public import AEC.Section7.GeneralIsolation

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
`infra_freeLift_congr_src` replaces the source by the mark, and `infra_freeLift_push_tgt`
pushes the target along `layU`. `layU` is a same-level arrow `Y → U_{H'}` at `M.μ`
(`UH` and `M.Y` are both `W.Object F.M.μ F.M.hμ`, and `hM` gives `M.μ = ν`), so the
push receives this `hap`. `hpack`, `hready`, amalgamation, and the bounds
`#b < μ` and `ℵ₀ < μ` are the standing data of `lemma_8_4` at a ready level, not new
paper hypotheses. Lemma 6.9 is called only if the sequence half is not already in `along`. -/
theorem infra_84_joint_U_marg {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hpack : IsWorkingPackage W) {F : Infra84Frame W P} (B : Infra84Built F)
    (hready : Infra84Ready W W.eligible F.T)
    (hap : General.AmalgamationAt W F.M.hμ)
    (hidx : #F.M.bIdx < F.M.μ) (hbig : ℵ₀ < F.M.μ) :
    IsFreeLift
      (asTuple F.M.incl F.M.incl_arrow F.M.b)
      (⟨F.M.μ, F.M.hμ, B.UH, B.layA, B.hlayA, F.M.bIdx,
          fun j => B.layU.mapOcc (F.M.b j)⟩ : TupleOver K S W B.base.hμ B.AH)
      B.aAH B.haAH (Equiv.refl F.M.bIdx) := by
  sorry

end
end AEC
