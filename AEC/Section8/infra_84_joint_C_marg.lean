module

public import AEC.Section8.Lemma84Layout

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
extensions"). `Infra84Frame.hb` already records that prescribed type over `C`, so the frame
gains no new field. The mixed free lift is the marginal hypothesis of
`general_lemma_7_2_mixed`. -/
theorem infra_84_joint_C_marg {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (F : Infra84Frame W P) :
    General.IsTiedFreeMixed F.aC
      (asTuple F.M.incl F.M.incl_arrow F.M.b)
      (⟨F.μ, F.hμ, F.Tt, F.cT, F.hcT, F.M.bIdx, fun j => F.uT.mapOcc (F.M.b j)⟩ :
        TupleOver K S W F.hμ F.C)
      (Equiv.refl F.M.bIdx) := by
  sorry

/-- The same marginal inside `T'`, through `U ≃ U'`. `Infra84Frame.hb'` is the prescribed
type of `b'` over `C`. -/
theorem infra_84_joint_C_marg_prime {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (F : Infra84Frame W P) :
    General.IsTiedFreeMixed F.aC'
      (asTuple F.M'.incl F.M'.incl_arrow (fun j => F.iso.onY.mapOcc (F.M.b j)))
      (⟨F.μ, F.hμ, F.Tt', F.cT', F.hcT', F.M.bIdx,
          fun j => F.uT'.mapOcc (F.iso.onY.mapOcc (F.M.b j))⟩ :
        TupleOver K S W F.hμ F.C)
      (Equiv.refl F.M.bIdx) := by
  sorry

end
end AEC
