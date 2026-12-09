module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.TiedAlongGeneral
public import AEC.Section7.GeneralIsolation

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3412
- step: The marginal of b over A_{H'} is the prescribed free extension.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3412): "the marginal of b over A_{H'} is the prescribed free extension."
Inside `U_{H'}` this is the marked pair at `H'` (`Lemma83Conclusion`). Inside `T` it is `b/C`,
the prescribed extension, restricted along `A_{H'} → C` (`P.TiedAlongGeneral`,
`infra_82_sameGalois_restrict_general`). The same holds in `T'` through `U ≃ U'`. This is the
marginal of the mark, not the joint type of a tuple `u` with a tuple of `A_{H'}`. -/
theorem infra_84_built_marg {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (_hpack : IsWorkingPackage W) (_hTA : P.TiedAlongGeneral) {F : Infra84Frame W P}
    (B : Infra84Built F) (_hap : General.AmalgamationAt W F.hμ) : Infra84Marg B := by
  sorry

end
end AEC
