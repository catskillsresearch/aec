module

public import AEC.Section8.Lemma84Layout

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3407
- step: Include the questioned tuple from C over A in a level-ν subobject V ≤ C.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3407): "Given a questioned bounded tuple from C, include it over A in a
level-ν subobject V ≤ C." `iAV` then `jVC` is `A → C`, and every entry of the questioned
`C`-tuple is in the image of `jVC`. This is `infra_84_subobject_general`, not the joint-type
comparison. -/
theorem infra_84_built_V {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (_hsub : Infra84Subobject W) (F : Infra84Frame W P) : Nonempty (Infra84Hull F) := by
  sorry

end
end AEC
