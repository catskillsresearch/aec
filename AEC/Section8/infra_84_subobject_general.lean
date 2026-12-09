module

public import AEC.Section8.Lemma84Route

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3407
- step: Include a questioned bounded tuple from C over A in a level-ν subobject V ≤ C.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3407): "Given a questioned bounded tuple from C, include it
over A in a level-ν subobject V ≤ C." -/
theorem infra_84_subobject_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hpack : IsWorkingPackage W) : Infra84Subobject W := by
  sorry

end
end AEC
