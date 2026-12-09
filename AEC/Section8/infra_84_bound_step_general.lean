module

public import AEC.Section8.infra_84_bound_general

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3415
- step: The Proposition 6.3 bound for two well-ordered segments depends only on the arity and the template.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3415): "Proposition 6.3 gives a bound depending on the
candidate arity and the fixed template, not on H, H' or V." This is `infra_84_bound_general`. -/
theorem infra_84_bound_step_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K] :
    Infra84Bound W :=
  infra_84_bound_general W hW

end
end AEC
