module

public import AEC.Section5.PackageClauses

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3414
- step: A bounded test over the layout has a local realization in U_{H'}.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3414): "For a bounded candidate tuple in either ambient,
each bounded test over the layout has a local realization in U_{H'}, by mixed diagram
saturation in C." Saturation is Definition 5.2(3). -/
theorem infra_84_local_sat_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) : IsSaturated W :=
  hpack.2.2.1

end
end AEC
