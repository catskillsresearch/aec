module

public import AEC.Section8.Lemma84Route
public import AEC.Section6.infra_67s_realize_larger

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3407
- step: Corollary 6.7 embeds A_{H'} into C over the copy of V.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3407): "Corollary 6.7 then embeds A_{H'} into C over this
copy of V." aec.tex 2664: "Let ν < µ be sufficiently closed eligible levels. If A → B are ν-objects
and A → N is an arrow into a µ-object, then there is an arrow B → N extending the given arrow
on A." -/
theorem infra_84_cor67_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) [CategoricalUnbounded K] :
    Infra84Cor67 W :=
  fun T5 hT5 => infra_67s_realize_larger W _hW T5 hT5

end
end AEC
