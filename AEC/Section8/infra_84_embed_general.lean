module

public import AEC.Section8.Lemma84Route

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3407
- step: The presentation-invariant universal-strip result embeds V over A into A_{H'}.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3407): "The presentation-invariant universal-strip result
embeds V over A into A_{H'}." That result is Proposition 6.15 (aec.tex 2761). -/
theorem infra_84_embed_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) [CategoricalUnbounded K] :
    Infra84Embed W := by
  sorry

end
end AEC
