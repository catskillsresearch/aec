module

public import AEC.Section12.infra_12_5_raw

/-!
# Hole tip `infra_12_5_remaining`

The testing bound of Lemma 12.5 on rationally tiled orders.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_5_remaining (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) : Lemma125Conclusion K E D :=
  infra_12_5_raw K E D

end
end AEC
