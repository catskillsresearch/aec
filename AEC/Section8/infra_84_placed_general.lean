module

public import AEC.Section6.General615

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3414
- step: Lemma 6.4 lifts the local comparisons to a placed comparison over layout (8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3414): "Apply Lemma 6.4 to lift its comparisons to a
placed comparison over (8)." The any-scheme Lemma 6.4 is `general_lemma_6_4`. -/
theorem infra_84_placed_general :
    type_of% AEC.General.general_lemma_6_4 :=
  AEC.General.general_lemma_6_4

end
end AEC
