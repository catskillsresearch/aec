module

public import AEC.Section8.Lemma84Route
public import AEC.Section6.infra_67s_strip_embed

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3407
- step: Append a universal strip to H, retaining size ν, to obtain H'.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3407): "Append a universal strip to H, retaining size ν, to
obtain H'." -/
theorem infra_84_strip_general : Infra84Strip.{u} := by
  intro J _ _ ν hν hJ
  exact ⟨stripAppend J (RetFiber ν), inferInstance, stripAppend_nonempty J (RetFiber ν),
    stripInl J (RetFiber ν), stripAppend_card hν hJ⟩

end
end AEC
