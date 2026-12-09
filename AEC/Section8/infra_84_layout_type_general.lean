module

public import AEC.Section7.GeneralPackage

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3409
- step: Lemma 7.2 determines the joint type of layout (8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3409–3411): "The joint bounded diagrams of U and A_{H'}
inside T are the diagrams of the natural layout U_H ∪ A_{H'} inside U_{H'}. (8) Indeed, each
bounded tuple of U, together with b, is isolated over A, whereas the marginal of b over A_{H'}
is the prescribed free extension. Lemma 7.2 determines its joint type. The argument applies
both to (8) and to the specified image inside T'." The any-scheme Lemma 7.2 is
`general_lemma_7_2`. -/
theorem infra_84_layout_type_general (K : AbstractElementaryClass.{u}) (S : SystemShape.{u}) :
    type_of% (general_lemma_7_2 (K := K) (S := S)) :=
  general_lemma_7_2 (K := K) (S := S)

end
end AEC
