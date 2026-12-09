module

public import AEC.Section8.Lemma83GeneralChartsObj

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the values of F^b on finite suborders are bounded.
-/

@[expose] public section

namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Bounded values on finite suborders** (proof of Lemma 8.3: 3339 "a fixed set-sized finitary
term template F^b"; 3388 "Choose nested bounded lists exhausting Y_H"; 3363 "a sufficiently closed
input size λ"): for `#I` in the evaluation class, the value of `F^b` on a nonempty finite suborder
of `I` has each `Y`-vertex of size below `#I` (its chart orders are colimits of hulls of size at most
`|L| + ℵ₀`, `OCol83.card_col_le`, and the template of `C` has labels of size below `#I`, `hTL`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(the field `Template83G.smallF`). -/
theorem infra_83_eval_small_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc) :
    ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
      (s : Finset I) [Nonempty {x // x ∈ s}] (v : S.Vertex),
      #(((FbT Hc).present {x // x ∈ s}).obj (Sum.inr v)).carrier < #I := by
  sorry

end Charts83G
end AEC
