module

public import AEC.Section8.Lemma83GeneralCharts

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the chart orders on H have the size of H and are padded.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, 3362-3366): "Let H be a well-order of a sufficiently closed input
size λ ... The increasing distinguished sequences pad the chart orders." On a well-order `I` with
`ℵ₀ ≤ |I|` and `|L| ≤ |I|` the chart orders `J_I, Z_I, W_I` and `J_I + W_I` have size `|I|` (at
most `|I|` finite subsets, each hull of size at most `|L| + ℵ₀`; at least `|I|` slot entries) and
are padded (the slot entries of the singletons form an increasing copy of `I`, by `Hc.hρ`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`. -/
theorem infra_83_charts_size_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (I : Type u) [LinearOrder I] [WellFoundedLT I]
    [Nonempty I] (h0 : ℵ₀ ≤ #I) (hL : SL.L.card ≤ #I) :
    (∀ t, #(Charts83G.Ch Hc t I) = #I ∧ IsPadded (Charts83G.Ch Hc t I)) ∧
    #(Charts83G.Ch Hc 0 I ⊕ₗ Charts83G.Ch Hc 2 I) = #I ∧
      IsPadded (Charts83G.Ch Hc 0 I ⊕ₗ Charts83G.Ch Hc 2 I) := by
  sorry

end
end AEC
