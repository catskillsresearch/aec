module

public import AEC.Section8.BAMatch83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the actual homogeneous sample with an order copy of H.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3377-3379): "Take an actual sample homogeneous at these arities,
with a horizontal index set containing an order copy of H. ... Choose the sample with order
saturation above λ." For every finite arity `N` and demand `κ` an admissible sample homogeneous
through `N` with saturation at least `κ` and an order embedding of `H` into its index order, so
that formulas over at most `N` indices of `H` transfer (`EvalCol83G.evaluates`, `Hulls83G.hcW`,
`Hulls83G.hcoh`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): first piece of
`infra_83_ba_match_general`. -/
theorem infra_83_bm_sample_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (A : EvalCol83G SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) (N : ℕ) (κ : Cardinal.{u}) :
    Nonempty (BMSample83 A I hI N κ) := by
  sorry

end
end AEC
