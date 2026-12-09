module

public import AEC.Section8.BAMatch83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the distinguished retraction indices of the matched sample.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3376-3378): "The positions representing r_i(u) in J_H, for the
λ distinguished retraction indices, require only the additional index i. ... The specified positions
match those representing an actual tuple u_* ∈ Y and its images under the corresponding actual
retractions." The retraction slot of the sample sequence at `φ(i)` is a retraction index `jdx i`
of the sample's Corollary 6.16 family (the slot formulas `slotθ` are in the colours, `Hulls83G.hθ`),
injectively (3348 "Distinct indices are retained as distinct indices").
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_ba_match_general`. -/
theorem infra_83_bm_ret_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (A : EvalCol83G SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 A I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G B.M) (hN : 1 ≤ N) :
    ∃ jdx : I → E.AR.index, Function.Injective jdx ∧ ∀ i, E.ix (jdx i) = B.base (B.φ i) SL.retSlot := by
  sorry

end
end AEC
