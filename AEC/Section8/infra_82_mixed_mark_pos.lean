module

public import AEC.Section8.Lemma82StepsSupport
public import AEC.Section8.infra_82_mark_tied_general

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: AEC/Section8/text.md:32
- step: Their joint types with the marks lift freely by the mixed-level form of Lemma 7.2.
- excerpt: The argument also proves preservation when two small pairs with a bounded match are mapped to a common larger level. Their joint types with the marks lift freely by the mixed-level form of Lemma 7.2. Matched small approximation lists can be matched in the two large bases by underlying homogeneity. Those lists compute the transported types, and the pair isomorphism test applies at the large level.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Lemma 8.2 proof, aec.tex 3329: "Their joint types with the marks lift freely by the mixed-level
form of Lemma 7.2" — the mark marginal. Interpretation (Dec 8, not a repair): the prescription is a
Definition 8.1 prescription in the tied reading `TiedAlongGeneral` (3303 "for every arrow X → X',
including an arrow between eligible levels, p_{X'} is the free extension of p_X"). Proof:
`infra_82_mark_tied_general` at levels `M.μ < N.μ` (no threshold needed, `θ = 0`). -/
theorem infra_82_mixed_mark_pos {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ R → θ ≤ M.μ → N.μ ∈ R → M.μ < N.μ → Nonempty M.bIdx →
        AEC.General.IsTiedFreeMixed f.onX
          (asTuple M.incl M.incl_arrow M.b)
          (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k)))
          (Equiv.refl M.bIdx) := by
  refine ⟨0, fun M N f _ _ _ hlt _ => ?_⟩
  exact infra_82_mark_tied_general P hTA hlt.le M.incl M.incl_arrow N.incl N.incl_arrow f.onX
    f.onX_arrow f.onY f.onY_arrow f.comm M.b N.b f.markMap M.realEq M.realizes N.realEq N.realizes
    f.preserves_mark

end
end AEC
