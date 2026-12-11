module

public import AEC.Section8.ResultsSupport

/-!
- result: Lemma 8.5 (Chain closure)
- source: AEC/Section8/text.md:126
- step: At further sufficiently closed levels, $ C^{b} $ has unions of increasing chains of total size equal to the level.
- excerpt: At further sufficiently closed levels, $ C^{b} $ has unions of increasing chains of total size equal to the level. The union is a marked pair. The common-upper-bound clause holds as well, including into an eligible larger level.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_85_core {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (_hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hord : IsOrdinaryScheme W) (hElig : EligibleSubclass W.eligible W.eligible) :
    Lemma85Conclusion W P := by
  /- Proof notes for a later attempt:
     * Restated (Dec 11) clause by clause as Definition 5.2(1) (`HasChainUnions`) for marked
       pairs: identity at `i = i`, total size `μ` of the union at each vertex of `X` and `Y`
       (instead of the stronger `#index ≤ μ`), covering of both components by the inclusions, and
       factorization of every cocone into an eligible level `≥ μ`. The covering clause is part of
       "union": it is what `U.X`, `U.Y` being the unions `C`, `T` of the chain means.
     * Re-assessed (Dec 11): a massive project. The union of a marked-pair chain is a marked pair
       only after the small-pair construction with scheduled approximate retractions (equation
       (9) in `Section8/text.md`) shows whole-union domination; the `infra_85_*_general` steps in
       `Lemma85Steps.lean` are `True` placeholders. Likely needs its own multi-file development
       (small marked pairs inside the chain, type transport over the union base) before the
       marked union and common-upper-bound clauses can be derived.
     * `hpack` supplies unions and cocones for the underlying X- and Y-chains,
       but the componentwise union is not yet a `MarkedPair`: the mark's
       coherence, its prescribed marginal over the union base, and
       `AllDominated` for the whole union still have to be proved.
     * `AllDominated` is not a formal consequence of stagewise domination.
       For a tuple spanning a limit, the English proof constructs small marked
       pairs inside the chain and maps them into an all-dominated extension,
       preserving types over the entire union base.
     * The key limit invariant requires scheduled approximate retractions and
       equation (9) in `AEC/Section8/text.md`: every bounded tuple from a
       small top has the same type over the full union base as its image.
       Ordinary chain-union clauses do not establish this.
     * The current `infra_85_*_general` declarations in `Lemma85Steps.lean`
       return only `True`; they are not usable proof steps. Formalize the
       small-pair construction and its type transport before deriving marked
       union and common-upper-bound clauses.
     * The direct componentwise-union route therefore stops before the
       conclusion: the AEC chain-union maps provide the underlying `X` and
       `Y` cocones, but no existing declaration assembles their marks into a
       `MarkedPair` with the required marginal and whole-union domination.
  -/
  sorry

end
end AEC
