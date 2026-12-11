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
    ∃ T, ∃ _hT : Tail W.eligible T,
      ∀ μ, μ ∈ T → ∀ (index : Type u) [LinearOrder index] [Nonempty index]
        (M : index → MarkedPair K S W P),
        (∀ i, (M i).μ = μ) →
        ∀ (le : ∀ i j, i ≤ j → MarkedArrow K S W P (M i) (M j)),
        (∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
          SystemArrow.comp (le i j hij).onX (le j k hjk).onX = (le i k (hij.trans hjk)).onX ∧
          SystemArrow.comp (le i j hij).onY (le j k hjk).onY = (le i k (hij.trans hjk)).onY) →
        #index ≤ μ →
        ∃ U : MarkedPair K S W P, U.μ = μ ∧
          ∃ incl : ∀ i, MarkedArrow K S W P (M i) U,
            (∀ i j (hij : i ≤ j),
              SystemArrow.comp (le i j hij).onX (incl j).onX = (incl i).onX ∧
              SystemArrow.comp (le i j hij).onY (incl j).onY = (incl i).onY) ∧
            ∀ (Z : MarkedPair K S W P), Z.μ ∈ W.eligible → μ ≤ Z.μ →
              ∀ (toZ : ∀ i, MarkedArrow K S W P (M i) Z),
              (∀ i j (hij : i ≤ j),
                SystemArrow.comp (le i j hij).onX (toZ j).onX = (toZ i).onX ∧
                SystemArrow.comp (le i j hij).onY (toZ j).onY = (toZ i).onY) →
              ∃ toU : MarkedArrow K S W P U Z, ∀ i,
                SystemArrow.comp (incl i).onX toU.onX = (toZ i).onX ∧
                SystemArrow.comp (incl i).onY toU.onY = (toZ i).onY := by
  /- Proof notes for a later attempt:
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
