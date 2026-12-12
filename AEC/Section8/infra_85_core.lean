module

public import AEC.Section8.Lemma85Transfer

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
  apply infra_85_of_domination _hpack hTA
  /- Proof notes for a later attempt:
     * The structural and finite-mark parts are now proved in Lemma85Union and
       Lemma85Transfer. `rawUnion_nonempty` uses only HasChainUnions, including the
       exact total-size hypotheses (no bound on #index). It constructs both unions,
       their inclusion, and a common mark, even with repeated entries and without
       composition laws for the markMap permutations. `hasUnion_of_raw` supplies
       coverage and factorization into every eligible larger marked upper bound.
     * `infra_85_union_mark` proves the prescribed marginal for arbitrary nonempty
       linear chains: a monotone cofinal ordinal enumeration, finite local character,
       and uniqueness of tied-free lifts. `infra_85_of_domination` therefore leaves
       only AllDominated for every raw union on an eligible subclass.
     * `RawUnion.dominated_of_transfer` reduces that goal to `RawUnion.TransfersTo`:
       every bounded tuple, jointly with the mark, must have the same type over the
       entire union base in an all-dominated comparison object.
       `infra_85_comparison_object` supplies those objects using Theorem 7.9, but
       does not supply these joint identifications.
     * The endpoint of the limit argument is proved as `infra_85_types_of_retractions`.
       `RetractedComparison85` records one small base/top, its maps into both actual
       ambients, and both retraction families with their images in the common small
       base. Lemma 6.17 on both sides and uniqueness give equation (9), without
       small-pair chain closure or isolation of the final source union.
     * What is still missing is the construction of those compatible maps and
       scheduled retraction-closed data for each tuple spanning the large chain.
       The one-sided `General.exists_retraction_closed_pair` only constructs a
       small source pair; it does not extend the old map into the comparison object
       while retaining types over the full union base. Compact placement requires
       coherent, simultaneously realizable parameter requests, not just separate
       stage embeddings. Lemma 8.4 must upgrade the maintained bounded joint tests.
     * At a proper limit, stagewise comparisons alone do not cover tuples spanning
       that limit. Schedule both families' images before taking the underlying
       unions, including the family for the final limit, exactly as in (10)-(11)
       of Section8/text.md. Do not assume the desired pair-chain closure at the
       smaller level. The True-valued Lemma85Steps declarations do not fill this gap.
  -/
  sorry

end
end AEC
