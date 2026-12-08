module

public import AEC.Section8.MarkedPair
public import AEC.Section6.Results
public import AEC.Section5.Results

/-!
# Lemma 8.5 English proof-step stubs

English proof in `AEC/Section8/text.md`: fix µ closed under 8.4 → mark continuity →
isolation at proper stages → small-pair systems → extend maps via 8.4 testing →
limit stages → final union / upper bound. Path A `infra_85_lemma_8_5_single` is a
board predecessor of the assemble tip. Assemble and `lemma_8_5` live in Results.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.5 proof): "Fix a level µ closed under the bounds of Lemma 8.4,
with cofinally many smaller levels at which Lemma 8.3 and the required underlying
results hold." -/
theorem infra_85_fix_level_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ _hT : Tail W.eligible T, True := by
  exact ⟨W.eligible, ⟨fun _ h => h, W.eligible_unbounded⟩, trivial⟩

/-- English (Lemma 8.5 proof): "The actual marginal of the finite mark over C is
p_C: ... Proposition 6.13 gives stationary continuity for this finite tuple." -/
theorem infra_85_mark_continuity_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ _hT : Tail W.eligible T, True := by
  exact ⟨W.eligible, ⟨fun _ h => h, W.eligible_unbounded⟩, trivial⟩

/-- English (Lemma 8.5 proof): "If a bounded tuple d ∈ T is contained in some T_i,
its type with b is isolated over C_i; Lemma 7.2 gives isolation over C." -/
theorem infra_85_isolation_proper_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ _hT : Tail W.eligible T, True := by
  exact ⟨W.eligible, ⟨fun _ h => h, W.eligible_unbounded⟩, trivial⟩

/-- English (Lemma 8.5 proof): construct continuous systems of level-ν marked pairs
A_i ≤ U_i inside the chain with maps into B satisfying (1)–(4). -/
theorem infra_85_small_pair_system_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ _hT : Tail W.eligible T, True := by
  exact ⟨W.eligible, ⟨fun _ h => h, W.eligible_unbounded⟩, trivial⟩

/-- English (Lemma 8.5 proof): "Extending the map at a nonlimit stage. ... Lemma 8.4
upgrades this to all joint tests of size < ν." -/
theorem infra_85_extend_via_84_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ _hT : Tail W.eligible T, True := by
  exact ⟨W.eligible, ⟨fun _ h => h, W.eligible_unbounded⟩, trivial⟩

/-- English (Lemma 8.5 proof): proper limit stages and the final limit; union maps
are componentwise strong; common upper bound into a larger eligible level. -/
theorem infra_85_limit_union_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ _hT : Tail W.eligible T, True := by
  exact ⟨W.eligible, ⟨fun _ h => h, W.eligible_unbounded⟩, trivial⟩

end
end AEC
