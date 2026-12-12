module

public import AEC.Section8.Lemma85Countable

/-!
# Whole-base transfer for tuples spanning the chain

A tuple not contained in one stage is transferred by `infra_85_countable_transfer`
when the chain has a cofinal `ω`-sequence of stages. The remaining case is a
chain with no such sequence.
-/

@[expose] public section

namespace AEC

universe u

open Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}

namespace MarkedChain85.RawUnion

/-- Transfer for a tuple not contained in any stage, when the chain has no
cofinal `ω`-sequence of stages. The small-pair chain then has proper limit stages.

The construction of `infra_85_countable_transfer` stops at such a limit:
`infra_85_types_of_retractions` gives the type over the union base only for
tuples of the small union top shorter than its level, while
`infra_85_stage_extend` needs the type of its whole enumeration to extend the map
past the limit. A retraction-closed pair at a higher level containing the small
union would give that type, but its arrow into the comparison object must extend
the old map, which is the same extension problem one level up. The paper passes
the limit with only short tuples matched: Lemma 8.4 reduces the joint tests with
the old small top to bounded ones and compact placement realizes them together.
Compact placement needs coherence and simultaneous local realization of the
requests, and neither is available from the existing lemmas.

Theorem 7.9 applied to `(mark, d)` isolates relative to the whole tuple, not
relative to the mark. Independent stage maps do not suffice. At proper limits
schedule (10)-(11) before taking underlying unions, without assuming marked
chain closure at the smaller level.

Not attempted: `infra_85_countable_transfer` applies to every countable subchain,
so its raw union should be a marked pair mapping into this union. That would let
the stages be taken closed under countable unions before the small pairs are
chosen. It does not by itself give the type of a whole small enumeration at a
limit. -/
theorem infra_85_uncountable_transfer [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hord : IsOrdinaryScheme W) (hElig : EligibleSubclass W.eligible W.eligible)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ R, EligibleSubclass T5 R ∧
      ∀ μ, μ ∈ R → ∀ (I : Type u) [LinearOrder I] [Nonempty I]
        (C : MarkedChain85 W P μ I) (U : C.RawUnion) (B : W.Object μ C.eligible)
        (j : SystemArrow K S (W.asSystem C.eligible U.X) (W.asSystem C.eligible B))
        (hj : W.permitted (X := U.X) (Y := B) j)
        (b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)),
        (∃ e, SameGaloisType (asTuple U.incl U.incl_arrow U.mark)
          (P.assign C.eligible U.X) e (Equiv.refl _)) →
        SameGaloisType (asTuple U.incl U.incl_arrow U.mark) (asTuple j hj b)
          (Equiv.refl _) (Equiv.refl _) →
        AllDominated j hj _ b →
        (¬ ∃ s : ℕ → I, Monotone s ∧ ∀ x, ∃ n, x ≤ s n) →
        ∀ (α : Type u) (d : α → Occurrence K S (W.asSystem C.eligible U.Y)),
          #α < μ → ¬ U.InOneStage d → U.TransfersTupleTo B j hj b d := by
  sorry

/-- Transfer for a tuple not contained in any stage: split on whether the chain
has a cofinal `ω`-sequence of stages. -/
theorem infra_85_spanning_transfer [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hord : IsOrdinaryScheme W) (hElig : EligibleSubclass W.eligible W.eligible)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ R, EligibleSubclass T5 R ∧
      ∀ μ, μ ∈ R → ∀ (I : Type u) [LinearOrder I] [Nonempty I]
        (C : MarkedChain85 W P μ I) (U : C.RawUnion) (B : W.Object μ C.eligible)
        (j : SystemArrow K S (W.asSystem C.eligible U.X) (W.asSystem C.eligible B))
        (hj : W.permitted (X := U.X) (Y := B) j)
        (b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)),
        (∃ e, SameGaloisType (asTuple U.incl U.incl_arrow U.mark)
          (P.assign C.eligible U.X) e (Equiv.refl _)) →
        SameGaloisType (asTuple U.incl U.incl_arrow U.mark) (asTuple j hj b)
          (Equiv.refl _) (Equiv.refl _) →
        AllDominated j hj _ b →
        ∀ (α : Type u) (d : α → Occurrence K S (W.asSystem C.eligible U.Y)),
          #α < μ → ¬ U.InOneStage d → U.TransfersTupleTo B j hj b d := by
  obtain ⟨Rc, hc, countable⟩ := infra_85_countable_transfer (P := P) hW hTA T5 hT5
  obtain ⟨Ru, hu, uncountable⟩ :=
    infra_85_uncountable_transfer hW harr hfix hiso hTA hord hElig T5 hT5
  refine ⟨Rc ∩ Ru, hc.inter hu, ?_⟩
  rintro μ ⟨hμc, hμu⟩ I _ _ C U B j hj b hr hm hd α d hα hspan
  by_cases h : ∃ s : ℕ → I, Monotone s ∧ ∀ x, ∃ n, x ≤ s n
  · exact countable μ hμc I C U B j hj b hr hm h α d hα
  · exact uncountable μ hμu I C U B j hj b hr hm hd h α d hα hspan

/-- Choose the transfer levels before the chain; both cases then use the same
comparison object and the same realization of the prescribed mark. -/
theorem infra_85_transfers_to_by_cases [CategoricalUnbounded K]
    (hW : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hord : IsOrdinaryScheme W) (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ R, EligibleSubclass W.eligible R ∧
      ∀ μ, μ ∈ R → ∀ (I : Type u) [LinearOrder I] [Nonempty I]
        (C : MarkedChain85 W P μ I) (U : C.RawUnion) (B : W.Object μ C.eligible)
        (j : SystemArrow K S (W.asSystem C.eligible U.X) (W.asSystem C.eligible B))
        (hj : W.permitted (X := U.X) (Y := B) j)
        (b : (C.pair C.origin).bIdx → Occurrence K S (W.asSystem C.eligible B)),
        (∃ e, SameGaloisType (asTuple U.incl U.incl_arrow U.mark)
          (P.assign C.eligible U.X) e (Equiv.refl _)) →
        SameGaloisType (asTuple U.incl U.incl_arrow U.mark) (asTuple j hj b)
          (Equiv.refl _) (Equiv.refl _) →
        AllDominated j hj _ b → U.TransfersTo B j hj b := by
  obtain ⟨Rs, hs, stage⟩ := infra_85_stage_transfer hW hTA W.eligible hElig
  obtain ⟨Rl, hl, spanning⟩ :=
    infra_85_spanning_transfer hW harr hfix hiso hTA hord hElig W.eligible hElig
  refine ⟨Rs ∩ Rl, hs.inter hl, ?_⟩
  rintro μ ⟨hμs, hμl⟩ I _ _ C U B j hj b hr hm hd α d hα
  by_cases h : U.InOneStage d
  · exact stage μ hμs I C U B j hj b hr hm hd α d hα h
  · exact spanning μ hμl I C U B j hj b hr hm hd α d hα h

end MarkedChain85.RawUnion

end AEC
