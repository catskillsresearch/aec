module

public import AEC.Section8.Lemma85Spanning
import AEC.Section7.infra_79s_galois_trans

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
  obtain ⟨Cl⟩ := general_levelClosure W _hpack W.eligible hElig
  obtain ⟨Rc, hc, compare⟩ := infra_85_comparison_object (P := P) _hpack W.eligible hElig Cl
  obtain ⟨Ra, ha, amalg⟩ := infra_79s_amalgam_subclass W _hpack W.eligible hElig
  obtain ⟨Rt, ht, transfer⟩ := MarkedChain85.RawUnion.infra_85_transfers_to_by_cases
    _hpack _harr hfix _hiso hTA hord hElig
  obtain ⟨T, hT, hsub, mark⟩ := infra_85_union_mark _hpack hTA _ ((hc.inter ha).inter ht)
  apply infra_85_of_raw_union _hpack.1 T hT
  intro μ hμ I _ _ C U
  obtain ⟨⟨hμc, hμa⟩, hμt⟩ := hsub hμ
  have hr := mark μ hμ I C U
  obtain ⟨B, j, hj, b, hd, hm⟩ := compare μ hμc I C U
  exact ⟨hr, U.dominated_of_transfer _hpack (amalg μ hμa C.eligible) hd
    (transfer μ hμt I C U B j hj b hr hm hd)⟩

end
end AEC
