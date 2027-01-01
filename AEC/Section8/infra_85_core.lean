module

public import AEC.Section8.Lemma85Spanning
import AEC.Section7.Infra_79s_s0_a

/-!
- result: Lemma 8.5 (Chain closure)
- source: source/openai-tex/build/sections/08-marked-increments.tex:465-471
- step: At further sufficiently closed levels, $ C^{b} $ has unions of increasing chains of total size equal to the level.
- excerpt: At further sufficiently closed levels, $ C^{b} $ has unions of increasing chains of total size equal to the level. The union is a marked pair. The common-upper-bound clause holds as well, including into an eligible larger level.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Chain unions, including their common-upper-bound factorization, on a subclass of a
prescribed eligible class. -/
theorem infra_85_unions_subclass {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K]
    {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, EligibleSubclass R T ∧
      ∀ μ, μ ∈ T → ∀ (I : Type u) [LinearOrder I] [Nonempty I]
        (C : MarkedChain85 W P μ I), C.HasUnion := by
  obtain ⟨Cl⟩ := general_levelClosure W hpack W.eligible hElig
  obtain ⟨Rc, hc, compare⟩ := infra_85_comparison_object (P := P) hpack W.eligible hElig Cl
  obtain ⟨Ra, ha, amalg⟩ := infra_79s_amalgam_subclass W hpack W.eligible hElig
  obtain ⟨Rt, ht, transfer⟩ := MarkedChain85.RawUnion.infra_85_transfers_to_by_cases
    hpack harr hfix hiso hTA hcompIso hElig
  obtain ⟨T, hT, mark⟩ :=
    infra_85_union_mark_subclass hpack hTA _ (((hc.inter ha).inter ht).inter hR)
  refine ⟨T, ⟨fun _ hμ => (hT.1 hμ).2, hT.2⟩, ?_⟩
  intro μ hμ I _ _ C
  obtain ⟨U⟩ := C.rawUnion_nonempty hpack.1
  obtain ⟨⟨⟨hμc, hμa⟩, hμt⟩, _⟩ := hT.1 hμ
  have hr := mark μ hμ I C U
  obtain ⟨B, j, hj, b, hd, hm⟩ := compare μ hμc I C U
  have hdom := U.dominated_of_transfer hpack (amalg μ hμa C.eligible) hd
    (transfer μ hμt I C U B j hj b hr hm hd)
  exact C.hasUnion_of_raw U hr hdom


end
end AEC
