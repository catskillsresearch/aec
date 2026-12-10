module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.DDFixed
public import AEC.Section8.TiedAlongGeneral
public import AEC.Section8.infra_84_ready_subclass
public import AEC.Section8.infra_83_values_general
public import AEC.Section8.infra_83_value_iso
public import AEC.Section8.infra_83_order_arrows

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3401
- step: Chain the Lemma 8.3 tail through Lemma 7.2, the strip, and Corollary 6.7.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 3399: "Let ν < µ be sufficiently
closed levels where Lemma 8.3 holds." aec.tex 3417: "Close ν under the testing and placement
costs for this fixed layout." `infra_84_ready_subclass` supplies an eligible subclass `E`
on which `Infra84Ready` holds at every level. `D` is the Lemma 8.3 data of
`infra_83_values_general` with that class as `R`, so `D.T ⊆ E`, and readiness restricts
to `D.T`. Frame-level statements still take whatever `D` they are given. -/
theorem infra_84_tail {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hfix : DDFixedPres W DD)
    {P : StationaryPrescription K S W} (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hord : IsOrdinaryScheme W) (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ E, ∃ _hE : EligibleSubclass W.eligible E, ∃ D : Lemma83Data W P,
      D.T ⊆ E ∧ Infra84Ready W W.eligible D.T := by
  classical
  obtain ⟨E, hE, hreadyE⟩ := infra_84_ready_subclass W hW hElig
  obtain ⟨Tiso, hTiso, hIso⟩ :=
    infra_83_value_iso W P hW harr hiso hord hElig E hE
  have hTisoW : EligibleSubclass W.eligible Tiso := EligibleSubclass.trans hTiso hE
  obtain ⟨template, T, hTail, hTisoT, val, eX, eY, hV⟩ :=
    infra_83_values_general W P hW harr hfix hiso hTA hord hElig Tiso hTisoW
  let D : Lemma83Data W P := {
    template := template
    T := T
    hT := hTail
    val := val
    eX := eX
    eY := eY
    values := hV.1
    arrows := infra_83_order_arrows W P hW harr hiso template T val eX eY hV
    present := fun M hM => by
      have hinf : ℵ₀ ≤ M.μ := W.eligible_infinite M.μ M.hμ
      have hcard : #(M.μ.ord.ToType) = M.μ := Cardinal.mk_ord_toType M.μ
      haveI : Nonempty (M.μ.ord.ToType) := by
        rw [← Cardinal.mk_ne_zero_iff, hcard]
        exact (Cardinal.aleph0_pos.trans_le hinf).ne'
      have hI : #(M.μ.ord.ToType) ∈ T := by rw [hcard]; exact hM
      refine ⟨M.μ.ord.ToType, inferInstance, inferInstance, inferInstance, hI, hcard, ?_⟩
      have hlev : M.μ = (val _ hI).μ := ((hV.1 _ hI).1.trans hcard).symm
      exact hIso M (val _ hI) (hTisoT hM) hlev
  }
  have hTE : D.T ⊆ E := fun μ hμ => hTiso.1 (hTisoT hμ)
  have hready : Infra84Ready W W.eligible D.T := {
    same := fun μ hμ σ hσ hσμ => hreadyE.same μ (hTE hμ) σ hσ hσμ
    mixed := fun ν μ hν hμ hνμ σ hσ =>
      hreadyE.mixed ν μ (hTE hν) (hTE hμ) hνμ σ hσ
    hembed := by
      obtain ⟨TT, hsub⟩ := hreadyE.hembed
      exact ⟨TT, fun μ hμ => hsub (hTE hμ)⟩
    h67 := fun hνT hμT hν hμ hνμ A B N f i hf hi =>
      hreadyE.h67 (hTE hνT) (hTE hμT) hν hμ hνμ A B N f i hf hi
    unique := fun ν μ hνT hμT hν hμ hle A B f hf p qB qB' eB eB' hp hidx hq hq' hTF hTF' =>
      hreadyE.unique ν μ (hTE hνT) (hTE hμT) hν hμ hle f hf p qB qB' eB eB' hp hidx hq hq'
        hTF hTF'
  }
  exact ⟨E, hE, D, hTE, hready⟩

end
end AEC
