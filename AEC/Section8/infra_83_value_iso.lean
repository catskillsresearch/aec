module

public import AEC.Section8.infra_82_iso_extend_general
public import AEC.Section8.infra_82_mixed_reflect_homo

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: Every marked pair at a level is isomorphic to a value of this template of that size.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Lemma 8.3, third sentence (aec.tex 3339): "Every marked pair at a level is isomorphic to a value
of this template of that size." Two marked pairs at one level are isomorphic: the bases are
isomorphic (Definition 5.2, "Consequently all objects at any one eligible level are isomorphic") and
Lemma 8.2 extends the isomorphism (3317 "An isomorphism e: X ≃ X' extends to an isomorphism
(X, Y, b) ≃ (X', Y', b')"). REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): new stub;
the class is Lemma 8.2's (`infra_82_iso_extend_eligible`), with its hypotheses. -/
theorem infra_83_value_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hord : IsOrdinaryScheme W) (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
    ∀ M N : MarkedPair K S W P, M.μ ∈ T → M.μ = N.μ →
      ∃ arr : MarkedArrow K S W P M N,
        (∀ v, Function.Bijective (arr.onX.onVertex v)) ∧
        ∀ v, Function.Bijective (arr.onY.onVertex v) := by
  classical
  obtain ⟨T, hT, hext⟩ := infra_82_iso_extend_eligible W P hpack harr hiso hord hElig R hR
  obtain ⟨θ, hθ⟩ := infra_82_mixed_reflect_homo W P hpack harr hiso R hR
  refine ⟨eligibleTail T θ, hT.tail θ, fun M N hM hMN => ?_⟩
  have hMT : M.μ ∈ T := hM.1
  have hNT : N.μ ∈ T := hMN ▸ hMT
  have h0 : #PEmpty.{u + 1} < M.μ := by
    rw [Cardinal.mk_eq_zero]
    exact Cardinal.aleph0_pos.trans_le (W.eligible_infinite M.μ M.hμ)
  -- "Consequently all objects at any one eligible level are isomorphic" (Definition 5.2): the
  -- empty lists realize the same diagram, so the bases are isomorphic by a permitted arrow.
  obtain ⟨e, hperm, hbij, -⟩ := hθ M N (hT.1 hMT) hM.2 hMN
    (fun i : PEmpty.{u + 1} => i.elim) (fun i => i.elim) h0 (W.diagram_empty _ _)
  -- Lemma 8.2 (3317): "An isomorphism e: X ≃ X' extends to an isomorphism (X, Y, b) ≃ (X', Y', b')".
  obtain ⟨arr, harr', hY⟩ := hext M N e hMT hNT hbij hperm
  exact ⟨arr, fun v => harr' ▸ hbij v, hY⟩

end
end AEC
