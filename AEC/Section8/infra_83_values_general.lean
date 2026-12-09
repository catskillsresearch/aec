module

public import AEC.Section8.infra_83_samples_language_general
public import AEC.Section8.infra_83_homogeneous_hulls_general
public import AEC.Section8.infra_83_evaluate_on_H_general
public import AEC.Section8.infra_83_vertex_ls_general
public import AEC.Section8.infra_83_bounded_arity_isolation_general
public import AEC.Section8.infra_83_remove_arity_general

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: There is a fixed set-sized finitary term template $ F^{b} $ such that, on a further class of sufficiently closed eligible levels, its values on well-orders are objects of $ C^{b}. $
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Lemma 8.3, first sentence (aec.tex 3339): "There is a fixed set-sized finitary term template F^b
such that, on a further class of sufficiently closed eligible levels, its values on well-orders are
objects of C^b."
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): the stub took an arbitrary template
`F` and only asked for some marked pair of size `#I` at each level, which says nothing about `F`
(it follows from Lemma 8.2's existence clause), while `infra_83_from_values` received an arbitrary
`val` and so had to prove all of Lemma 8.3. The template is now constructed here, and the
conclusion is `Lemma83Values`: the values are marked pairs presented by `F^b`, with the order arrows
carrying the mark. The class lies inside a given eligible subclass `R` ("on a further class of
sufficiently closed eligible levels"), so that `infra_83_from_values` can intersect with Lemma 8.2's
class. Lemma 8.2 is used through the proof ("Proposition 6.15 ... puts Y over X into", 3351ff), so
`[CategoricalUnbounded K]`, `hTA` (Definition 8.1, 3303) and `hord`, `hElig` (aec.tex 3301
"Throughout this Section, C is a working scheme whose arrows are precisely the componentwise strong
embeddings preserving its specified maps and distinguished data"; "An unbounded output class is
asserted under the eligible-subclass hypothesis of Convention 5.3") are taken, as in `lemma_8_2`.
Port plan: the single-model proof `infra_83_lemma_8_3_full_single_closed` (`Lemma83ListStages`:
`infra_83_pair_template_clauses_small`, `infra_83_bounded_list_match`; Stage 1-3 data in
`Lemma83Stages12`, `Lemma83Stage3F/L/X`; isolation in `Lemma83Isolation`). -/
theorem infra_83_values_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ F : TermTemplate K S.doubled, ∃ T, ∃ _hT : Tail W.eligible T, T ⊆ R ∧
      ∃ val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
          #I ∈ T → MarkedPair K S W P,
      ∃ eX : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
          (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
            ((W.asSystem (val I hI).hμ (val I hI).X).obj v).carrier,
      ∃ eY : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
          (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
            ((W.asSystem (val I hI).hμ (val I hI).Y).obj v).carrier,
        Lemma83Values W P F T val eX eY := by
  -- the stages of the English proof, in order
  obtain ⟨SL⟩ := infra_83_samples_language_general W P hpack harr hiso hTA hord hElig R hR
  obtain ⟨Hc⟩ := infra_83_homogeneous_hulls_general W P hpack harr hiso hTA hord hElig R hR SL
  obtain ⟨D⟩ := infra_83_evaluate_on_H_general W P hpack harr hiso hTA hord hElig R hR SL Hc
  have hLS := infra_83_vertex_ls_general W P hpack harr hiso hTA hord hElig R hR D
  have hBA := infra_83_bounded_arity_isolation_general W P hpack harr hiso hTA hord hElig R hR D hLS
  have hAD := infra_83_remove_arity_general W P hpack harr hiso hTA hord hElig R hR D hLS hBA
  exact ⟨D.F, D.T, D.hT, D.hTR, _, _, _, D.values hLS hBA hAD⟩

end
end AEC
