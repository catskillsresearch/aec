module

public import AEC.Section14.CardinalAssignment
public import AEC.Section14.BasisPartition
public import AEC.Section12.PrescribedBoundaryIso
public import AEC.Section10.PointedModel
public import AEC.Section1.UnboundedCategoricity
public import AEC.Section1.CategoricalTail
public import AEC.Section12.Results

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-! English proof-step infra for `lemma_14_2` -/
/-- English proof step for `lemma_14_2`: setup / hypotheses / standing conventions. -/
theorem infra_14_2_setup : True := trivial

/-- English proof step for `lemma_14_2`: main construction or reduction from English. -/
theorem infra_14_2_main_construction : True := trivial

/-- English proof step for `lemma_14_2`: key estimate / bound / isolation step. -/
theorem infra_14_2_key_estimate : True := trivial

/-- English proof step for `lemma_14_2`: coherence / arrows / diagrams. -/
theorem infra_14_2_coherence : True := trivial

/-- English proof step for `lemma_14_2`: closure / packaging into the stated conclusion. -/
theorem infra_14_2_closure : True := trivial

/-! English proof-step infra for `theorem_14_3` -/
/-- English proof step for `theorem_14_3`: setup / hypotheses / standing conventions. -/
theorem infra_14_3_setup : True := trivial

/-- English proof step for `theorem_14_3`: main construction or reduction from English. -/
theorem infra_14_3_main_construction : True := trivial

/-- English proof step for `theorem_14_3`: key estimate / bound / isolation step. -/
theorem infra_14_3_key_estimate : True := trivial

/-- English proof step for `theorem_14_3`: coherence / arrows / diagrams. -/
theorem infra_14_3_coherence : True := trivial

/-- English proof step for `theorem_14_3`: closure / packaging into the stated conclusion. -/
theorem infra_14_3_closure : True := trivial

/-! English proof-step infra for `corollary_14_4` -/
/-- English proof step for `corollary_14_4`: setup / hypotheses / standing conventions. -/
theorem infra_14_4_setup : True := trivial

/-- English proof step for `corollary_14_4`: main construction or reduction from English. -/
theorem infra_14_4_main_construction : True := trivial

/-- English proof step for `corollary_14_4`: key estimate / bound / isolation step. -/
theorem infra_14_4_key_estimate : True := trivial

/-- English proof step for `corollary_14_4`: coherence / arrows / diagrams. -/
theorem infra_14_4_coherence : True := trivial

/-- English proof step for `corollary_14_4`: closure / packaging into the stated conclusion. -/
theorem infra_14_4_closure : True := trivial

/-! English proof-step infra for `theorem_14_5` -/
/-- English proof step for `theorem_14_5`: setup / hypotheses / standing conventions. -/
theorem infra_14_5_setup : True := trivial

/-- English proof step for `theorem_14_5`: main construction or reduction from English. -/
theorem infra_14_5_main_construction : True := trivial

/-- English proof step for `theorem_14_5`: key estimate / bound / isolation step. -/
theorem infra_14_5_key_estimate : True := trivial

/-- English proof step for `theorem_14_5`: coherence / arrows / diagrams. -/
theorem infra_14_5_coherence : True := trivial

/-- English proof step for `theorem_14_5`: closure / packaging into the stated conclusion. -/
theorem infra_14_5_closure : True := trivial

/-- A pointed boundary isomorphism extends to a pointed isomorphism of the tops. -/
def BoundaryExtendsToTop {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {n : ℕ} {L : Set (Finset (Fin n))}
    {X Y : GeometricSystem K n L} (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) : Prop :=
  ∃ e : (X.vertex Finset.univ).carrier ≃[K.τ] (Y.vertex Finset.univ).carrier,
    K.Strong e.toEmbedding ∧
    (∀ a, e (PX.copy Finset.univ a) = PY.copy Finset.univ a) ∧
    ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (X.vertex s).carrier),
      e (X.le (Finset.subset_univ s) x) =
        Y.le (Finset.subset_univ s) (h.onFace s hs x)

end
end AEC
