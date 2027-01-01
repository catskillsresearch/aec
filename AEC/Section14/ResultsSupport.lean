module

public import AEC.Section14.CardinalAssignment
public import AEC.Section14.BasisPartition
public import AEC.Section12.PrescribedBoundaryIso
public import AEC.Section10.PointedModel
public import AEC.Section1.CategoricalInUnboundedlyMany
public import AEC.Section1.EventuallyCategorical
public import AEC.Section12.ResultsSupport
public import AEC.Section12.Infra_12_3_b
public import AEC.Section12.Infra_12_5
public import AEC.Section12.Infra_12_6
public import AEC.Section12.Infra_12_2_s1

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-! English proof-step infra for `lemma_14_2` -/





/-! English proof-step infra for `theorem_14_3` -/





/-! English proof-step infra for `corollary_14_4` -/





/-! English proof-step infra for `theorem_14_5` -/





/-- A pointed boundary isomorphism extends to a pointed isomorphism of the tops. -/
def BoundaryExtendsToTop {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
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
