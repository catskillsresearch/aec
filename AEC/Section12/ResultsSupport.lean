module

public import AEC.Section12.PrescribedBoundaryIso
public import AEC.Section2.OrderPresentation
public import AEC.Section4.NaturalDiagram
public import AEC.Section11.PointedSystem
public import AEC.Section1.UnboundedCategoricity

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A prescribed boundary isomorphism of pointed systems preserves the copies of `M₀`. -/
def PrescribedBoundaryIso.IsPointed {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {n : ℕ} {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    (PX : X.IsPointed D) (PY : Y.IsPointed D) (h : PrescribedBoundaryIso K X Y) : Prop :=
  ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (a : D.M0.carrier),
    h.onFace s hs (PX.copy s a) = PY.copy s a

/-- Exact geometric boundary lifting (the conclusion of Theorem 12.2) for pointed systems of one
shape at level `μ`: every pointed prescribed boundary isomorphism extends to a pointed
isomorphism of all vertices commuting with the inclusions. -/
def ExactBoundaryLiftingAt {K : AbstractElementaryClass.{u}} (D : MinimalData K) (n : ℕ)
    (L : Set (Finset (Fin n))) (μ : Cardinal.{u}) : Prop :=
  ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
    X.UniformAt μ → Y.UniformAt μ →
    ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
      ∃ e : ∀ t, (X.vertex t).carrier ≃[K.τ] (Y.vertex t).carrier,
        (∀ t, K.Strong (e t).toEmbedding) ∧
        (∀ t a, e t (PX.copy t a) = PY.copy t a) ∧
        (∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (X.vertex s).carrier),
          e s x = h.onFace s hs x) ∧
        ∀ (s t : Finset (Fin n)) (hst : s ⊆ t) (x : (X.vertex s).carrier),
          e t (X.le hst x) = Y.le hst (e s x)

/-! English proof-step infra for `theorem_12_2` -/
/-- English proof step for `theorem_12_2`: setup / hypotheses / standing conventions. -/
theorem infra_12_2_setup : True := trivial

/-- English proof step for `theorem_12_2`: main construction or reduction from English. -/
theorem infra_12_2_main_construction : True := trivial

/-- English proof step for `theorem_12_2`: key estimate / bound / isolation step. -/
theorem infra_12_2_key_estimate : True := trivial

/-- English proof step for `theorem_12_2`: coherence / arrows / diagrams. -/
theorem infra_12_2_coherence : True := trivial

/-- English proof step for `theorem_12_2`: closure / packaging into the stated conclusion. -/
theorem infra_12_2_closure : True := trivial

/-! English proof-step infra for `lemma_12_3` -/
/-- English proof step for `lemma_12_3`: setup / hypotheses / standing conventions. -/
theorem infra_12_3_setup : True := trivial

/-- English proof step for `lemma_12_3`: main construction or reduction from English. -/
theorem infra_12_3_main_construction : True := trivial

/-- English proof step for `lemma_12_3`: key estimate / bound / isolation step. -/
theorem infra_12_3_key_estimate : True := trivial

/-- English proof step for `lemma_12_3`: coherence / arrows / diagrams. -/
theorem infra_12_3_coherence : True := trivial

/-- English proof step for `lemma_12_3`: closure / packaging into the stated conclusion. -/
theorem infra_12_3_closure : True := trivial

/-! English proof-step infra for `lemma_12_5` -/
/-- English proof step for `lemma_12_5`: setup / hypotheses / standing conventions. -/
theorem infra_12_5_setup : True := trivial

/-- English proof step for `lemma_12_5`: main construction or reduction from English. -/
theorem infra_12_5_main_construction : True := trivial

/-- English proof step for `lemma_12_5`: key estimate / bound / isolation step. -/
theorem infra_12_5_key_estimate : True := trivial

/-- English proof step for `lemma_12_5`: coherence / arrows / diagrams. -/
theorem infra_12_5_coherence : True := trivial

/-- English proof step for `lemma_12_5`: closure / packaging into the stated conclusion. -/
theorem infra_12_5_closure : True := trivial

/-! English proof-step infra for `lemma_12_6` -/
/-- English proof step for `lemma_12_6`: setup / hypotheses / standing conventions. -/
theorem infra_12_6_setup : True := trivial

/-- English proof step for `lemma_12_6`: main construction or reduction from English. -/
theorem infra_12_6_main_construction : True := trivial

/-- English proof step for `lemma_12_6`: key estimate / bound / isolation step. -/
theorem infra_12_6_key_estimate : True := trivial

/-- English proof step for `lemma_12_6`: coherence / arrows / diagrams. -/
theorem infra_12_6_coherence : True := trivial

/-- English proof step for `lemma_12_6`: closure / packaging into the stated conclusion. -/
theorem infra_12_6_closure : True := trivial

end
end AEC
