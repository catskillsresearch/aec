module

public import AEC.Section14.ResultsSupport
public import AEC.Section14.Infra_14_2
public import AEC.Section14.Infra_14_3
public import AEC.Section14.Infra_14_4
public import AEC.Section14.Infra_14_5

/-!
# Parent module (assemble + paper goals)

Hole tips are in separate `infra_*.lean` modules. Shared defs/setup live in
`ResultsSupport.lean`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_3_assemble (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) :
    ∃ γ : Cardinal.{u}, aleph0 ≤ γ ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))}, Admissible n L →
      ∀ (A : CardinalAssignment n L γ)
        (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        (∀ s (hs : s ∈ L), X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s) →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
          ∃ e : (X.vertex Finset.univ).carrier ≃[K.τ] (Y.vertex Finset.univ).carrier,
            K.Strong e.toEmbedding ∧
            (∀ a, e (PX.copy Finset.univ a) = PY.copy Finset.univ a) ∧
            ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (X.vertex s).carrier),
              e (X.le (Finset.subset_univ s) x) =
                Y.le (Finset.subset_univ s) (h.onFace s hs x) := by
  exact infra_14_3_remaining K D hD hD0 hls0
/-- **Theorem 14.3** (Exact lifting at every larger cardinal). For every finite allowed shape
and every monotone assignment `(κ_s : s ∈ L)` of cardinals at least `γ`, any prescribed boundary
isomorphism between two systems with that assignment extends to an isomorphism of their tops.

**Statement (restated, honest form, open):** `γ` is the threshold produced by the construction
(existential), the systems are pointed for `D` and *have* the assignment
(`pieceRank s = A.kappa s`), the boundary isomorphism is pointed, and the top isomorphism is
pointed and extends `h` on every proper face. The former statement did not link `A` to `X`, `Y`
and was false for arbitrary systems (`AEC.Audit.theorem_14_3_arbitrary_false`). -/
theorem theorem_14_3 (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) :
    ∃ γ : Cardinal.{u}, aleph0 ≤ γ ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))}, Admissible n L →
      ∀ (A : CardinalAssignment n L γ)
        (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        (∀ s (hs : s ∈ L), X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s) →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
          ∃ e : (X.vertex Finset.univ).carrier ≃[K.τ] (Y.vertex Finset.univ).carrier,
            K.Strong e.toEmbedding ∧
            (∀ a, e (PX.copy Finset.univ a) = PY.copy Finset.univ a) ∧
            ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : (X.vertex s).carrier),
              e (X.le (Finset.subset_univ s) x) =
                Y.le (Finset.subset_univ s) (h.onFace s hs x) :=
  infra_14_3_assemble K D hD hD0 hls0
theorem infra_14_4_assemble (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) :
    ∃ γ : Cardinal.{u}, ∀ κ, γ ≤ κ →
      ∀ M N : PointedModel K D, D.HasDiagram M.M M.copy → D.HasDiagram N.M N.copy →
        Model.card M.M = κ → Model.card N.M = κ →
        ∃ e : M.M.carrier ≃[K.τ] N.M.carrier,
          K.Strong e.toEmbedding ∧ e.toEmbedding.comp M.copy = N.copy := by
  exact infra_14_4_remaining K D hD hD0 hls0
/-- **Corollary 14.4** (Pointed categoricity on a tail). Above a threshold `γ`, any two models
of a given cardinality that carry the fixed point pattern are pointedly isomorphic.

**Statement change:** now assumes the paper's standing hypothesis `CategoricalInUnboundedlyMany K`.
The unconditional form is false (`AEC.Audit.Pred.corollary_14_4_unconditional_false`: sets with
a unary predicate, which are categorical in no infinite cardinal). grokbot_01: the product clauses
`D.ProductAxioms` of Definition 10.3 are now explicit. `LS(K) ≤ λ₀`: λ₀ is "a sufficiently
closed single-model level" (Proposition 10.2); the proof's basis of the point geometry and
Corollary 10.10 ("Its size is the model cardinality by Corollary 10.10") need Theorem 10.5's
setting. 
INTERPRETATION (Dec 15): "any two models of cardinality κ carrying the fixed point pattern"
(aec.tex 5292). The fixed point pattern is a distinguished strong copy of M₀ whose enumeration has
the fixed diagram ∆ (aec.tex 4017, 5304), so both pointed models now carry
`D.HasDiagram M.M M.copy`. Without ∆ two strong copies of M₀ with different stable diagrams cannot
be matched by an isomorphism, and the former statement used the vacuous legacy `MinimalTypeData.Delta`.
-/
theorem corollary_14_4 (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) :
    ∃ γ : Cardinal.{u}, ∀ κ, γ ≤ κ →
      ∀ M N : PointedModel K D, D.HasDiagram M.M M.copy → D.HasDiagram N.M N.copy →
        Model.card M.M = κ → Model.card N.M = κ →
        ∃ e : M.M.carrier ≃[K.τ] N.M.carrier,
          K.Strong e.toEmbedding ∧ e.toEmbedding.comp M.copy = N.copy :=
  infra_14_4_assemble K D hD hD0 hls0
theorem infra_14_5_assemble (K : AbstractElementaryClass.{u}) :
    CategoricalInUnboundedlyMany K → EventuallyCategorical K := by
  exact infra_14_5_remaining K
/-- **Theorem 14.5** (Categoricity on a tail). An AEC categorical in unboundedly many cardinals
is categorical in every cardinal above some threshold, including existence of a model at each
such cardinal. -/
theorem theorem_14_5 (K : AbstractElementaryClass.{u}) :
    CategoricalInUnboundedlyMany K → EventuallyCategorical K :=
  infra_14_5_assemble K

end
end AEC
