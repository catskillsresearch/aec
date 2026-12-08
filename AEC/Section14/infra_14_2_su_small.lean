module

public import AEC.Section14.ResultsSupport
public import AEC.Section14.BasisPartition

/-!
# Hole tip `infra_14_2_su_small` (Lemma 14.2, retained vertices fit in `χ`)

aec.tex 5306 (Lemma 14.2, proof): "Their sizes are at most χ: the LS bound, point, retained
smaller vertices, and requested data all fit within that cardinal." A vertex of size below `κ`
has size at most `χ`. This is formula (16) of Section 14 (aec.tex 5274): "The span identities and
monotonicity imply rk P(X_t) = max{κ_s : s ∈ L, s ⊆ t} = κ_{a_L(t)}. All these ranks are at least
γ, so Corollary 10.10 shows that the same formula gives ‖X_t‖."

Hypothesis `hγbasis` (interpretation, not a repair) is Section 14's standing choice of `γ`
(aec.tex 5266): "Choose it strictly above the no-growth threshold λ of Corollary 10.10 ... In
every pointed model of cardinality at least γ, model cardinality equals the cardinality of a basis
of its point geometry." It is stated in the form of Corollary 10.10's rank clause.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_2_su_small (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (γ χ κ : Cardinal.{u})
    (A : CardinalAssignment n L γ)
    (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (hγ : aleph0 ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    (hχ : γ ≤ χ) (hχκ : χ < κ)
    (hsmall : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) :
    ∀ t, Model.card (X.vertex t) < κ → Model.card (X.vertex t) ≤ χ := by
  sorry

end
end AEC
