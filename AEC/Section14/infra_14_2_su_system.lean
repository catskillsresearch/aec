module

public import AEC.Section11.Repiece
public import AEC.Section14.BasisPartition
public import AEC.Section10.PointMatroid

/-!
# Hole tip `infra_14_2_su_system` (Lemma 14.2, the closed submodels form a subsystem)

aec.tex 5312–5322 (Lemma 14.2, proof): "Coherence makes all successive and vertex inclusions
strong ... Put I_{s,-} = H_{s,-} ∩ P(U_{s,-}) ... Every point of P(U_{t,-}) ... occurs in a
finite-stage model, and its supporting coordinates were subsequently placed at their own labels.
Conversely, each point set P(U_{t,-}) ... is relatively closed in the ambient model and contains
all selected coordinates below t. Therefore P(U_{t,-}) = cl(⋃_{s ∈ L, s ⊆ t} I_{s,-}) ... The
selected pieces are subsets of the single global independent basis and hence are independent
together. ... Finally, the selected subsets increase when old subsystems are included. Being
subsets of the same global basis proves the relative independence requirement for their
inclusions, using the criterion of Lemma 11.4."

One side at a time: strong submodels `U t ≤_K X_t` closed under the inclusions, containing the
point `M₀`, and carrying a finite support (from the selected coordinates `H_s ∩ U_s`) for each of
their points form a pointed subsystem with pieces `H_s ∩ U_s`, mapping into `X` re-pieced by the
fixed partition, through which every old subsystem inside the `U t` factors.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_2_su_system (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier) (hbasX : PX.IsBasisPartition HX)
    (U : Finset (Fin n) → Model K.τ)
    (i : ∀ t, Language.Embedding K.τ (U t).carrier (X.vertex t).carrier)
    (hU : ∀ t, K.Mem (U t)) (hi : ∀ t, K.Strong (i t))
    (hle : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (y : (U s).carrier),
      X.le hst (i s y) ∈ Set.range (i t))
    (hcopy : ∀ t a, PX.copy t a ∈ Set.range (i t))
    (hsupp : ∀ t (y : (U t).carrier), i t y ∈ X.inP t →
      InClosure (X.indep t)
        {w | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ z ∈ Set.range (i s) ∧
          X.le hst z = w} (i t y)) :
    ∃ (UX : GeometricSystem K n L) (PUX : UX.IsPointed D)
      (intoX : GeometricArrow K UX (X.repiece HX)),
      (∀ t, (intoX.onVertex t).comp (PUX.copy t) = PX.copy t) ∧
      (∀ t, Set.range (intoX.onVertex t) = Set.range (i t)) ∧
      (∀ s (hs : s ∈ L), intoX.onVertex s '' UX.piece s hs = HX s hs ∩ Set.range (i s)) ∧
      ∀ (OldX : GeometricSystem K n L) (POX : OldX.IsPointed D)
        (oldX : GeometricArrow K OldX (X.repiece HX)),
        (∀ t, (oldX.onVertex t).comp (POX.copy t) = PX.copy t) →
        (∀ t, Set.range (oldX.onVertex t) ⊆ Set.range (i t)) →
        ∃ keepX : GeometricArrow K OldX UX, keepX.IsPointed POX PUX ∧
          ∀ t, (intoX.onVertex t).comp (keepX.onVertex t) = oldX.onVertex t := by
  sorry

end
end AEC
