module

public import AEC.Section11.Claim1110

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes
- source: aec.tex:4486
- step: Types in the pointed scheme over a whole pointed base are the underlying K-types: an amalgam or type identification over that base already fixes the point.
- reading: on zero axes an arrow of `G_∅` is a pointed strong embedding for which some basis of
  the domain's point set extends to a basis of the codomain's (aec.tex 4332). A K-amalgam of the
  roots over `X_∅` carries the copy of `M₀` (it commutes with `f₀, f₁`, which fix the point), so
  it is a pointed model; with a basis of its point set it is a pointed zero-axis system, and both
  maps are arrows of `G_∅` (Lemma 11.4: independent images extend to bases).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_10_zero_lift (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (hn : n = 0)
    (X Y0 Y1 : GeometricSystem K n L) (PX : X.IsPointed D) (P0 : Y0.IsPointed D)
    (P1 : Y1.IsPointed D) (f0 : GeometricArrow K X Y0) (f1 : GeometricArrow K X Y1)
    (hf0 : f0.IsPointed PX P0) (hf1 : f1.IsPointed PX P1)
    {k : ℕ} (labs : Fin k → Finset (Fin n))
    (b0 : ∀ i, (Y0.vertex (labs i)).carrier) (b1 : ∀ i, (Y1.vertex (labs i)).carrier)
    (N : Model K.τ) (h0 : ∀ t, Language.Embedding K.τ (Y0.vertex t).carrier N.carrier)
    (h1 : ∀ t, Language.Embedding K.τ (Y1.vertex t).carrier N.carrier)
    (hN : K.Mem N) (hh0 : ∀ t, K.Strong (h0 t)) (hh1 : ∀ t, K.Strong (h1 t))
    (hcomm : ∀ t, (h0 t).comp (f0.onVertex t) = (h1 t).comp (f1.onVertex t))
    (hb : ∀ i, h0 (labs i) (b0 i) = h1 (labs i) (b1 i)) :
    SamePointedGeometricType D P0 P1 f0 f1 labs b0 b1 := by
  sorry

end
end AEC
