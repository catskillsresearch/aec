module

public import AEC.Section11.Claim1110

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes
- source: aec.tex:4486, 4316
- step: the K-amalgam identifying the two tuples is read at the level: a Löwenheim–Skolem hull of
  the two images is a strong submodel of size at most `µ` through which both maps factor.
- excerpt: aec.tex 4486 "Types in the pointed scheme over a whole pointed base are the underlying
  K-types: an amalgam or type identification over that base already fixes the point."; 4316 "At an
  eligible uniform level µ, all vertices have size µ."
- reading (interpretation, not a repair): the type of Claim 11.10 is a type of `G_L` at the level
  `µ` (`SamePointedGeometricType`), so the underlying K-amalgam is cut down to size `µ` by the
  Löwenheim–Skolem axiom and coherence before it is pieced.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_10_zero_shrink (K : AbstractElementaryClass.{u}) {n : ℕ}
    {L : Set (Finset (Fin n))} (X Y0 Y1 : GeometricSystem K n L)
    (f0 : GeometricArrow K X Y0) (f1 : GeometricArrow K X Y1)
    {k : ℕ} (labs : Fin k → Finset (Fin n))
    (b0 : ∀ i, (Y0.vertex (labs i)).carrier) (b1 : ∀ i, (Y1.vertex (labs i)).carrier)
    {μ : Cardinal.{u}} (hls : ls K ≤ μ)
    (hc0 : ∀ t, Model.card (Y0.vertex t) ≤ μ) (hc1 : ∀ t, Model.card (Y1.vertex t) ≤ μ)
    (N : Model K.τ) (h0 : ∀ t, Language.Embedding K.τ (Y0.vertex t).carrier N.carrier)
    (h1 : ∀ t, Language.Embedding K.τ (Y1.vertex t).carrier N.carrier)
    (hN : K.Mem N) (hh0 : ∀ t, K.Strong (h0 t)) (hh1 : ∀ t, K.Strong (h1 t))
    (hcomm : ∀ t, (h0 t).comp (f0.onVertex t) = (h1 t).comp (f1.onVertex t))
    (hb : ∀ i, h0 (labs i) (b0 i) = h1 (labs i) (b1 i)) :
    ∃ (N' : Model K.τ) (h0' : ∀ t, Language.Embedding K.τ (Y0.vertex t).carrier N'.carrier)
      (h1' : ∀ t, Language.Embedding K.τ (Y1.vertex t).carrier N'.carrier),
      K.Mem N' ∧ (∀ t, K.Strong (h0' t)) ∧ (∀ t, K.Strong (h1' t)) ∧
      (∀ t, (h0' t).comp (f0.onVertex t) = (h1' t).comp (f1.onVertex t)) ∧
      (∀ i, h0' (labs i) (b0 i) = h1' (labs i) (b1 i)) ∧ Model.card N' ≤ μ := by
  sorry

end
end AEC
