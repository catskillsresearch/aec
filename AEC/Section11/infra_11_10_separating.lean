module

public import AEC.Section11.Claim1110Pos
public import AEC.Section7.infra_79s_id_testing

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: AEC/Section11/text.md:168-170
- step: At a positive number of axes suppose two finite jointly fresh tuples $ b^{0}, b^{1} $ have different types over X.
- excerpt: aec.tex 4488 "At a positive number of axes suppose two finite jointly fresh tuples b^0, b^1 have different types over X. Bounded testing gives a bounded tuple f from X such that D(f, b^0) ≠ D(f, b^1)."
- note: restated Dec 8 (interpretation, not a repair): bounded testing is Theorem 6.6 in the working scheme `G_L` (`GLSchemeBase`), at its sufficiently closed levels; the diagrams are the scheme's `D`-diagrams of `f ⌢ b^i`. Different types are pointed types of `G_L` at the level (`SamePointedGeometricType`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Bounded testing in `G_L` (Theorem 6.6, aec.tex 2643 "an amalgam over A identifying v_0 and
v_1 exists if and only if their diagrams agree on all parameter queries in A of size at most
g(|v_i| + ℵ₀)"). On a class of sufficiently closed levels of the scheme, different types of two
finite tuples over `X` are told apart by a bounded query `f` from `X`. -/
theorem infra_11_10_separating (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (Gb : GLSchemeBase W D n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass W.eligible T ∧
      ∀ μ ∈ T, ∀ hμ : μ ∈ W.eligible, ∃ τ0 : Cardinal.{u}, τ0 < μ ∧
      ∀ (X Y0 Y1 : W.Object μ hμ)
        (sf0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y0))
        (hf0 : W.permitted (X := X) (Y := Y0) sf0)
        (sf1 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y1))
        (hf1 : W.permitted (X := X) (Y := Y1) sf1)
        (g0 : GeometricArrow K (Gb.G X) (Gb.G Y0)) (g1 : GeometricArrow K (Gb.G X) (Gb.G Y1)),
        g0.IsPointed (Gb.P X) (Gb.P Y0) → g1.IsPointed (Gb.P X) (Gb.P Y1) →
        SchemeFacesAgree g0 sf0 (Gb.F X) (Gb.F Y0) →
        SchemeFacesAgree g1 sf1 (Gb.F X) (Gb.F Y1) →
        ∀ (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
          (b0 : ∀ i, ((Gb.G Y0).vertex (labs i)).carrier)
          (b1 : ∀ i, ((Gb.G Y1).vertex (labs i)).carrier),
          ¬ SamePointedGeometricType D μ (Gb.P Y0) (Gb.P Y1) g0 g1 labs b0 b1 →
          ∃ (β : Type u) (f : β → Occurrence K S (W.asSystem hμ X)), #β ≤ τ0 ∧
            ¬ W.DiagramEq (X := Y0) (Y := Y1)
              (typeJoint (p := asTuple sf0 hf0 (freshOcc Gb Y0 labs hlabs b0)) f)
              (typeJoint (p := asTuple sf1 hf1 (freshOcc Gb Y1 labs hlabs b1)) f) := by
  sorry

end
end AEC
