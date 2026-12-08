module

public import AEC.Section11.Claim1110Pos
public import AEC.Section11.Theorem119

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: AEC/Section11/text.md:174
- step: Build a tree of extensions of X at level µ.
- excerpt: Build a tree of extensions of X at level µ. At a node V, the arrow from X preserves the diagram of f. Bounded-tuple homogeneity therefore supplies an isomorphism X ≃ V fixing f. Transport the two witness extensions along this isomorphism to form the children of V. Their marked tuples are fresh over V, and their diagrams with f have the two specified different values.
- note: restated Dec 8 (interpretation, not a repair): the tree lives in the working scheme `G_L` (`GLSchemeBase`); the separated images are compared by the scheme's `D`-diagrams over the reserved coordinates (4502); the first assertion of Theorem 11.9 for the present shape is a hypothesis (4500 "The first assertion for the present shape extends these maps"; 4553 "a fixed shape L whose first assertion has now been established").
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The tree of extensions (aec.tex 4494–4502): from two fresh tuples whose diagrams with a
bounded `f` differ, a common object `U` of `G_L`, at most `χ` reserved coordinates, and `2^ε`
images of `f` in `U` with pairwise different diagrams over them. -/
theorem infra_11_10_tree (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (hn : n ≠ 0) (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hSL : μ.IsStrongLimit) (hext : ClassifyExtend D n L μ)
    (X Y0 Y1 : W.Object μ hμ)
    (sf0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y0))
    (hf0 : W.permitted (X := X) (Y := Y0) sf0)
    (sf1 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y1))
    (hf1 : W.permitted (X := X) (Y := Y1) sf1)
    (g0 : GeometricArrow K (Gb.G X) (Gb.G Y0)) (g1 : GeometricArrow K (Gb.G X) (Gb.G Y1))
    (hp0 : g0.IsPointed (Gb.P X) (Gb.P Y0)) (hp1 : g1.IsPointed (Gb.P X) (Gb.P Y1))
    (hface0 : SchemeFacesAgree g0 sf0 (Gb.F X) (Gb.F Y0))
    (hface1 : SchemeFacesAgree g1 sf1 (Gb.F X) (Gb.F Y1))
    {k : ℕ} (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b0 : ∀ i, ((Gb.G Y0).vertex (labs i)).carrier)
    (b1 : ∀ i, ((Gb.G Y1).vertex (labs i)).carrier)
    (hfr0 : JointlyFreshIndexed g0 labs hlabs b0)
    (hfr1 : JointlyFreshIndexed g1 labs hlabs b1)
    {β : Type u} (f : β → Occurrence K S (W.asSystem hμ X))
    (hdiff : ¬ W.DiagramEq (X := Y0) (Y := Y1)
      (typeJoint (p := asTuple sf0 hf0 (freshOcc Gb Y0 labs hlabs b0)) f)
      (typeJoint (p := asTuple sf1 hf1 (freshOcc Gb Y1 labs hlabs b1)) f))
    (sc : TreeScale μ) (hβ : #β ≤ sc.σ) :
    ∃ F : OrbitFamily W hμ sc β,
      #F.Branch = (2 : Cardinal.{u}) ^ sc.ε ∧
      ∀ b1 b2, b1 ≠ b2 →
        ¬ W.DiagramEq (X := F.U) (Y := F.U) (Sum.elim (F.image b1) F.param)
          (Sum.elim (F.image b2) F.param) := by
  sorry

end
end AEC
