module

public import AEC.Section11.Claim1110Pos
public import AEC.Section11.Theorem119

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: AEC/Section11/text.md:174-180
- step: the tree of extensions, its rich leaves, and the leaf isomorphisms onto a common system U with reserved tuples c_η.
- excerpt: aec.tex 4494 "Build a tree of extensions of X at level µ. At a node V, the arrow from X preserves the diagram of f. Bounded-tuple homogeneity therefore supplies an isomorphism X ≃ V fixing f. Transport the two witness extensions along this isomorphism to form the children of V. Their marked tuples are fresh over V, and their diagrams with f have the two specified different values. At limit nodes take unions along the branch. Extend chosen basis pieces at every step."; 4498 "There is a common system U with the same property ... For each level η < ϵ reserve in U a finite tuple c_η of coordinates with the same labels as the marked tuple at that level. Choose all of these coordinates from complementary pieces over X. Their total number is at most χ."; 4500 "The first assertion for the present shape extends these maps and the root isomorphism to an isomorphism W ≃ U."; 4502 "Let f_W be the image of f in U."
- note: interpretation, not a repair (Dec 8): the conclusion records what the leaf isomorphism W ≃ U gives on diagrams: at every level η the reserved tuple `c η` together with the image `fB b` of `f` has the diagram of `(b^i, f)` for the child `i = b η` taken at η ("their diagrams with f have the two specified different values", preserved along arrows and isomorphisms).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The levels `η < ϵ` of the binary tree (aec.tex 4490 "the binary tree of height ϵ"). -/
abbrev treeLevels {μ : Cardinal.{u}} (sc : TreeScale μ) : Type u := sc.ε.out

/-- The tree of extensions and its leaves read in the common system `U` (aec.tex 4494-4502). For
each branch `b` (a choice of child at every level) and level `η`, the reserved tuple `c η` with the
image `fB b` of `f` has the diagram of `(b^{b η}, f)`. -/
theorem infra_11_10_tree_leaves (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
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
    (sc : TreeScale μ) (hβ : #β ≤ sc.σ) :
    ∃ (U : W.Object μ hμ) (c : treeLevels sc → ULift.{u} (Fin k) → Occurrence K S (W.asSystem hμ U))
      (fB : (treeLevels sc → Bool) → β → Occurrence K S (W.asSystem hμ U)),
      ∀ (b : treeLevels sc → Bool) (η : treeLevels sc),
        (b η = false → W.DiagramEq (X := U) (Y := Y0) (Sum.elim (c η) (fB b))
          (typeJoint (p := asTuple sf0 hf0 (freshOcc Gb Y0 labs hlabs b0)) f)) ∧
        (b η = true → W.DiagramEq (X := U) (Y := Y1) (Sum.elim (c η) (fB b))
          (typeJoint (p := asTuple sf1 hf1 (freshOcc Gb Y1 labs hlabs b1)) f)) := by
  sorry

end
end AEC
