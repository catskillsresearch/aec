module

public import AEC.Section11.Claim1110Pos
public import AEC.Section11.Theorem119
public import AEC.Section11.GLComplementaryRank
public import AEC.Section11.GLRichExtension

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: AEC/Section11/text.md:174-176
- step: the tree of extensions of X at level µ and its rich leaves.
- excerpt: aec.tex 4494 "Build a tree of extensions of X at level µ. At a node V, the arrow from X preserves the diagram of f. Bounded-tuple homogeneity therefore supplies an isomorphism X ≃ V fixing f. Transport the two witness extensions along this isomorphism to form the children of V. Their marked tuples are fresh over V, and their diagrams with f have the two specified different values. At limit nodes take unions along the branch. Extend chosen basis pieces at every step. Hence along every branch all marked coordinates, at their respective labels, lie in complementary pieces over the initial X. The total size along a branch is µ, so all unions are allowed. Notice that the return isomorphism fixing f uses diagram homogeneity, not categoricity alone."; 4496 "At every leaf make a further rich extension by Proposition 11.6, so that the root has complementary rank µ over the original X_∅."
- note: interpretation, not a repair (Dec 8): a branch is a choice `b : treeLevels sc → Bool` of child at every level; its leaf `V b` comes with the composite arrow from `X` (scheme `sfV b`, geometric `gV b`). The marked tuple of level `η` is `mV b (η, ·)`; together with the image of `f` it has the diagram of `(b^{b η}, f)` (preserved along the arrows from the child at level `η` to the leaf).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Tree of extensions and its rich leaves (aec.tex 4494-4496). -/
theorem infra_11_10_tb_build (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (hn : n ≠ 0) (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hSL : μ.IsStrongLimit) (hext : ClassifyExtend D n L μ)
    (hamal0 : ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ)
    (hrich : RichExtensionsAt D n L μ)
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
    ∃ (V : (treeLevels sc → Bool) → W.Object μ hμ)
      (sfV : ∀ b, SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ (V b)))
      (gV : ∀ b, GeometricArrow K (Gb.G X) (Gb.G (V b)))
      (mV : ∀ b (p : treeLevels sc × ULift.{u} (Fin k)),
        ((Gb.G (V b)).vertex (labs p.2.down)).carrier),
      ∀ b, W.permitted (X := X) (Y := V b) (sfV b) ∧ (gV b).IsPointed (Gb.P X) (Gb.P (V b)) ∧
        (gV b).RootRich μ ∧
        JointlyFreshIndexed (gV b) (fun p : treeLevels sc × ULift.{u} (Fin k) => labs p.2.down)
          (fun p => hlabs p.2.down) (mV b) ∧
        ∀ η, (b η = false → W.DiagramEq (X := V b) (Y := Y0)
            (Sum.elim (fun i => (Gb.F (V b)).toOccurrence
              (⟨labs i.down, hlabs i.down, mV b (η, i)⟩ : Coordinate (Gb.G (V b))))
              (fun j => (sfV b).mapOcc (f j)))
            (typeJoint (p := asTuple sf0 hf0 (freshOcc Gb Y0 labs hlabs b0)) f)) ∧
          (b η = true → W.DiagramEq (X := V b) (Y := Y1)
            (Sum.elim (fun i => (Gb.F (V b)).toOccurrence
              (⟨labs i.down, hlabs i.down, mV b (η, i)⟩ : Coordinate (Gb.G (V b))))
              (fun j => (sfV b).mapOcc (f j)))
            (typeJoint (p := asTuple sf1 hf1 (freshOcc Gb Y1 labs hlabs b1)) f)) := by
  sorry

end
end AEC
