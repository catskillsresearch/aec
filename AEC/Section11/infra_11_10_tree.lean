module

public import AEC.Section11.Claim1110

/-!
# Hole tip `infra_11_10_tree`

The binary tree in the proof of Claim 11.10. From a separating tuple `f`, build extensions of
`X` of height `ε`. At a node, bounded-tuple homogeneity supplies an isomorphism fixing `f`, and
the two children carry the two diagrams. Limits are unions. Each leaf is compared, after a rich
extension, with one common system `U` in which at most `χ` reserved coordinates have been chosen.
Branches that split produce images of `f` in different orbits over those coordinates, and there
are `2^ε` branches.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_10_tree (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (hn : n ≠ 0) {μ : Cardinal.{u}}
    (hμ : Order.succ ℵ₀ ≤ μ) (hSL : μ.IsStrongLimit) (hcat : GLCategoricalAt D n L μ)
    (X Y0 Y1 : GeometricSystem K n L) (PX : X.IsPointed D) (P0 : Y0.IsPointed D)
    (P1 : Y1.IsPointed D) (hX : X.UniformAt μ) (hY0 : Y0.UniformAt μ) (hY1 : Y1.UniformAt μ)
    (f0 : GeometricArrow K X Y0) (f1 : GeometricArrow K X Y1)
    (hf0 : f0.IsPointed PX P0) (hf1 : f1.IsPointed PX P1)
    {k : ℕ} (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b0 : ∀ i, (Y0.vertex (labs i)).carrier)
    (b1 : ∀ i, (Y1.vertex (labs i)).carrier)
    (hfr0 : JointlyFreshIndexed f0 labs hlabs b0)
    (hfr1 : JointlyFreshIndexed f1 labs hlabs b1)
    (t : BaseTuple X) (hdiff : DiagramsDiffer P0 P1 f0 f1 labs b0 b1 t)
    (sc : TreeScale μ) (hsc : sc.arity = t.len) :
    ∃ F : OrbitFamily (K := K) (n := n) (L := L) D μ sc,
      #F.Branch = (2 : Cardinal.{u}) ^ sc.ε ∧
      ∀ b1 b2, b1 ≠ b2 →
        ¬ SameOrbit F.PU F.param sc.arity F.label (F.image b1) (F.image b2) := by
  sorry

end
end AEC
