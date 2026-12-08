module

public import AEC.Section11.Claim1110Pos
public import AEC.Section11.Theorem119
public import AEC.Section11.GLComplementaryRank

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: AEC/Section11/text.md:178-180
- step: leaf isomorphism W ≃ U carrying the marked coordinates to the reserved ones.
- excerpt: aec.tex 4500 "For a leaf W, its root marked coordinates and those in U are independent over P(X_∅). Both full root complements have size µ, and the prescribed match uses fewer than µ coordinates. Extend that match to a bijection of root complements. The already proved second assertion for zero axes gives an isomorphism W_∅ ≃ U_∅ over X_∅ carrying all root marked coordinates correctly. At nonroot labels extend the prescribed matches of marked coordinates to bijections of the full pieces, whose sizes are µ. The first assertion for the present shape extends these maps and the root isomorphism to an isomorphism W ≃ U. The old nonroot pieces of X need not be fixed in this step."
- note: interpretation, not a repair (Dec 8): "the already proved second assertion for zero axes" is the hypothesis `hamal0` (Theorem 11.9(2) at zero axes, established before the positive-axis stage of the induction, 4549-4557), as `hext` is the first assertion for the shape (4553). The isomorphism is returned as a permitted scheme arrow (`GLSchemeBase.arrow_exists`, `permitted_iff`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Leaf isomorphism (aec.tex 4500). Two root-rich extensions `V`, `U` of `X` at `μ` with
jointly fresh lists `mV`, `mU` of fewer than `μ` coordinates with the same labels: some permitted
scheme arrow `V → U` carries `mV` to `mU`. -/
theorem infra_11_10_tb_leaf_iso (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (hn : n ≠ 0) (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hSL : μ.IsStrongLimit) (hext : ClassifyExtend D n L μ)
    (hamal0 : ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ)
    (X V U : W.Object μ hμ) (gV : GeometricArrow K (Gb.G X) (Gb.G V))
    (gU : GeometricArrow K (Gb.G X) (Gb.G U))
    (hpV : gV.IsPointed (Gb.P X) (Gb.P V)) (hpU : gU.IsPointed (Gb.P X) (Gb.P U))
    (hrV : gV.RootRich μ) (hrU : gU.RootRich μ)
    {ι : Type u} (hι : #ι < μ) (lab : ι → Finset (Fin n)) (hlab : ∀ i, lab i ∈ L)
    (mV : ∀ i, ((Gb.G V).vertex (lab i)).carrier) (mU : ∀ i, ((Gb.G U).vertex (lab i)).carrier)
    (hfV : JointlyFreshIndexed gV lab hlab mV) (hfU : JointlyFreshIndexed gU lab hlab mU) :
    ∃ φ : SystemArrow K S (W.asSystem hμ V) (W.asSystem hμ U), W.permitted (X := V) (Y := U) φ ∧
      ∀ i, φ.mapOcc ((Gb.F V).toOccurrence (⟨lab i, hlab i, mV i⟩ : Coordinate (Gb.G V))) =
        (Gb.F U).toOccurrence (⟨lab i, hlab i, mU i⟩ : Coordinate (Gb.G U)) := by
  sorry

end
end AEC
