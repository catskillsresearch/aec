module

public import AEC.Section11.Claim1110Pos
public import AEC.Section11.Theorem119
public import AEC.Section11.GLComplementaryRank
public import AEC.Section11.GLRichExtension

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: AEC/Section11/text.md:176
- step: the common system U with reserved coordinates.
- excerpt: aec.tex 4498 "There is a common system U with the same property: present any system and make a rich extension, transporting it over X using categoricity. For each level η < ϵ reserve in U a finite tuple c_η of coordinates with the same labels as the marked tuple at that level. Choose all of these coordinates from complementary pieces over X. Their total number is at most χ."
- note: "the same property" is root complementary rank µ over X_∅ (4496, `GeometricArrow.RootRich`); the reserved coordinates are a jointly fresh list (Definition 11.8: "a sublist of the complementary pieces") indexed by any type of size below µ.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Common system (aec.tex 4498): an extension `U` of `X` at `μ`, root-rich over `X_∅`, with a
jointly fresh list of reserved coordinates of any prescribed labels, fewer than `μ` of them. -/
theorem infra_11_10_tb_common (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {S : SystemShape.{u}} (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (hn : n ≠ 0) (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hSL : μ.IsStrongLimit) (hext : ClassifyExtend D n L μ)
    (hamal0 : ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ)
    (hrich : RichExtensionsAt D n L μ)
    (X : W.Object μ hμ) {ι : Type u} (hι : #ι < μ) (lab : ι → Finset (Fin n))
    (hlab : ∀ i, lab i ∈ L) :
    ∃ (U : W.Object μ hμ) (gU : GeometricArrow K (Gb.G X) (Gb.G U)),
      gU.IsPointed (Gb.P X) (Gb.P U) ∧ gU.RootRich μ ∧
      ∃ mU : ∀ i, ((Gb.G U).vertex (lab i)).carrier, JointlyFreshIndexed gU lab hlab mU := by
  sorry

end
end AEC
