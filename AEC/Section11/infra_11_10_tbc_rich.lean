module

public import AEC.Section11.GLRichExtension
public import AEC.Section11.Theorem119

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: AEC/Section11/text.md:176
- step: rich extensions of arbitrary systems at categorical levels.
- excerpt: aec.tex 4498 "There is a common system U with the same property: present any system and make a rich extension, transporting it over X using categoricity."; 4399 Proposition 11.6(3) "A presentation has an extension by an arrow gaining µ independent complementary coordinates at every active label simultaneously."; 4388 "let µ be sufficiently large for the pointed pregeometry and the no-proper-pair conclusion".
- note: interpretation, not a repair (Dec 8): the rich extension of a presentation (Proposition 11.6(3)) is carried to an arbitrary system through a `G_L` isomorphism (`GLCategoricalAt`), re-choosing the pieces of the image by Lemma 11.4 (4360).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- At sufficiently large levels where `G_L` is categorical, every system has a rich extension. -/
theorem infra_11_10_tbc_rich (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) :
    ∃ μ0 : Cardinal.{u}, ∀ μ, μ0 ≤ μ → ℵ₀ ≤ μ → GLCategoricalAt D n L μ →
      RichExtensionsAt D n L μ := by
  sorry

end
end AEC
