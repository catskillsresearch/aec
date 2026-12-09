module

public import AEC.Section6.General615

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3414
- step: Lemma 6.4 lifts the local comparisons to a placed comparison over layout (8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.4 proof, aec.tex 3414–3415): "Apply Lemma 6.4 to lift its comparisons
to a placed comparison over (8). The layout has two well-ordered horizontal segments
with designated term parts."

REPAIR OF STUB DECOMPOSITION (not of the paper): the previous statement was both clauses
of `general_lemma_6_4`, including the padded clause. Layout (8) is well-ordered, so the
lift is the well-ordered clause. Its conclusion is one enlargement and one placed tuple
`z` of the candidate such that, for every bounded test, the local comparison equals the
placed comparison. The local data `d` and `host` are the realization from mixed diagram
saturation. -/
theorem infra_84_placed_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {fs : W.template.FiniteSupport}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {Adm : ∀ (J : Type u) [LinearOrder J], Prop} :
    type_of% (@AEC.General.general_64_wellOrdered K S W fs μ hμ Adm) :=
  @AEC.General.general_64_wellOrdered K S W fs μ hμ Adm

end
end AEC
