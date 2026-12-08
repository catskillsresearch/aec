module

public import AEC.Section7.infra_72_tied_of_isolated_scheme

/-!
- result: Proposition 7.5 (3), arbitrary working scheme
- step: tied freeness depends on the base tuple only through its bounded diagrams
- excerpt: aec.tex 2904 "For every bounded c in Y, Lemma 7.2 says that (b, c)/W is free from X. Hence x and (b, c) have product over X."
- note: piece of `infra_75s_pf_product`; scheme form of `infra_75_tiedFree_base_congr`. Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Tied freeness, base congruence (any scheme).** -/
theorem infra_75s_base_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (p : TupleOver K S W hμ A)
    {ν' : Cardinal.{u}} {hν' : ν' ∈ W.eligible} {H' : W.Object ν' hν'}
    {incl' : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν' H')}
    (hincl' : W.permitted (X := A) (Y := H') incl')
    (val' : p.idx → Occurrence K S (W.asSystem hν' H'))
    (qB : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx)
    (hD : ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hμ A)),
      #ι < μ → W.DiagramEq (X := H') (Y := p.host)
        (typeJoint (p := (⟨ν', hν', H', incl', hincl', p.idx, val'⟩ :
          TupleOver K S W hμ A)) Z) (typeJoint (p := p) Z))
    (hT : General.IsTiedFreeMixed f p qB eB) :
    General.IsTiedFreeMixed f (⟨ν', hν', H', incl', hincl', p.idx, val'⟩ :
      TupleOver K S W hμ A) qB eB := by
  sorry

end
end AEC
