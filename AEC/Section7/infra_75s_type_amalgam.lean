module

public import AEC.Section7.infra_79s_id_testing

/-!
- result: Proposition 7.5 (3), arbitrary working scheme
- step: type-identifying amalgamation at one level
- excerpt: aec.tex 2904 "Type-identifying amalgamation brings W and the actual coupling into a common extension, identifying x and b over X."
- note: piece of `infra_75s_pf_product`; scheme form of `infra_78_same_level_type_amalgam` (the Galois witness compressed into one level-κ object by the mixed downward clause, as in `exists_level_copy`). Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Type-identifying amalgamation at one level (any scheme).** Two tuples over `A` hosted at the
level `κ` of `A` with the same Galois type have a level-`κ` amalgam identifying them. -/
theorem infra_75s_type_amalgam {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {κ : Cardinal.{u}} {hκ : κ ∈ W.eligible}
    {A : W.Object κ hκ} {idx : Type u}
    (t1 t2 : TupleOver K S W hκ A) (e1 : t1.idx ≃ idx) (e2 : t2.idx ≃ idx)
    (h1 : t1.ν = κ) (h2 : t2.ν = κ) (hS : SameGaloisType t1 t2 e1 e2) :
    ∃ (top : W.Object κ hκ)
      (f1 : SystemArrow K S (W.asSystem t1.hν t1.host) (W.asSystem hκ top))
      (f2 : SystemArrow K S (W.asSystem t2.hν t2.host) (W.asSystem hκ top)),
      W.permitted (X := t1.host) (Y := top) f1 ∧
      W.permitted (X := t2.host) (Y := top) f2 ∧
      (∀ v, (f1.onVertex v).comp (t1.incl.onVertex v) =
        (f2.onVertex v).comp (t2.incl.onVertex v)) ∧
      ∀ i : idx,
        (⟨(t1.val (e1.symm i)).1,
            f1.onVertex (t1.val (e1.symm i)).1 (t1.val (e1.symm i)).2⟩ :
          Occurrence K S (W.asSystem hκ top)) =
        ⟨(t2.val (e2.symm i)).1,
            f2.onVertex (t2.val (e2.symm i)).1 (t2.val (e2.symm i)).2⟩ := by
  sorry

end
end AEC
