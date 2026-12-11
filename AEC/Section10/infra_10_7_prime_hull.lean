module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.ProductAxioms

/-!
- result: Proposition 10.7 helper (the placed hull), scheme level, for the pointed
  single-model data of Section 10
- excerpt: aec.tex 4082 (Proposition 10.7): "One may keep the chain inside N: at each step primeness embeds the required all-dominated increment into N..."
- uses: Theorem 7.9 existence and same-level primeness, aec.tex 3071 "There is an all-dominated
  object over X + b, and it embeds over these data into an actual ambient containing the given
  list."
- step: aec.tex 4082 (Proposition 10.7): "One may keep the chain inside N: at each step
  primeness embeds the required all-dominated increment into N over its already placed base and
  the specified next list."
- note: the earlier model-level statement also asserted that the image lies in the closure of
  `P(A)` and the list; that clause is not in the paper and was removed. Freeness of the next point
  over the placed hull (Proposition 7.5(3), Lemma 10.1) is the content of `infra_10_7_prime_avoid`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 10.7 helper: placed hull (Theorem 7.9 existence and same-level primeness).**
Paper-faithful form of aec.tex 4082: "at each step primeness embeds the required all-dominated
increment into N over its already placed base and the specified next list". For the λ₀-object `X`
inside the λ₀-object `H` (via `incl`) and the finite list `ys` of `H`, the all-dominated
realization `(Y, f, bs)` of the type of `ys` over `X` (Theorem 7.9) embeds into `H` over `X`,
sending `bs` to `ys`. -/
theorem infra_10_7_prime_hull (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed)
    (X H : SMObject K D.lam0)
    (incl : SystemArrow K oneVertexShape
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 X)
      ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 H))
    (hincl : (singleModelData_of_categorical K).scheme.permitted (X := X) (Y := H) incl)
    (ys : List H.model.carrier) :
    ∃ (Y : SMObject K D.lam0)
      (f : SystemArrow K oneVertexShape
        ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 X)
        ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 Y))
      (bs : ULift.{u} (Fin ys.length) → Occurrence K oneVertexShape
        ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 Y))
      (j : SystemArrow K oneVertexShape
        ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 Y)
        ((singleModelData_of_categorical K).scheme.asSystem hD0.2.1 H)),
      AllDominated f trivial _ bs ∧
      SameGaloisType
        (asTuple (W := (singleModelData_of_categorical K).scheme) (idx := ULift.{u} (Fin ys.length))
          incl hincl (fun i => H.occ (ys.get i.down)))
        (asTuple f trivial bs) (Equiv.refl _) (Equiv.refl _) ∧
      SystemArrow.comp f j = incl ∧
      ∀ i, j.onVertex (bs i).1 (bs i).2 = ys.get i.down := by
  classical
  let P := singleModelData_of_categorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have hμC : D.lam0 ∈ infra_615_closed P := by
    refine ⟨hμ, ?_⟩
    intro σ hσ hσμ β₀ hβ₀
    exact (hD0.2.2.1 σ hσ hσμ).1.2 β₀ hβ₀
  have hμ79 : D.lam0 ∈ infra_78_closedTail P ∩ infra_615_closed P :=
    ⟨hD0.2, hμC⟩
  let b' : ULift.{u} (Fin ys.length) → Occurrence K oneVertexShape (P.scheme.asSystem hμ H) :=
    fun i => H.occ (ys.get i.down)
  let p : TupleOver K oneVertexShape P.scheme hμ X :=
    asTuple (W := P.scheme) (idx := ULift.{u} (Fin ys.length)) incl hincl b'
  have hfin : Finite p.idx := by
    change Finite (ULift.{u} (Fin ys.length))
    infer_instance
  obtain ⟨Y, f, hf, bs, hAll, hSame⟩ :=
    infra_79_existence_at P ⟨infra_79_tail P, infra_79_retraction_pair P⟩ hμ79 X p hfin
  obtain ⟨j, hj, hjcomm, hjval⟩ :=
    infra_79_primeness_same_level hμ X p hfin Y f hf bs hAll hSame H incl hincl b'
      (SameGaloisType.refl p)
  refine ⟨Y, f, bs, j, hAll, hSame, hjcomm, fun i => ?_⟩
  have h := hjval i
  rw [infra_75_push_unit] at h
  exact h

end
end AEC
