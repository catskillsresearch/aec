module

public import AEC.Section11.Claim1110
public import AEC.Section10.Results

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes, step 2 (fresh is free)
- source: aec.tex:4486
- step: Types in the pointed scheme over a whole pointed base are the underlying K-types
- excerpt: Proof. At zero axes this is the base-change calculation of Proposition 10.7.
- reading: on zero axes a jointly fresh tuple is a list of distinct new basis elements of the
  root over `P(X_∅)`: its entries are points and, appended to any independent list from the
  image of `X_∅`, stay independent (the hypotheses of Proposition 10.7's base change, in the form
  of `infra_10_7_same_type`). INTERPRETATION (Dec 8), not a repair of the English proof.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_10_zk_fresh_indep (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {L : Set (Finset (Fin 0))}
    (X Y : GeometricSystem K 0 L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (f : GeometricArrow K X Y) (hf : f.IsPointed PX PY)
    (k : ℕ) (labs : Fin k → Finset (Fin 0)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, (Y.vertex (labs i)).carrier) (hfr : JointlyFreshIndexed f labs hlabs b) :
    (∀ x ∈ List.ofFn (fun i => Y.le (fun z _ => z.elim0 : labs i ⊆ ∅) (b i)),
        InPointSet D (Y.vertex ∅) (PY.copy ∅) x) ∧
      ∀ F : List (X.vertex ∅).carrier, FiniteIndependent D (X.vertex ∅) (PX.copy ∅) F →
        FiniteIndependent D (Y.vertex ∅) (PY.copy ∅)
          (F.map (f.onVertex ∅) ++ List.ofFn (fun i => Y.le (fun z _ => z.elim0 : labs i ⊆ ∅) (b i))) := by
  sorry

end
end AEC
