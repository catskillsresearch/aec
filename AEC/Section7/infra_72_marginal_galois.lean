module

public import AEC.Section7.RelativeIsolation
public import AEC.Section7.GeneralVocabulary
public import AEC.Section5.PackageClauses

/-!
A structural isomorphism that agrees with the given arrow on the isolating fragment and on an
approximation family preserves the Galois type of the marginal.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_72_marginal_galois {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
        (A B : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
        (_hf : W.permitted (X := A) (Y := B) f)
        (q : TupleOver K S W hμ A) (qB : TupleOver K S W hμ B)
        (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
        {wι : Type u} (Wfrag : wι → Occurrence K S (W.asSystem hμ A))
        (_hfrag : IsIsolatingFragment q e Wfrag)
        (seq : ApproximationSequence q)
        (_hTied : AEC.General.IsTiedFreeMixed f (q.marginal e)
          (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx))
        (_hq : q.ν = μ) (_hB : qB.ν = μ),
        μ ∈ R → θ ≤ μ →
        ∀ (ψ : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
          (hψ : W.permitted (X := A) (Y := B) ψ),
          W.IsStructIso (X := A) (Y := B) ψ →
          (∀ w, ψ.mapOcc (Wfrag w) = f.mapOcc (Wfrag w)) →
          (∀ i j, ψ.mapOcc (seq.family i j) = f.mapOcc (seq.family i j)) →
          SameGaloisType (q.marginal e)
            ((qB.restrict ψ hψ).marginal (eB.symm.trans e))
            (Equiv.refl uIdx) (Equiv.refl uIdx) := by
  sorry

end
end AEC
