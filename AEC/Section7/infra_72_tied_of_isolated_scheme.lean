module

public import AEC.Section7.RelativeIsolation
public import AEC.Section7.GeneralVocabulary
public import AEC.Section5.PackageClauses

/-!
Same-level Lemma 7.2 for an arbitrary working scheme. A tuple isolated relative to its
marginal, whose marginal is a tied-free extension, is itself a tied-free extension.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_72_tied_of_isolated_scheme {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (_hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
        (A : W.Object ν hν) (B : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f)
        (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B)
        (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        ν = μ → θ ≤ ν → ν ∈ R →
        #q.idx < ν →
        IsRelativelyIsolated q e →
        SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
        AEC.General.IsTiedFreeMixed f (q.marginal e)
          (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx) →
        AEC.General.IsTiedFreeMixed f q qB eB := by
  sorry

end
end AEC
