module

public import AEC.Section7.infra_72_tied_of_marginal_empty
public import AEC.Section7.infra_72_tied_of_isolated_scheme_pos

/-!
Same-level Lemma 7.2 for an arbitrary working scheme. A tuple isolated relative to its
marginal, whose marginal is a tied-free extension, is itself a tied-free extension.
An empty complementary index is the marginal. A nonempty one is a separate tip.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_72_tied_of_isolated_scheme {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
        (A : W.Object ν hν) (B : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f)
        (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B)
        (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        ν = μ → θ ≤ ν → ν ∈ R →
        #q.idx < ν → q.ν = ν → qB.ν = ν →
        IsRelativelyIsolated q e →
        SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
        AEC.General.IsTiedFreeMixed f (q.marginal e)
          (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx) →
        AEC.General.IsTiedFreeMixed f q qB eB := by
  obtain ⟨θ, hpos⟩ := infra_72_tied_of_isolated_scheme_pos W hW R hR
  refine ⟨θ, ?_⟩
  intro ν μ hν hμ A B f hf q qB eB uIdx cIdx e hlev hθ hmem hidx hq hB hIso hExt hMarg
  by_cases hE : IsEmpty cIdx
  · haveI : IsEmpty cIdx := hE
    exact infra_72_tiedFree_of_marginal_empty W f eB e hMarg
  · exact hpos A B f hf q qB eB e hlev hθ hmem hidx hq hB (not_isEmpty_iff.mp hE)
      hIso hExt hMarg

end
end AEC
