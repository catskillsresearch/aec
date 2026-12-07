module

public import AEC.Section7.infra_72_tied_step_at_level
public import AEC.Section7.infra_72_marginal_galois

/-!
Same-level Lemma 7.2 when the complementary coordinates are nonempty. The move isomorphism
supplies the arrow; the marginal Galois type along that arrow is `infra_72_marginal_galois`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_72_tied_of_isolated_scheme_pos {K : AbstractElementaryClass.{u}}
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
        #q.idx < ν → q.ν = ν → qB.ν = ν → Nonempty cIdx →
        IsRelativelyIsolated q e →
        SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
        AEC.General.IsTiedFreeMixed f (q.marginal e)
          (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx) →
        AEC.General.IsTiedFreeMixed f q qB eB := by
  obtain ⟨θ, hgal⟩ := infra_72_marginal_galois W hW R hR
  refine ⟨θ, ?_⟩
  intro ν μ hν hμ A B f hf q qB eB uIdx cIdx e hlev hθ hmem hidx hq hB _hne hIso hExt hTied
  subst hlev
  have hμν : hμ = hν := proof_irrel hμ hν
  subst hμν
  intro seq ι Z Z0 hlong hιτ hιμ hmove
  obtain ⟨wι, Wfrag, hfrag⟩ := IsIsolatingFragment.of_relativelyIsolated hIso
  exact infra_72_tied_step_at_level W hW f hf q qB eB e Wfrag hfrag hExt hq hB hidx
    seq Z Z0 hmove hlong hιτ hιμ
    (fun ψ hψ hiso hψW hψF =>
      hgal A B f hf q qB eB e Wfrag hfrag seq hTied hq hB hmem hθ ψ hψ hiso hψW hψF)

end
end AEC
