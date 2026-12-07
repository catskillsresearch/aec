module

public import AEC.Section7.infra_72_fragment_diagram_scheme
public import AEC.Section6.ApproximationSequence

/-!
The marginal is the subtuple of coordinates in the first summand, so an approximation sequence
of the tuple restricts to one for the marginal. An arrow that agrees with `f` on the original
family therefore agrees on the marginal family, and tied freeness makes the two marginals answer
every small parameter list by the same diagram.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Restrict an approximation sequence to the marginal coordinates. -/
noncomputable def infra_72_marginal_sequence {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν : Cardinal.{u}} {hν : ν ∈ W.eligible}
    {A : W.Object ν hν} (q : TupleOver K S W hν A)
    {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    (seq : ApproximationSequence q) :
    ApproximationSequence (q.marginal e) := by
  let ρ : uIdx → q.idx := fun k => e.symm (Sum.inl k)
  have hρ : Function.Injective ρ := fun a b h =>
    Sum.inl.inj (e.symm.injective h)
  have hprod : Function.Injective (fun p : seq.κIndex × uIdx => (p.1, ρ p.2)) := by
    intro p₁ p₂ h
    obtain ⟨hi, hk⟩ := Prod.mk.inj h
    exact Prod.ext hi (hρ hk)
  refine ⟨seq.τ, seq.κIndex, fun i k => seq.family i (ρ k), ?_, ?_⟩
  · exact (Cardinal.mk_le_of_injective hprod).trans_lt seq.concat_bounded
  · intro β Z hβ
    exact seq.subtuple_uniform ρ hρ Z hβ

/-- Tied freeness and agreement on the tuple's approximation family make the two marginals
answer every parameter list of size at most that family's query bound by the same diagram. -/
theorem infra_72_marginal_tests_agree {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (ψ : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hψ : W.permitted (X := A) (Y := B) ψ)
    (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B)
    (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    (hTied : General.IsTiedFreeMixed f (q.marginal e)
      (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx))
    (seq : ApproximationSequence q)
    (hfamily : ∀ i j, ψ.mapOcc (seq.family i j) = f.mapOcc (seq.family i j))
    (hidx : #q.idx < ν) (hνμ : ν ≤ μ) (hlong : seq.τ + ℵ₀ < #seq.κIndex)
    {β : Type u} (Y : β → Occurrence K S (W.asSystem hν A))
    (hβτ : #β ≤ seq.τ) (hβν : #β < ν) :
    let e' : qB.idx ≃ uIdx ⊕ cIdx := eB.symm.trans e
    let qu' := (qB.restrict ψ hψ).marginal e'
    W.DiagramEq (X := (q.marginal e).host) (Y := qu'.host)
      (alignJoint (Equiv.refl uIdx) (typeJoint (p := q.marginal e) Y))
      (alignJoint (Equiv.refl uIdx) (typeJoint (p := qu') Y)) := by
  intro e' qu'
  let seqM : ApproximationSequence (q.marginal e) := infra_72_marginal_sequence q e seq
  have hfam : ∀ i j, ψ.mapOcc (seqM.family i j) = f.mapOcc (seqM.family i j) :=
    fun i j => hfamily i (e.symm (Sum.inl j))
  have hu : #uIdx ≤ #q.idx :=
    Cardinal.mk_le_of_injective (f := fun k : uIdx => e.symm (Sum.inl k))
      (fun a b h => Sum.inl.inj (e.symm.injective h))
  have huν : #uIdx < ν := hu.trans_lt hidx
  have hsum : #(uIdx ⊕ β) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hν) huν hβν
  have hlongM : seqM.τ + ℵ₀ < #seqM.κIndex := hlong
  exact infra_72_marginal_test_agrees f ψ hψ q qB eB e hTied seqM hfam Y
    hlongM hβτ hβν hsum (hsum.trans_le hνμ)

end
end AEC
