module

public import AEC.Section7.infra_72_fragment_diagram_scheme
public import AEC.Section7.infra_72_move_iso_scheme

/-!
At one level the move isomorphism agrees with the given arrow on the isolating fragment and on
the approximation family. One sequence-move is then the anchored joint once the marginals match
along that isomorphism.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_72_tied_step_at_level {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : TupleOver K S W hμ A) (qB : TupleOver K S W hμ B)
    (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    {wι : Type u} (Wfrag : wι → Occurrence K S (W.asSystem hμ A))
    (hfrag : IsIsolatingFragment q e Wfrag)
    (hExt : SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx))
    (hq : q.ν = μ) (hB : qB.ν = μ) (hidx : #q.idx < μ)
    (seq : ApproximationSequence q)
    {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z0 : ι → Occurrence K S (W.asSystem hμ A))
    (hmove : General.infra_78_isMoveMixed f seq Z Z0)
    (hlong : seq.τ + ℵ₀ < #seq.κIndex) (hιτ : #ι ≤ seq.τ) (hι : #ι < μ)
    (hMarg : ∀ (ψ : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
      (hψ : W.permitted (X := A) (Y := B) ψ),
      W.IsStructIso (X := A) (Y := B) ψ →
      (∀ w, ψ.mapOcc (Wfrag w) = f.mapOcc (Wfrag w)) →
      (∀ i j, ψ.mapOcc (seq.family i j) = f.mapOcc (seq.family i j)) →
      SameGaloisType (q.marginal e)
        ((qB.restrict ψ hψ).marginal (eB.symm.trans e))
        (Equiv.refl uIdx) (Equiv.refl uIdx)) :
    W.DiagramEq (X := q.host) (Y := qB.host)
      (typeJoint (p := q) Z0)
      (General.infra_612_anchored eB qB.incl qB.val Z) := by
  let xs : wι ⊕ (seq.κIndex × q.idx) → Occurrence K S (W.asSystem hμ A) :=
    Sum.elim Wfrag (fun p => seq.family p.1 p.2)
  have hxs : #(wι ⊕ (seq.κIndex × q.idx)) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hfrag.1 seq.concat_bounded
  obtain ⟨Z', ψ, hiso, hagree, hZ⟩ := infra_72_move_iso_scheme W hW f hf xs Z hxs hι
  have hψW : ∀ w, ψ.mapOcc (Wfrag w) = f.mapOcc (Wfrag w) :=
    fun w => hagree (Sum.inl w)
  have hψF : ∀ i j, ψ.mapOcc (seq.family i j) = f.mapOcc (seq.family i j) :=
    fun i j => hagree (Sum.inr (i, j))
  have hψ : W.permitted (X := A) (Y := B) ψ := W.structural_iso A B ψ hiso
  exact infra_72_tied_step_of_marginal W hW f hf ψ hψ q qB eB e Wfrag hfrag hExt
    hq hB hidx le_rfl hψW seq hψF Z Z' hZ Z0 hmove hlong hιτ hι
    (hMarg ψ hψ hiso hψW hψF)

end
end AEC
