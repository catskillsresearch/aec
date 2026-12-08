module

public import AEC.Section7.GeneralPackage
public import AEC.Section6.infra_610s_ta_move
public import AEC.Section7.infra_72_moves_agree_scheme

/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: majority evaluation of a query from B against a tied-free lift
- excerpt: aec.tex 2920 "In either free coupling, symmetry identifies the joint diagram with w by the majority evaluation of tp(w/A) against the candidate tuple. Thus all but the prescribed bounded number of i < τ give the diagram of that candidate with w."
- note: piece of `infra_79s_m76_marginal` and `infra_79s_m76_approx`; scheme form of the single-model `infra_78_tied_majority_mixed`. The query `Y` of `B` is the tuple over `B` hosted at `B` itself; its type over `A` is its restriction along `f`. Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Majority evaluation (Lemma 7.6 proof, any scheme).** For a tied-free lift `qB` of `qA` along
`f`, a bounded query `Y` from `B` and an approximation sequence `S` of `tp(Y/A)` inside `A`, all but
a bounded set of members `S.family k` answer `qA` as `Y` answers `qB`. -/
theorem infra_79s_m76_majority {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {ν l : Cardinal.{u}} {hν : ν ∈ W.eligible} {hl : l ∈ W.eligible} (hνl : ν ≤ l)
    {A : W.Object ν hν} {B : W.Object l hl}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
    (hf : W.permitted (X := A) (Y := B) f)
    (qA : TupleOver K S W hν A) (qB : TupleOver K S W hl B) (e : qA.idx ≃ qB.idx)
    (hT : General.IsTiedFreeMixed f qA qB e)
    (seq : ApproximationSequence qA) (hlong : seq.τ + ℵ₀ < #seq.κIndex)
    {β : Type u} (Y : β → Occurrence K S (W.asSystem hl B)) (hβτ : #β ≤ seq.τ) (hβν : #β < ν)
    (Sq : ApproximationSequence ((⟨l, hl, B, SystemArrow.refl _,
      W.structural_iso B B (SystemArrow.refl _) (W.isStructIso_refl B), β, Y⟩ :
        TupleOver K S W hl B).restrict f hf))
    (hS : #(seq.κIndex × qA.idx) ≤ Sq.τ) :
    ∃ E : Set Sq.κIndex, #E ≤ #(seq.κIndex × qA.idx) + ℵ₀ ∧
      ∀ k, k ∉ E →
        W.DiagramEq (X := qA.host) (Y := qB.host)
          (typeJoint (p := qA) (Sq.family k))
          (General.infra_612_anchored e qB.incl qB.val Y) := by
  sorry

end
end AEC
