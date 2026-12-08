module

public import AEC.Section7.BlockRestriction
public import AEC.Section7.infra_72_testing_tail

/-!
- result: Proposition 7.3 (isolation dichotomy), arbitrary working scheme
- step: a block-moved test has the same answer
- excerpt: aec.tex 2872 "Move every position of the test lying in J into the initial χ^+ part of J,
  preserving the order and equality pattern of the test ... Leave the positions outside J unchanged. No
  position of either candidate separates the interior of J, so the move preserves the natural diagram with
  either candidate."
- note: piece of `infra_73s_br_core`; port of `infra_73_moved_answer` / `infra_73_moved_pattern`
  (BlockRestriction.lean): the order-pattern step is `General.NaturalPresentation.natDiag_pattern`
  (Definition 5.2(3) "they depend only on labels and the order and equality pattern of all positions used")
  in the placement order J', in place of `SameNaturalDiagram`. Not an interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

set_option maxHeartbeats 1600000 in
/-- **Prop 7.3, block restriction: q answers a test and its block-moved copy alike (any scheme).** -/
theorem infra_73s_br_moved {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {R : Set Cardinal.{u}} (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {Bk M : Type u} [LinearOrder Bk] [LinearOrder M] [Nonempty (Bk ×ₗ M)]
    [Fact (IsPadded (Bk ×ₗ M))] (hI : #(Bk ×ₗ M) = μ) {A : W.Object μ hμ}
    (ψ : SystemArrow K S (W.asSystem hμ (tail.N.pres hμ (Bk ×ₗ M) hI)) (W.asSystem hμ A))
    (q : TupleOver K S W hμ A)
    {J' : Type u} [LinearOrder J'] [Nonempty J'] [Fact (IsPadded J')] (hJ' : #J' = μ)
    (slot : Bk ×ₗ M ↪o J')
    (z : q.idx → SupportTerm (General.SigLab tail.fs) (General.sigArity tail.fs) J')
    {χ : Cardinal.{u}}
    (hz : ∀ {β : Type u} (_ : #β ≤ χ)
      (p : β → Occurrence K S (W.asSystem hμ (tail.N.pres hμ (Bk ×ₗ M) hI))),
      W.DiagramEq (X := q.host) (Y := tail.N.pres hμ J' hJ')
        (Sum.elim q.val (fun b => General.occMap (SystemArrow.comp ψ q.incl) (p b)))
        (Sum.elim (fun a => tail.N.occ hμ J' hJ' (z a))
          (fun b => (tail.N.atLevel hμ).pushOcc slot hI hJ' (p b))))
    (b : Bk) (hclean : ∀ a k, ¬ Infra73MeetsBlock slot ((z a).pos k) b)
    (mv : Bk ×ₗ M → Bk ×ₗ M) (T : Set (Bk ×ₗ M)) (hmono : StrictMonoOn mv T)
    (hout : ∀ x ∈ T, (ofLex x).1 ≠ b → mv x = x)
    (hin : ∀ x ∈ T, (ofLex x).1 = b → (ofLex (mv x)).1 = b)
    {β : Type u} (hβ : #β ≤ χ) (hlen : #(q.idx ⊕ β) < μ)
    (s : β → SupportTerm (General.SigLab tail.fs) (General.sigArity tail.fs) (Bk ×ₗ M))
    (hs : ∀ j k, (s j).pos k ∈ T) :
    W.DiagramEq (X := q.host) (Y := q.host)
      (typeJoint (p := q) (fun j => General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI (s j))))
      (typeJoint (p := q) (fun j => General.occMap ψ (tail.N.occ hμ (Bk ×ₗ M) hI
        (infra_73_moveTerm mv T hmono (s j) (hs j))))) := by
  sorry

end
end AEC
