module

public import AEC.Section6.General615
public import AEC.Section6.infra_610s_ta_move
public import AEC.Section6.infra_610s_ta_good
public import AEC.Section6.infra_610s_ta_answer
public import AEC.Section6.infra_610s_ta_chart

/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme, mixed levels
- step: Lemma 6.4 realizes the majority prescriptions on a well-ordered chart of B
- excerpt: eventual.pdf p. 45 "Use τ = c(σ) and κ = τ⁺. In a well-ordered chart of B prescribe the majority answers on every query of size at most τ. For each single query these are realized by some v_i ∈ A ⊆ B, since fewer than κ indices are exceptional. Thus they have local placements. Lemma 6.4 gives a placement realizing all of them in an order enlargement of B. This is an actual tuple in an extension object".
- note: piece of `infra_610s_tied_at`; Lemma 6.4 is `General.general_64_wellOrdered` with `χ = τ` (aec.tex 2630 "χ > b + σ, χ^σ = χ"). Coherence of the prescriptions is `infra_610s_ta_answer` ("It also proves coherence under restrictions and reindexing of queries"). Not an interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Majority placement at a fixed sequence (Theorem 6.10 proof).** For an approximation
sequence of size `τ` with `σ < τ`, `τ^σ = τ` and the labels below `τ` (Lemma 6.4's
hypotheses), there is a tuple over `B`, hosted at `μ`, whose answer on every query of size at
most `τ` is the majority of the sequence on a move of the query into `A`. -/
theorem infra_610s_ta_place {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible} (hμT : μ ∈ tail.T)
    (hνμ : ν ≤ μ) {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f) (p : TupleOver K S W hν A) (hpν : p.ν = ν)
    (seq : ApproximationSequence p) (hlong : seq.τ + ℵ₀ < #seq.κIndex) (hτν : seq.τ < ν)
    (hστ : max (#p.idx) ℵ₀ < seq.τ) (hpow : seq.τ ^ max (#p.idx) ℵ₀ = seq.τ)
    (hlab : ∀ v, #(tail.fs.Lab v) < seq.τ) :
    ∃ (qB : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx), qB.ν = μ ∧
      ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hμ B)), #ι ≤ seq.τ →
        ∃ Z0 : ι → Occurrence K S (W.asSystem hν A),
          General.infra_78_isMoveMixed f seq Z Z0 ∧
          IsMajorityValue seq Z0 qB.hν qB.host
            (General.infra_612_anchored eB qB.incl qB.val Z) := by
  sorry

end
end AEC
