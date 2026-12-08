module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme, mixed levels
- step: a placement over `B` answering, on a move of every query it covers, as the majority of a long approximation sequence for `p`
- excerpt: aec.tex 2710 "There is a specified actual type p_B over B, called its free lift, extending p. At every desired query size whose approximation and testing costs are bounded at the originating level, it is computed by transporting sufficiently long approximations in A ... in a mixed-level use the costs must remain below the level of A." With Lemma 6.9 (aec.tex 2701 "At sufficiently closed levels there are approximation sequences for p = tp(v/A) at size τ, of every prescribed bounded infinite length κ").
- note: piece of `infra_610s_exist`; single-model source `infra_78_tied_at_mixed` (Lemma 6.9 sequences and the Proposition 4.9 chart placement). Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Majority placement (any scheme, mixed levels).** At sufficiently closed levels `ν ≤ μ`, for
a bounded type `p` over a level-`ν` object `A` hosted at `ν`, an arrow `f : A → B` to level `μ`
and any `lam < ν`: an approximation sequence for `p` at a size `τ` with `lam ≤ τ < ν`, longer
than `τ + ℵ₀`, and a tuple `qB` over `B` hosted at `μ` whose answer on every query `Z` of size at
most `τ` from `B` is the majority value of the sequence on a move of `Z` into `A`. -/
theorem infra_610s_tied_at {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
      ∀ {A : W.Object ν hν} {B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f) (p : TupleOver K S W hν A),
        p.ν = ν → #p.idx < ν → ∀ lam, lam < ν →
        ∃ (seq : ApproximationSequence p) (qB : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx),
          qB.ν = μ ∧ lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < ν ∧
          ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hμ B)), #ι ≤ seq.τ →
            ∃ Z0 : ι → Occurrence K S (W.asSystem hν A),
              General.infra_78_isMoveMixed f seq Z Z0 ∧
              IsMajorityValue seq Z0 qB.hν qB.host
                (General.infra_612_anchored eB qB.incl qB.val Z) := by
  sorry

end
end AEC
