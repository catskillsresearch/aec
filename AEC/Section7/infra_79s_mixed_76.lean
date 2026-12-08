module

public import AEC.Section7.infra_79s_m76_fragment
public import AEC.Section7.infra_79s_m76_free_lift
public import AEC.Section7.infra_79s_m76_marginal
public import AEC.Section7.infra_79s_m76_approx
public import AEC.Section7.infra_79s_m76_restrict

/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- source: aec.tex:3177 ("Lemma 7.6. Suppose A ≤ B are objects at eligible levels ν ≤ µ, |u, c| < ν, and the actual type q_B = tp(u, c/B) is the free lift of q_A = tp(u, c/A). If q_B is isolated relative to u, then q_A is isolated relative to u. Here ν is sufficiently closed for the uniform bounds at |u, c| + ℵ₀.")
- step: Downward transfer gives isolation of tp(b, d/A') relative to b. (aec.tex 3024, proof of Theorem 7.9)
- note: proof (aec.tex 2910): "By Proposition 7.3, choose a large-base isolating fragment W ⊆ B
  with |W| ≤ h(|u, c| + ℵ₀) < ν." General-scheme, mixed-level version of
  `infra_78_tied_descent_mixed` (single-model). `general_lemma_7_6` is the same-level,
  pushed-fragment form.
- excerpt: If q_B is isolated relative to u, then q_A is isolated relative to u. Here ν is sufficiently closed for the uniform bounds at |u, c| + ℵ₀.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 7.6, mixed levels (arbitrary scheme).** For `A ≤ B` at sufficiently closed levels
`ν ≤ λ`, a bounded `q_A` over `A` and its tied-free lift `q_B` over `B`: if `q_B` is isolated
relative to `u`, so is `q_A`. -/
theorem infra_79s_mixed_76 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        (qA : TupleOver K S W hν A) (qB : TupleOver K S W hl B)
        (e : qA.idx ≃ qB.idx) {uIdx cIdx : Type u} (eA : qA.idx ≃ uIdx ⊕ cIdx),
        qA.ν = ν → qB.ν = l → #qA.idx < ν →
        SameGaloisType qA (qB.restrict f hf) e (Equiv.refl qB.idx) →
        General.IsTiedFreeMixed f qA qB e →
        IsRelativelyIsolated qB (e.symm.trans eA) →
        IsRelativelyIsolated qA eA := by
  sorry

end
end AEC
