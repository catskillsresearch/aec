module

public import AEC.Section7.GeneralPackage

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: a long bounded approximation sequence for the restricted large mark inside X
- excerpt: aec.tex 3026 "The retained anchors and bounded diagram homogeneity identify its marginal with the original p by an isomorphism A' ≃ X. Transport gives the required object over X."
- note: piece of `infra_79s_identify`; Lemma 6.9 (aec.tex 2701 "At sufficiently closed levels there are approximation sequences for p = tp(v/A) at size τ, of every prescribed bounded infinite length κ"), used as in aec.tex 2916 "Choose a sufficiently long bounded approximation list (w_i)_{i<τ} for this type inside A, where τ < ν".
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 6.9 for a mixed host.** At closed levels `ν ≤ l` of the tail, a bounded tuple over a
level-`ν` object `X`, hosted at level `l` and restricted along a permitted `ι : X → B`, has
approximation sequences inside `X` of every bounded size `τ ≥ τ0` with length above `τ + ℵ₀`. -/
theorem infra_79s_id_seq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {X : W.Object ν hν} {B : W.Object l hl}
        (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
        (hι : W.permitted (X := X) (Y := B) ι) (q : TupleOver K S W hl B),
        q.ν = l → #q.idx < ν → ∀ τ0, τ0 < ν →
        ∃ seq : ApproximationSequence (q.restrict ι hι),
          τ0 ≤ seq.τ ∧ seq.τ + ℵ₀ < #seq.κIndex := by
  sorry

end
end AEC
