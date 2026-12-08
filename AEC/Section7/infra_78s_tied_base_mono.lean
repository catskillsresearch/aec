module

public import AEC.Section7.GeneralPackage

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: base monotonicity of tied freeness ("Its restrictions at every later successor are then free from their preceding base")
- excerpt: aec.tex 2983 "Local character makes its type free from some X_j. Its restrictions at every later successor are then free from their preceding base"
- note: piece of `infra_78s_st_free`; general-scheme port of `infra_78_tiedFree_base_mono` (TiedLocalCharacter.lean), with Lemma 6.9 at the level as the hypothesis `Hseq` (the shape of `infra_612s_exists_seq_ge`). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Base monotonicity of tied freeness (any scheme).** With Lemma 6.9 at the level, if `q` over
`B` is tied free along `X → A → B` from its restriction to `X`, then it is tied free along `A → B`
from its restriction to `A`. -/
theorem infra_78s_tied_base_mono {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (Hseq : ∀ {A : W.Object μ hμ} (q : TupleOver K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    {X A B : W.Object μ hμ}
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (hg : W.permitted (X := X) (Y := A) g)
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : TupleOver K S W hμ B) (hνμ : q.ν = μ) (hidx : #q.idx < μ)
    (h : General.IsTiedFree (SystemArrow.comp g f)
      (q.restrict (SystemArrow.comp g f) (W.comp g f hg hf)) q (Equiv.refl _)) :
    General.IsTiedFree f (q.restrict f hf) q (Equiv.refl _) := by
  sorry

end
end AEC
