module

public import AEC.Section7.GeneralPackage

/-!
- result: Lemma 6.9 (uniform majority approximations), arbitrary working scheme
- step: long approximation sequences at any bounded query size
- excerpt: aec.tex 2701 "Let |v| ≤ σ and let τ ≥ ℵ_0 be bounded. At sufficiently closed levels there are approximation sequences for p = tp(v/A) at size τ, of every prescribed bounded infinite length κ."
- note: Section 6 is stated for a scheme C; the single-model form is `SingleModelData.exists_approximationSequence` / `infra_78_exists_seq_ge`. Used by `infra_610s_unique` and `infra_610s_tied_at`. The type is hosted at the level of A (aec.tex 2802 "All objects and extensions in a displayed type are at one eligible level"). Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 6.9 for a working scheme.** At the levels of an eligible subclass of `T5`, a bounded
type over a level-`ν` object, hosted at `ν`, has, for every `lam < ν`, an approximation sequence
at a size `τ` with `lam ≤ τ < ν` and length greater than `τ + ℵ₀`. -/
theorem infra_69s_exists_seq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν, ν ∈ T → ∀ (hν : ν ∈ W.eligible) {A : W.Object ν hν} (p : TupleOver K S W hν A),
        p.ν = ν → #p.idx < ν → ∀ lam, lam < ν →
        ∃ seq : ApproximationSequence p,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < ν := by
  sorry

end
end AEC
