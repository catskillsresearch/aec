module

public import AEC.Section7.infra_78s_st_union
public import AEC.Section7.infra_78s_tied_restrict
public import AEC.Section7.infra_78s_tied_base_mono
public import AEC.Section6.infra_613s_local
public import AEC.Section6.infra_69s_exists_seq

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: eventual freeness of a fixed list along the matrix (local character in the final union)
- excerpt: aec.tex 2983 "In the final union, the tuple (b, d) has length at most λ < ρ^+. Local character makes its type free from some X_j. Its restrictions at every later successor are then free from their preceding base"
- note: piece of `infra_78s_stage`; general-scheme counterpart of `infra_78_matrix_eventually_free` (IsolatedStage.lean): Proposition 6.13 (`infra_613s_local`) on the whole ρ⁺-chain, then base monotonicity and restriction. The level κ is drawn from an eligible subclass (local character and Lemma 6.9 at κ). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Eventual freeness along the matrix.** A list `v` of length `≤ λ` in `Y_j`, joined with the
mark and moved to `Y_k`, is tied free over `X_i → X_k` for all `j* ≤ i ≤ k` (some `j*`). -/
theorem infra_78s_st_free {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ (μ κ ρ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible), κ ∈ T →
        ℵ₀ ≤ μ → μ < ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (seq : ApproximationSequence p)
          (M : General.Matrix78 W hμ hκ X p seq ρ), #p.idx < μ →
        ∀ (j : (Order.succ ρ).ord.ToType) {I : Type u}
          (v : I → Occurrence K S (W.asSystem hκ (M.Ys j))), #I ≤ μ →
        ∃ jstar : (Order.succ ρ).ord.ToType, ∀ (i k : (Order.succ ρ).ord.ToType) (hji : j ≤ i),
          jstar ≤ i → ∀ hik : i ≤ k,
          General.IsTiedFree (M.stX i k hik)
            ((asTuple (M.j k) (M.j_arrow k)
              ((M.stY j k (hji.trans hik)).mapOcc ∘ seqJoint (M.b j) v)).restrict
              (M.stX i k hik) (M.stX_arrow i k hik))
            (asTuple (M.j k) (M.j_arrow k)
              ((M.stY j k (hji.trans hik)).mapOcc ∘ seqJoint (M.b j) v))
            (Equiv.refl _) := by
  sorry

end
end AEC
