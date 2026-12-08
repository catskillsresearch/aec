module

public import AEC.Section7.infra_78s_matrix
public import AEC.Section7.MixedDescent
public import AEC.Section7.IsolatedStage

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: one fixed list on a stationary set (stationarity of cf > λ stages, continuity of S_i, Fodor, ρ^λ = ρ)
- excerpt: aec.tex 2977-2981 "Suppose not, and choose a failing list d_i at every stage with cf(i) > λ. The set of these stages is stationary in the regular cardinal ρ^+. ... Because S_i is continuous and |d_i| ≤ λ < cf(i), there is j(i) < i with d_i ⊆ S_{j(i)}. Fodor's pressing-down argument [Fod56] makes j(i) constant on a stationary subset. ... There are at most ρ^λ = ρ possible lists in the resulting fixed S_j. Partitioning the stationary subset into these ρ possibilities retains a stationary piece"
- note: piece of `infra_78s_stage`; reuses the order-theoretic `infra_78_stationary_high_cof`, `infra_78_stationary_fixed_list` (MixedDescent.lean). Interpretation: a list is counted up to reindexing by its length, a cardinal ≤ λ (the paper's "at most ρ^λ possible lists"). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **One fixed list on a stationary set.** If at every stage of cofinality `> λ` some list of
length `≤ λ` from `S_i` has property `P`, then for one stage `j` and one list `w` in `Y_j` (indexed
by a cardinal `c ≤ λ`), stationarily many stages `i ≥ j` have `P` for `w` moved to `Y_i`, up to
reindexing. -/
theorem infra_78s_st_fodor {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ κ ρ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible}
    {X : W.Object μ hμ} {p : TupleOver K S W hμ X} {seq : ApproximationSequence p}
    (M : General.Matrix78 W hμ hκ X p seq ρ) (hμ0 : ℵ₀ ≤ μ) (hμρ : μ < ρ) (hpow : ρ ^ μ = ρ)
    (P : ∀ i (J : Type u), (J → Occurrence K S (W.asSystem hκ (M.Ys i))) → Prop)
    (hP : ∀ i, μ < General.stageCof78 i →
      ∃ (J : Type u) (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ μ ∧
        (∀ a, d a ∈ M.Sb i) ∧ P i J d) :
    ∃ (j : (Order.succ ρ).ord.ToType) (c : Cardinal.{u})
      (w : c.ord.ToType → Occurrence K S (W.asSystem hκ (M.Ys j))), c ≤ μ ∧
      IsStationary {i | ∃ hji : j ≤ i, μ < General.stageCof78 i ∧
        ∃ (J : Type u) (e : J ≃ c.ord.ToType), P i J ((M.stY j i hji).mapOcc ∘ w ∘ e)} := by
  sorry

end
end AEC
