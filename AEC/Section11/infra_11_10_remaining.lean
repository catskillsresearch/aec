module

public import AEC.Section11.infra_11_10_zero
public import AEC.Section11.infra_11_10_separating
public import AEC.Section11.infra_11_10_tree
public import AEC.Section11.infra_11_10_orbit_bound
public import AEC.Section11.infra_11_10_orbit_equiv

/-!
# Hole tip `infra_11_10_remaining`

Claim 11.10, assembled. Zero axes is `infra_11_10_zero`. At a positive number of axes, different
types are separated by a finite tuple (`infra_11_10_separating`). A tree of extensions then puts
`2^ε` images of that tuple into different orbits over at most `χ` parameters
(`infra_11_10_tree`). Lemma 6.1 inside `G_L` allows only `χ` orbits (`infra_11_10_orbit_bound`),
once orbits are symmetric and transitive (`infra_11_10_orbit_equiv`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_10_assemble`. The levels form a class `T` of
sufficiently closed levels containing strong limits cofinally (aec.tex 4466 "at all sufficiently
closed uniform levels µ"); at zero axes they are the levels of Proposition 10.7. The level is a
strong limit, which is the closure the tree uses: below `μ` there is `χ` with
`χ ^ (|f| + ℵ₀) = χ` and `2^χ < μ`. -/
theorem infra_11_10_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, (∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T ∧ μ.IsStrongLimit) ∧
      ∀ μ ∈ T, μ.IsStrongLimit → GLCategoricalAt D n L μ →
        FreshUniqueness K D (n := n) (L := L) μ := by
  obtain ⟨T0, hT0, hZero⟩ := infra_11_10_zero K D hD hD0 hls0 hL
  refine ⟨{μ | μ ∈ T0 ∧ Order.succ ℵ₀ ≤ μ}, fun κ => ?_, ?_⟩
  · obtain ⟨μ, hκμ, hμT, hSL⟩ := hT0 (max κ (Order.succ ℵ₀))
    exact ⟨μ, (le_max_left _ _).trans hκμ, ⟨hμT, (le_max_right _ _).trans hκμ⟩, hSL⟩
  rintro μ ⟨hμT, hμ0⟩ hSL hcat
  by_cases hn : n = 0
  · exact hZero μ hμT hSL hcat hn
  · intro X Y0 Y1 PX P0 P1 hX hY0 hY1 f0 f1 hf0 hf1 k labs hlabs b0 b1 hfr0 hfr1
    by_cases hsame : SamePointedGeometricType D μ P0 P1 f0 f1 labs b0 b1
    · exact hsame
    · have hμω : ℵ₀ < μ := lt_of_lt_of_le (Order.lt_succ ℵ₀) hμ0
      obtain ⟨t, hdiff⟩ :=
        infra_11_10_separating K D hD hL hn hμ0 hSL hcat X Y0 Y1 PX P0 P1
          hX hY0 hY1 f0 f1 hf0 hf1 labs hlabs b0 b1 hfr0 hfr1 hsame
      obtain ⟨sc, hsc⟩ := exists_treeScale_of_strongLimit hSL hμω t.len
      obtain ⟨F, hcard, hsep⟩ :=
        infra_11_10_tree K D hD hL hn hμ0 hSL hcat X Y0 Y1 PX P0 P1
          hX hY0 hY1 f0 f1 hf0 hf1 labs hlabs b0 b1 hfr0 hfr1 t hdiff sc hsc
      obtain ⟨reps, hreps, hcover⟩ := infra_11_10_orbit_bound K D hD hL hSL hcat F
      have hequiv :=
        infra_11_10_orbit_equiv K D hD hL F.U F.PU F.param sc.arity F.label
      exact False.elim
        (orbitFamily_overflow F hcard hsep ⟨reps, hreps, hcover⟩ hequiv)

end
end AEC
