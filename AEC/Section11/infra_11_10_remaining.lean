module

public import AEC.Section11.infra_11_10_zero
public import AEC.Section11.infra_11_10_separating
public import AEC.Section11.infra_11_10_tree
public import AEC.Section11.infra_11_10_orbit_bound
public import AEC.Section11.infra_11_10_strong_part
public import AEC.Section11.infra_11_10_tbc_rich

/-!
# Hole tip `infra_11_10_remaining`

Claim 11.10, assembled. Zero axes is `infra_11_10_zero`. At a positive number of axes the claim
is proved in the working scheme `G_L` of Proposition 11.7 (`GLSchemeBase`, aec.tex 4482 "Refine
the levels using Proposition 11.7"): different types are separated by a bounded tuple `f`
(`infra_11_10_separating`, Theorem 6.6 in `G_L`). A tree of extensions then puts `2^ε` images of
`f` into different diagrams over at most `χ` reserved parameters (`infra_11_10_tree`). Lemma 6.1
for the scheme allows only `χ` diagrams (`infra_11_10_orbit_bound`), a contradiction
(`orbitFamily_overflow`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_10_assemble`.

**Restated Dec 8 (interpretation, not a repair).** The positive-axis case is stated for the
scheme `G_L` of Proposition 11.7 (`GLSchemeBase`: `GLSchemeData` without Claim 11.10 itself),
at the levels of an eligible subclass of its levels (aec.tex 4466 "at all sufficiently closed
uniform levels µ"), with the first assertion of Theorem 11.9 for the present shape as hypothesis
(4553 "a fixed shape L whose first assertion has now been established"; 4500 "The first assertion
for the present shape extends these maps"). Zero axes are the base change of Proposition 10.7 at
its levels. -/
theorem infra_11_10_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    (∃ T : Set Cardinal.{u}, EligibleSubclass {μ : Cardinal.{u} | μ.IsStrongLimit} T ∧
      ∀ μ ∈ T, GLCategoricalAt D n L μ → n = 0 → FreshUniqueness K D (n := n) (L := L) μ) ∧
    ∀ (S : SystemShape.{u}) (W : WorkingScheme K S), IsWorkingPackage W →
      (∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) →
      ∀ Gb : GLSchemeBase W D n L, n ≠ 0 →
      ∃ T : Set Cardinal.{u}, EligibleSubclass W.eligible T ∧
        ∀ μ ∈ T, GLCategoricalAt D n L μ → ClassifyExtend D n L μ →
          ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ →
          FreshUniqueness K D (n := n) (L := L) μ := by
  refine ⟨infra_11_10_zero K D hD hD0 hls0 hL, fun S W hpack hT5 Gb hn => ?_⟩
  classical
  obtain ⟨Pd⟩ := hpack.presentations.exists_data
  obtain ⟨T1, hT1, hsep⟩ := infra_11_10_separating K W hpack D hD hL hT5 Gb
  obtain ⟨μ0, hμ0⟩ := infra_11_10_tbc_rich K D hD hD0 hls0 hL
  have hT2 := hT1.tail (max (max (Order.succ ℵ₀) (Order.succ #(Σ v, Pd.fs.Lab v))) μ0)
  refine ⟨_, (infra_11_10_strong_part hT2).trans hT2, ?_⟩
  rintro μ ⟨⟨hμT1, hμlo'⟩, hSL⟩ hcat hext hamal0
  have hμlo := (le_max_left _ _).trans hμlo'
  have hμ : μ ∈ W.eligible := hT1.1 hμT1
  have hμω : ℵ₀ < μ := Order.succ_le_iff.mp ((le_max_left _ _).trans hμlo)
  have hlabμ : #(Σ v, Pd.fs.Lab v) < μ := Order.succ_le_iff.mp ((le_max_right _ _).trans hμlo)
  obtain ⟨τ0, hτ0, hsepμ⟩ := hsep μ hμT1 hμ
  intro X Y0 Y1 PX P0 P1 hX hY0 hY1 f0 f1 hf0 hf1 k labs hlabs b0 b1 hfr0 hfr1
  by_contra hsame
  -- the systems are objects of `G_L` (aec.tex 4332), the arrows are scheme arrows (4338)
  obtain ⟨Xw, hGX, hPX⟩ := Gb.realize μ hμ X PX hX
  subst hGX
  obtain rfl := eq_of_heq hPX
  obtain ⟨Y0w, hGY0, hPY0⟩ := Gb.realize μ hμ Y0 P0 hY0
  subst hGY0
  obtain rfl := eq_of_heq hPY0
  obtain ⟨Y1w, hGY1, hPY1⟩ := Gb.realize μ hμ Y1 P1 hY1
  subst hGY1
  obtain rfl := eq_of_heq hPY1
  obtain ⟨sf0, hag0⟩ := Gb.arrow_exists μ μ hμ hμ Xw Y0w (f0.toPointedSystemMap hf0)
  obtain ⟨sf1, hag1⟩ := Gb.arrow_exists μ μ hμ hμ Xw Y1w (f1.toPointedSystemMap hf1)
  have hpf0 := (Gb.permitted_iff μ μ hμ hμ Xw Y0w sf0).2 ⟨_, hag0⟩
  have hpf1 := (Gb.permitted_iff μ μ hμ hμ Xw Y1w sf1).2 ⟨_, hag1⟩
  -- bounded testing (aec.tex 4488)
  obtain ⟨β, g, hβ, hdiff⟩ :=
    hsepμ Xw Y0w Y1w sf0 hpf0 sf1 hpf1 f0 f1 hf0 hf1 hag0 hag1 k labs hlabs b0 b1 hsame
  -- the scale of the tree (aec.tex 4490)
  have hσμ : max #β ℵ₀ < μ := max_lt (hβ.trans_lt hτ0) hμω
  obtain ⟨sc, hscσ, hscχ⟩ :=
    exists_treeScale_of_strongLimit hSL (max #β ℵ₀) (le_max_right _ _) hσμ
      (#(Σ v, Pd.fs.Lab v) + max #β ℵ₀) (add_lt_of_lt hμω.le hlabμ hσμ)
  have hβσ : #β ≤ sc.σ := by rw [hscσ]; exact le_max_left _ _
  have hlab : #(Σ v, Pd.fs.Lab v) + sc.σ < sc.χ := by rw [hscσ]; exact hscχ
  -- the tree (aec.tex 4494-4502) against the orbit bound of Lemma 6.1 (4502)
  obtain ⟨F, hcard, hsepF⟩ :=
    infra_11_10_tree K W hpack D hD hls0 hL hn Gb hμ hSL hext hamal0
      (hμ0 μ ((le_max_right _ _).trans hμlo') (W.eligible_infinite μ hμ) hcat) Xw Y0w Y1w sf0 hpf0 sf1 hpf1 f0 f1
      hf0 hf1 hag0 hag1 labs hlabs b0 b1 hfr0 hfr1 g hdiff sc hβσ
  exact orbitFamily_overflow F hcard hsepF (infra_11_10_orbit_bound W Pd hμ hlab hβσ F)

end
end AEC
