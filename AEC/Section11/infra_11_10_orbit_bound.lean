module

public import AEC.Section11.Claim1110Pos
public import AEC.Section6.general_lemma_6_1_scheme

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: AEC/Section11/text.md:182
- step: The parameter-orbit bound of Lemma 6.1, applied to the working scheme, is χ at these arities, a contradiction.
- excerpt: aec.tex 4502 "The parameter-orbit bound of Lemma 6.1, applied to the working scheme, is χ at these arities, a contradiction."; 4490 "Choose a cardinal χ < µ large enough for the orbit bound at arity |f|, for the finite tuple lengths, and for the template labels, with χ^{|f|+ℵ₀} = χ".
- note: restated Dec 8 (interpretation, not a repair): orbits are `D`-diagrams of the working scheme `G_L` over the reserved parameters, at an eligible level of the scheme; `χ` exceeds the template labels plus the arity (Lemma 6.1's `χ > b + σ`). It is Lemma 6.1 for the scheme (`general_lemma_6_1_scheme`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Lemma 6.1 in `G_L`: over at most `χ` reserved parameters the images of `f` in `U` have at
most `χ` diagrams. `Pd` is the scheme's presentation (Definition 5.2(2)); its labels are the
"template labels" of aec.tex 4490. -/
theorem infra_11_10_orbit_bound {S : SystemShape.{u}} {K : AbstractElementaryClass.{u}}
    (W : WorkingScheme K S) (Pd : TermPresentationData W) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) {sc : TreeScale μ}
    (hlab : #(Σ v, Pd.fs.Lab v) + sc.σ < sc.χ) {ι : Type u} (hι : #ι ≤ sc.σ)
    (F : OrbitFamily W hμ sc ι) :
    ∃ reps : Set (ι → Occurrence K S (W.asSystem hμ F.U)), #reps ≤ sc.χ ∧
      ∀ xs, ∃ ys ∈ reps, W.DiagramEq (X := F.U) (Y := F.U) (Sum.elim xs F.param)
        (Sum.elim ys F.param) :=
  general_lemma_6_1_scheme W Pd sc.σ sc.χ _ sc.sigma_inf sc.chi_pow hlab le_rfl μ hμ sc.chi_lt
    F.U hι F.paramCard F.param

end
end AEC
