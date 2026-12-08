module

public import AEC.Section14.infra_14_2_su_union
public import AEC.Section1.LoewenheimSkolem

/-!
# Hole tip `infra_14_2_su_ls_closure` (Lemma 14.2, the countable closure process)

aec.tex 5302–5312 (Lemma 14.2, proof): "We construct the desired subsystems by a countable
closure process, on both sides and at all the finitely many vertices. ... At each finite stage
choose, by the Löwenheim–Skolem axiom, strong submodels of the ambient vertices containing all
requests so far. Their sizes are at most χ ... At the next stage make the following further
requests. ... Also retain all previous requests and chosen models. These operations make at most
χ requests at each stage. ... Take the unions of the chosen models through the countable
process."

Abstract form: finitely many ambient models `M j` (both sides, all vertices), a seed of at most
`χ` requests, and a request rule `R` making finitely many further requests from each chosen
element (inclusions, `h_t` and its inverse, finite supports). The result is a strong submodel
`U j ≤_K M j` at every index, of size at most `χ`, containing the seed and closed under `R`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_2_su_ls_closure (K : AbstractElementaryClass.{u}) {ι : Type} [Finite ι]
    (M : ι → Model K.τ) (hM : ∀ j, K.Mem (M j)) (χ : Cardinal.{u}) (hχ : aleph0 ≤ χ)
    (hls : ls K ≤ χ)
    (R : (Σ j, (M j).carrier) → Set (Σ j, (M j).carrier)) (hR : ∀ x, (R x).Finite)
    (seed : Set (Σ j, (M j).carrier)) (hseed : #seed ≤ χ) :
    ∃ (U : ι → Model K.τ) (i : ∀ j, Language.Embedding K.τ (U j).carrier (M j).carrier),
      (∀ j, K.Mem (U j)) ∧ (∀ j, K.Strong (i j)) ∧
      (∀ x ∈ seed, ∃ y, i x.1 y = x.2) ∧
      (∀ j y, ∀ x ∈ R ⟨j, i j y⟩, ∃ y', i x.1 y' = x.2) ∧
      ∀ j, Model.card (U j) ≤ χ := by
  sorry

end
end AEC
