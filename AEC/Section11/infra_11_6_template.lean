module

public import AEC.Section11.Proposition116Clauses

/-!
- result: Proposition 11.6 (Tiled presentations)
- source: aec.tex 4388-4422
- step: the fixed pointed template.
- excerpt: 4388 'The order template E gives a presentation in G_L as follows. Choose a fixed initial order carrying the whole enumeration of M_0.'; 4406 'using the literal embeddings supplied by Theorem 2.6 ... The initial order was chosen to contain the supports of the fixed enumeration of M_0.'
- note: pre-decomposition of `proposition_11_6` (Dec 8); interpretation of the statement in `Proposition116Clauses.lean`, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The order template of Theorem 2.6 with a fixed initial order carrying a pointed copy of `M₀`.
At the sufficiently closed level `λ₀` the model `E(J₀)` of the initial order `J₀` of size `λ₀` is
isomorphic to `M₀` (categoricity at `λ₀`), which gives the pointed copy with its diagram `Δ`. -/
theorem infra_11_6_template (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    Nonempty (PointedOrderTemplate D) := by
  haveI : ArbitrarilyLarge K := arbitrarilyLarge_of_categoricalUnbounded K
  obtain ⟨E, hmem, -⟩ := theorem_2_6 K
  let P := singleModelData_of_categorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have hinf : ℵ₀ ≤ D.lam0 := P.aleph0_le hμ
  have hls : ls K < D.lam0 := P.ls_lt hμ
  let J : Type u := lvlOrder D.lam0
  have hJ : #J = D.lam0 := mk_lvlOrder hinf
  have hcard : Model.card (E.obj J) = D.lam0 := by
    apply le_antisymm
    · calc Model.card (E.obj J) ≤ #J + E.ell := E.card_upper
        _ = D.lam0 := by rw [hJ, E.ell_eq]; exact Cardinal.add_eq_left hinf hls.le
    · calc D.lam0 = #J := hJ.symm
        _ ≤ Model.card (E.obj J) := E.card_lower (I := J)
  obtain ⟨iso⟩ := hD0.categorical.unique_model D.M0 (E.obj J) D.inM0 (hmem J) D.card_eq hcard
  have hs : K.Strong iso.toEmbedding := strong_of_equiv K iso D.inM0
  refine ⟨⟨E, J, inferInstance, inferInstance, iso.toEmbedding, hs, ?_⟩⟩
  have h := D.Delta_strong D.M0 (E.obj J) (Language.Embedding.refl K.τ D.M0.carrier)
    iso.toEmbedding D.inM0 (hmem J) hs D.Delta_base
  simpa using h

end
end AEC
