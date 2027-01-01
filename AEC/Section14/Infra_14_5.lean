module

public import AEC.Section14.ResultsSupport
public import AEC.Section1.LoewenheimSkolem
public import AEC.Section10.ResultsSupport
public import AEC.Section10.Results
public import AEC.Section10.SemProduct
public import AEC.Section10.Infra_10_3
public import AEC.Section11.Proposition116Clauses
public import AEC.Section14.Infra_14_4
public import AEC.Section4.StableDiagramConstruction
public import AEC.Section1.EventuallyCategorical

@[expose] public section
/-! ### From infra_14_5_point_data -/
section
/-!
- result: Theorem 14.5 (Categoricity on a tail)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:363-366
- step: Choose γ as above.
- excerpt: aec.tex 5298 "Proof. All preceding constructions were made for this fixed AEC under the hypothesis of unbounded categoricity. Choose γ as above."; the minimal data is that of Proposition 10.2 at "a sufficiently closed single-model level λ₀", with the product clauses of Definition 10.3.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the choice of the minimal data in `infra_14_5_point`. Proposition 10.2 (`proposition_10_2`) supplies the level, `M₀`, `p₀` and `D.LamClosed`. The paper does not assume the product clauses: Definition 10.3 constructs the products ("A finite ordered list of distinct points in $ P(M) $ is independent if its type over $ M\_0 $, computed in such a section, is the product of the corresponding copies of $ p\_0 $", aec.tex 3961) and states their properties (3963). So the data is Proposition 10.2's with its products replaced by `MinimalTypeData.SemProduct` (Definition 10.3, built as in Proposition 6.12), and the six clauses of `MinimalTypeData.ProductAxioms` are the stubs `infra_10_3_sem_nodup`, `_perm`, `_sublist`, `_map_strong`, `_step`, `_tower` (Section 10). Its assembly is here. The data comes from `infra_10_3_data` (Proposition 10.2's data with realization of p₀ invariant under strong maps, aec.tex 3963).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_14_5_point_pattern -/
section
/-!
- result: Theorem 14.5 (Categoricity on a tail)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:366-373
- step: Fix a sufficiently large categorical cardinal ρ ≥ γ at which a pointed presentation with the chosen diagram of M₀ exists and the stabilized K-diagrams on its enumeration are preserved by strong maps into larger models.
- excerpt: aec.tex 5298 "Fix a sufficiently large categorical cardinal ρ ≥ γ at which a pointed presentation with the chosen diagram of $ M_{0}$ exists and the stabilized K-diagrams on its enumeration are preserved by strong maps into larger models. Such a ρ is available from the single-model working levels and Proposition 10.6. We may take θ = ρ."; 5300 "Let M be any model of cardinality κ ≥ ρ. Choose a subset of its universe of cardinality ρ. The LS axiom gives a strong submodel $N \leq_K M $ containing that subset and of size at most ρ + LS(K) = ρ. Thus ‖N‖ = ρ exactly. Categoricity in ρ identifies N with the pointed presentation just chosen. Transport its copy of $ M_{0}$ into N and then into M. The fixed diagram on its whole enumeration is preserved by the strong inclusion, so M has the required point pattern."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the point-pattern part of `infra_14_5_point`, for given minimal data. The pointed presentation at ρ is `E(J₀ + (λ + ρ))` over the fixed placement (aec.tex 4015), which has ∆ by strong transport. Proved Dec 15, following aec.tex 5300 step by step.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_14_5_point -/
section
/-!
- result: Theorem 14.5 (Categoricity on a tail)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:346-351
- step: Fix a sufficiently large categorical cardinal ρ ≥ γ at which a pointed presentation with the chosen diagram of $ M_{0} $ exists and the stabilized K-diagrams on its enumeration are preserved by strong maps into larger models.
- excerpt: Proof. All preceding constructions were made for this fixed AEC under the hypothesis of unbounded categoricity. Choose γ as above. Fix a sufficiently large categorical cardinal ρ ≥ γ at which a pointed presentation with the chosen diagram of $ M_{0} $ exists and the stabilized K-diagrams on its enumeration are preserved by strong maps into larger models. Such a ρ is available from the single-model working levels and Proposition 10.6. We may take θ = ρ.

The minimal data `D` is that of Proposition 10.2, at "a sufficiently closed single-model level
`λ₀`", so the conclusion also records `LS(K) ≤ λ₀` (needed by Corollary 14.4 through Theorem
10.5 and Corollary 10.10).
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): split into the choice of minimal data `infra_14_5_point_data` and the point pattern above ρ `infra_14_5_point_pattern`; `LS(K) ≤ λ₀` follows from `D.LamClosed` (λ₀ is an eligible single-model level). INTERPRETATION (Dec 15): the point pattern includes the fixed diagram ∆ of the enumeration (aec.tex 5306 "The fixed diagram on its whole enumeration is preserved by the strong inclusion, so M has the required point pattern"), so the conclusion records `D.HasDiagram P.M P.copy`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_14_5_remaining -/
section
/-!
# Hole tip `infra_14_5_remaining`

Categoricity on a tail. Existence is the order presentation of Theorem 2.6. Uniqueness puts
the fixed point pattern on both models and applies Corollary 14.4.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_5_remaining (K : AbstractElementaryClass.{u}) :
    CategoricalInUnboundedlyMany K → EventuallyCategorical K := by
  have infra_14_5_point_data (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K] :
      ∃ D : MinimalTypeData K, D.ProductAxioms ∧ D.LamClosed := by
    obtain ⟨D, -, hD0, hreal, hloc⟩ := infra_10_3_data K
    let D' : MinimalTypeData K :=
      { D with
        productCopies := D.SemProduct
        singleton := MinimalTypeData.SemProduct.singleton_iff D hreal hloc
        empty := fun M f => MinimalTypeData.SemProduct.nil D M f }
    exact ⟨D', ⟨infra_10_3_sem_nodup K D hD0, infra_10_3_sem_perm K D hD0 hreal,
      infra_10_3_sem_sublist K D hD0 hreal, infra_10_3_sem_map_strong K D hD0 hreal,
      infra_10_3_sem_step K D hD0 hreal, infra_10_3_sem_tower K D hD0 hreal⟩, hD0⟩
  have infra_14_5_point_pattern (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD0 : D.LamClosed) :
      ∃ θ : Cardinal.{u}, ℵ₀ ≤ θ ∧ lsNumber K ≤ θ ∧
        ∀ κ, θ ≤ κ → ∀ M : Model K.τ, K.Mem M → Model.card M = κ →
          ∃ P : PointedModel K D, P.M = M ∧ D.HasDiagram P.M P.copy := by
    haveI : HasArbitrarilyLargeModels K := arbitrarilyLarge_of_categoricalUnbounded K
    obtain ⟨E, hmem, -⟩ := theorem_2_6 K
    let SP := singleModelData_of_categorical K
    have hμ : D.lam0 ∈ SP.eligible := hD0.2.1
    have hinf : ℵ₀ ≤ D.lam0 := SP.aleph0_le hμ
    have hls : lsNumber K < D.lam0 := SP.ls_lt hμ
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
    -- the fixed placement of aec.tex 4015
    have hne : Nonempty D.Placement := ⟨⟨E, J, inferInstance, inferInstance, iso.toEmbedding, hs⟩⟩
    let Pl := Classical.choice hne
    have hPl : D.HasDiagram Pl.host Pl.place := MinimalTypeData.Placement.fixed_hasDiagram hne
    have hlsinf : ℵ₀ ≤ lsNumber K := (hasLSTBound_lsNumber K).1
    have hΔinf : ℵ₀ ≤ D.diagramBound := by
      have := (singleModelData_of_categorical K).D.above (max #D.M0.carrier ℵ₀) (le_max_right _ _)
      exact (le_max_right _ _).trans (le_add_self.trans this.le)
    -- a categorical ρ above the placement
    obtain ⟨ρ, hρ, hcat⟩ := CategoricalInUnboundedlyMany.unbounded (K := K)
      (max (max D.diagramBound (lsNumber K)) #Pl.J₀)
    have hρΔ : D.diagramBound ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans hρ)
    have hρlsNumber : lsNumber K ≤ ρ := (le_max_right _ _).trans ((le_max_left _ _).trans hρ)
    have hρJ : #Pl.J₀ ≤ ρ := (le_max_right _ _).trans hρ
    have hρinf : ℵ₀ ≤ ρ := hlsinf.trans hρlsNumber
    refine ⟨ρ, hρinf, hρlsNumber, ?_⟩
    intro κ hκ M hM hMκ
    -- the pointed presentation E(J₀ + (λ + ρ)) of size ρ, with ∆
    let Λ := lvlOrder D.diagramBound
    let R := lvlOrder ρ
    let f : Pl.bigOrder ↪o Pl.J₀ ⊕ₗ (Λ ⊕ₗ R) := fdLexMapRight (fdLexInl Λ R)
    let H : Model K.τ := Pl.E.obj (Pl.J₀ ⊕ₗ (Λ ⊕ₗ R))
    have hH : K.Mem H := K.strong_mem_cod _ (Pl.E.map_strong f)
    have hHd : D.HasDiagram H ((Pl.E.map f).comp Pl.place) :=
      D.HasDiagram_strong _ _ _ (Pl.E.map f) hPl.mem hH (Pl.E.map_strong f) hPl
    have hR : #R = ρ := mk_lvlOrder hρinf
    have hΛ : #Λ = D.diagramBound := mk_lvlOrder hΔinf
    have hI : #(Pl.J₀ ⊕ₗ (Λ ⊕ₗ R)) = ρ := by
      calc #(Pl.J₀ ⊕ₗ (Λ ⊕ₗ R)) = #(Pl.J₀ ⊕ (Λ ⊕ₗ R)) := (Cardinal.mk_congr toLex).symm
        _ = #Pl.J₀ + #(Λ ⊕ₗ R) := (Cardinal.add_def _ _).symm
        _ = #Pl.J₀ + #(Λ ⊕ R) := by rw [← Cardinal.mk_congr toLex]
        _ = #Pl.J₀ + (#Λ + #R) := by rw [Cardinal.add_def Λ R]
        _ = ρ := by
          rw [hΛ, hR, Cardinal.add_eq_right hρinf hρΔ, Cardinal.add_eq_right hρinf hρJ]
    have hHc : Model.card H = ρ := by
      apply le_antisymm
      · calc Model.card H ≤ #(Pl.J₀ ⊕ₗ (Λ ⊕ₗ R)) + Pl.E.ell := Pl.E.card_upper
          _ = ρ := by rw [hI, Pl.E.ell_eq]; exact Cardinal.add_eq_left hρinf hρlsNumber
      · calc ρ = #(Pl.J₀ ⊕ₗ (Λ ⊕ₗ R)) := hI.symm
          _ ≤ Model.card H := Pl.E.card_lower
    -- a strong submodel N ≤ M of size ρ (LS axiom)
    have hρM : ρ ≤ #M.carrier := by
      have : Model.card M = #M.carrier := rfl
      rw [← this, hMκ]
      exact hκ
    obtain ⟨A, hA⟩ := Cardinal.le_mk_iff_exists_set.1 hρM
    obtain ⟨N, i, hN, hi, hAi, hNc⟩ := (hasLSTBound_lsNumber K).2.2 M hM A
    have hNρ : Model.card N = ρ := by
      apply le_antisymm
      · calc Model.card N ≤ #A + lsNumber K := hNc
          _ = ρ := by rw [hA]; exact Cardinal.add_eq_left hρinf hρlsNumber
      · calc ρ = #A := hA.symm
          _ ≤ #(Set.range i) := Cardinal.mk_le_mk_of_subset (fun a ha => hAi a ha)
          _ ≤ Model.card N := Cardinal.mk_range_le
    -- categoricity in ρ identifies N with the pointed presentation; transport the copy
    obtain ⟨e⟩ := hcat.unique_model H N hH hN hHc hNρ
    have heS : K.Strong e.toEmbedding := strong_of_equiv K e hH
    have hNd := D.HasDiagram_strong H N _ e.toEmbedding hH hN heS hHd
    have hMd := D.HasDiagram_strong N M _ i hN hM hi hNd
    have hplS : K.Strong Pl.place := K.strong_trans _ _ Pl.copy_strong (Pl.E.map_strong _)
    have hc : K.Strong (i.comp (e.toEmbedding.comp ((Pl.E.map f).comp Pl.place))) :=
      K.strong_trans _ _ (K.strong_trans _ _ (K.strong_trans _ _ hplS (Pl.E.map_strong f)) heS) hi
    have hdel : D.Delta M (i.comp (e.toEmbedding.comp ((Pl.E.map f).comp Pl.place))) := by
      have := D.Delta_strong D.M0 M (Language.Embedding.refl K.τ D.M0.carrier) _ D.inM0 hM hc
        D.Delta_base
      rwa [Language.Embedding.comp_refl] at this
    exact ⟨⟨M, _, hc, hdel⟩, rfl, hMd⟩
  have infra_14_5_point (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K] :
      ∃ (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (θ : Cardinal.{u}),
        lsNumber K ≤ D.lam0 ∧ ℵ₀ ≤ θ ∧ lsNumber K ≤ θ ∧
        ∀ κ, θ ≤ κ → ∀ M : Model K.τ, K.Mem M → Model.card M = κ →
          ∃ P : PointedModel K D, P.M = M ∧ D.HasDiagram P.M P.copy := by
    obtain ⟨D, hD, hD0⟩ := infra_14_5_point_data K
    have hls0 : lsNumber K ≤ D.lam0 := ((singleModelData_of_categorical K).ls_lt hD0.2.1).le
    obtain ⟨θ, hθ, hθlsNumber, hpt⟩ := infra_14_5_point_pattern K D hD0
    exact ⟨D, hD, hD0, θ, hls0, hθ, hθlsNumber, hpt⟩
  intro hUnb
  haveI : CategoricalInUnboundedlyMany K := hUnb
  obtain ⟨D, hD, hD0, θ0, hls0, hθ0inf, hθ0ls, hpoint⟩ := infra_14_5_point K
  obtain ⟨γ, h14⟩ := infra_14_4_remaining K D hD hD0 hls0
  let θ := max θ0 (max γ (max (lsNumber K) ℵ₀))
  have hθ0 : θ0 ≤ θ := le_max_left _ _
  have hγ : γ ≤ θ := (le_max_left _ _).trans (le_max_right _ _)
  have hls : lsNumber K ≤ θ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hinf : ℵ₀ ≤ θ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨θ, fun κ hθκ => ?_⟩
  refine ⟨exists_model_of_card_categoricalUnbounded K κ (hinf.trans hθκ) (hls.trans hθκ), ?_⟩
  intro M N hM hN hcM hcN
  obtain ⟨P, hP, hPd⟩ := hpoint κ (hθ0.trans hθκ) M hM hcM
  obtain ⟨Q, hQ, hQd⟩ := hpoint κ (hθ0.trans hθκ) N hN hcN
  have hcP : Model.card P.M = κ := by rw [hP]; exact hcM
  have hcQ : Model.card Q.M = κ := by rw [hQ]; exact hcN
  obtain ⟨e, _, _⟩ := h14 κ (hγ.trans hθκ) P Q hPd hQd hcP hcQ
  have transport (V W : Model K.τ) (hV : V = M) (hW : W = N)
      (e' : V.carrier ≃[K.τ] W.carrier) : Nonempty (M.carrier ≃[K.τ] N.carrier) := by
    cases hV
    cases hW
    exact ⟨e'⟩
  exact transport P.M Q.M hP hQ e

end
end AEC
end
