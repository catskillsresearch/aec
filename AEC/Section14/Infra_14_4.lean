module

public import AEC.Section14.ResultsSupport
public import AEC.Section10.PointMatroid
public import AEC.Section10.Results
public import AEC.Section14.Infra_14_3

@[expose] public section
/-! ### From infra_14_4_basis -/
section
/-!
# Hole tip `infra_14_4_basis`

Theorem 10.5 (aec.tex 4026): "In particular bases exist". A pointed model of size at least `λ₀`
has a basis of its point geometry: a set of points all of whose finite subsets are independent
and whose closure is `P(M)`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_14_4_zero_system -/
section
/-!
# Hole tip `infra_14_4_zero_system`

Corollary 14.4 (aec.tex 5352): "On zero axes the only active piece is a basis of the whole point
geometry." A pointed model with a basis `Q` of its point geometry is a pointed geometric system
on zero axes whose one vertex is the model and whose one piece is `Q`.
- note: INTERPRETATION (Dec 15): the model carries the fixed diagram ∆ (aec.tex 4017), the root diagram of the system.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_14_4_zero -/
section
/-!
- result: Corollary 14.4 (Pointed categoricity on a tail)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:329-336
- step: On zero axes the only active piece is a basis of the whole point geometry.
- size: Its size is the model cardinality by Corollary 10.10 ("for every pointed model M with ‖M‖ > λ, |P(M)| = rk(P(M)) = ‖M‖"), so the statement carries the threshold λ.
- excerpt: Proof. On zero axes the only active piece is a basis of the whole point geometry. Its size is the model cardinality by Corollary 10.10. Apply Theorem 14.3 with the one-element cardinal assignment κ. The boundary is empty.
- note: INTERPRETATION (Dec 15): the pointed model carries the fixed diagram ∆ (aec.tex 5292 "carrying the fixed point pattern"; 4017 "whose enumeration has diagram ∆"), so it is a pointed system on zero axes.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_14_4_remaining -/
section
/-!
# Hole tip `infra_14_4_remaining`

On no axes the boundary is empty. Theorem 14.3, applied to the one-piece systems of two
pointed models, is a pointed isomorphism.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem no_proper_zero (s : Finset (Fin 0)) (hs : s ≠ Finset.univ) : False :=
  hs (Subsingleton.elim s _)

theorem infra_14_4_remaining (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) :
    ∃ γ : Cardinal.{u}, ∀ κ, γ ≤ κ →
      ∀ M N : PointedModel K D, D.HasDiagram M.M M.copy → D.HasDiagram N.M N.copy →
        Model.card M.M = κ → Model.card N.M = κ →
        ∃ e : M.M.carrier ≃[K.τ] N.M.carrier,
          K.Strong e.toEmbedding ∧ e.toEmbedding.comp M.copy = N.copy := by
  have infra_14_4_basis (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0)
      (M : PointedModel K D) (hcard : D.lam0 ≤ Model.card M.M) :
      ∃ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) ∧
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q := by
    have hM : K.Mem M.M := K.strong_mem_cod M.copy M.copy_strong
    set Mt := pointMatroid K D hD M.M M.copy hM M.copy_strong hcard hls0
    obtain ⟨B, hB⟩ := Mt.exists_isBase
    have hBi : PointIndepSet D M.M M.copy B := hB.indep
    refine ⟨B, fun F hF hFB => hBi.2 F hFB hF, ?_⟩
    rw [pointClosureOf_pointIndep D hD M.M M.copy hM B,
      ← infra_pm_closure K D hD M.M M.copy hM M.copy_strong hcard hls0 hBi.1, hB.closure_eq]
    rfl
  have infra_14_4_zero_system (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K)
      (M : PointedModel K D) (Q : Set M.M.carrier)
      (hQ : ∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F)
      (hspan : {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q)
      (hMd : D.HasDiagram M.M M.copy) :
      ∃ (X : GeometricSystem K 0 ({∅} : Set (Finset (Fin 0)))) (PX : X.IsPointed D),
        X.vertex Finset.univ = M.M ∧
        HEq (PX.copy Finset.univ) M.copy ∧
        ∀ (hs : (∅ : Finset (Fin 0)) ∈ ({∅} : Set (Finset (Fin 0)))),
          X.pieceRank ∅ hs = #Q := by
    have hM : K.Mem M.M := K.strong_mem_cod M.copy M.copy_strong
    have hlow : ∀ t : Finset (Fin 0),
        {y : M.M.carrier | ∃ s, ∃ hs : s ∈ ({∅} : Set (Finset (Fin 0))), ∃ hst : s ⊆ t, ∃ z,
          z ∈ Q ∧ (Language.Embedding.refl K.τ M.M.carrier) z = y} = Q := by
      intro t
      ext y
      constructor
      · rintro ⟨s, hs, hst, z, hz, rfl⟩; exact hz
      · intro hy; exact ⟨∅, rfl, Finset.empty_subset t, y, hy, rfl⟩
    let X : GeometricSystem K 0 ({∅} : Set (Finset (Fin 0))) :=
      { admissible := Admissible.nil
        level := Model.card M.M
        vertex := fun _ => M.M
        inK := fun _ => hM
        le := fun _ => Language.Embedding.refl K.τ M.M.carrier
        le_strong := fun _ => K.strong_refl M.M hM
        le_refl := fun _ => rfl
        le_trans := fun _ _ => by ext; rfl
        indep := fun _ => pointIndep D M.M M.copy
        inP := fun _ => {x | InPointSet D M.M M.copy x}
        piece := fun _ _ => Q
        pieceRank := fun _ _ => #Q
        piece_card := fun _ _ => rfl
        span := fun t => by
          change {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) _
          rw [hlow t]; exact hspan }
    let PX : X.IsPointed D :=
      { copy := fun _ => M.copy
        copy_strong := fun _ => M.copy_strong
        copy_delta := fun _ => M.hasDiagram
        root_diagram := hMd
        copy_comm := fun _ => by ext; rfl
        inP_eq := fun _ => rfl
        indep_eq := fun _ _ => Iff.rfl
        piece_disjoint := fun s hs t ht hst => (hst (hs.trans ht.symm)).elim
        piece_indep := fun F hF hFsub => hQ F hF (fun y hy => by
          obtain ⟨s, hs, z, hz, rfl⟩ := hFsub hy
          exact hz) }
    exact ⟨X, PX, rfl, HEq.rfl, fun _ => rfl⟩
  have infra_14_4_zero (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) :
      ∃ lam : Cardinal.{u}, ∀ M : PointedModel K D, D.HasDiagram M.M M.copy → lam < Model.card M.M →
      ∃ (X : GeometricSystem K 0 ({∅} : Set (Finset (Fin 0)))) (PX : X.IsPointed D),
        X.vertex Finset.univ = M.M ∧
        HEq (PX.copy Finset.univ) M.copy ∧
        ∀ (hs : (∅ : Finset (Fin 0)) ∈ ({∅} : Set (Finset (Fin 0)))),
          X.pieceRank ∅ hs = Model.card M.M := by
    obtain ⟨lam, hlam, -, -, hrank⟩ := corollary_10_10 K D hD hD0 hls0
    refine ⟨lam, fun M hMd hM => ?_⟩
    obtain ⟨Q, hQ, hspan⟩ := infra_14_4_basis K D hD hls0 M (hlam.trans hM).le
    obtain ⟨X, PX, hXv, hXc, hXr⟩ := infra_14_4_zero_system K D M Q hQ hspan hMd
    exact ⟨X, PX, hXv, hXc, fun hs => (hXr hs).trans
      (hrank M (K.strong_mem_cod M.copy M.copy_strong) hM Q hQ hspan)⟩
  obtain ⟨γ₀, _, hlift⟩ := infra_14_3_remaining K D hD hD0 hls0
  -- Cor 14.4 uses Cor 10.10 for the basis size, so the tail starts above its threshold.
  obtain ⟨lam, hzero⟩ := infra_14_4_zero K D hD hD0 hls0
  refine ⟨max γ₀ (Order.succ lam), ?_⟩
  intro κ hκ' M N hMd hNd hM hN
  have hκ : γ₀ ≤ κ := (le_max_left _ _).trans hκ'
  have hlamκ : lam < κ := (Order.lt_succ lam).trans_le ((le_max_right _ _).trans hκ')
  obtain ⟨X, PX, hXv, hXc, hXrank⟩ := hzero M hMd (hM ▸ hlamκ)
  obtain ⟨Y, PY, hYv, hYc, hYrank⟩ := hzero N hNd (hN ▸ hlamκ)
  let A : CardinalAssignment 0 ({∅} : Set (Finset (Fin 0))) γ₀ :=
    { kappa := fun _ => κ
      lower := fun _ _ => hκ
      mono := fun _ _ _ _ _ => le_rfl }
  let hbound : PrescribedBoundaryIso K X Y :=
    { onFace := fun s hs => (no_proper_zero s hs).elim
      onFace_strong := fun s hs => (no_proper_zero s hs).elim
      comm := fun s _ hs _ _ => (no_proper_zero s hs).elim }
  have hpt : hbound.IsPointed PX PY := fun s hs _ => (no_proper_zero s hs).elim
  have hassign : ∀ s (hs : s ∈ ({∅} : Set (Finset (Fin 0)))),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s := by
    intro s hs
    have hse : s = ∅ := by simpa using hs
    subst hse
    rw [hXrank hs, hYrank hs, hM, hN]
    exact ⟨rfl, rfl⟩
  obtain ⟨e, he, hcopy, _⟩ :=
    hlift Admissible.nil A X Y PX PY hassign hbound hpt
  have transport (V W : Model K.τ) (hV : V = M.M) (hW : W = N.M)
      (cV : D.M0.carrier ↪[K.τ] V.carrier) (cW : D.M0.carrier ↪[K.τ] W.carrier)
      (hcV : HEq cV M.copy) (hcW : HEq cW N.copy)
      (e' : V.carrier ≃[K.τ] W.carrier) (he' : K.Strong e'.toEmbedding)
      (hcopy' : ∀ a, e' (cV a) = cW a) :
      ∃ f : M.M.carrier ≃[K.τ] N.M.carrier,
        K.Strong f.toEmbedding ∧ f.toEmbedding.comp M.copy = N.copy := by
    cases hV
    cases hW
    obtain rfl := eq_of_heq hcV
    obtain rfl := eq_of_heq hcW
    refine ⟨e', he', ?_⟩
    ext a
    simp only [Language.Embedding.comp_apply]
    exact hcopy' a
  exact transport (X.vertex Finset.univ) (Y.vertex Finset.univ) hXv hYv
    (PX.copy Finset.univ) (PY.copy Finset.univ) hXc hYc e he hcopy

end
end AEC
end
