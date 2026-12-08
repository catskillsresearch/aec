module

public import AEC.Section10.infra_10_5_pregeom
public import AEC.Section10.infra_10_5_pres
public import AEC.Section10.infra_10_5_exch_finite
public import AEC.Section10.infra_10_5_indep_subset
public import AEC.Section11.PointBasis

/-!
# The point geometry as a matroid (Theorem 10.5)

Theorem 10.5 (aec.tex 4026): "On P(M), for every M₀ ≤_K M of size at least λ₀, the preceding
finite independence is the independence relation of a finitary pregeometry." This file packages
that pregeometry as a finitary `Matroid` (independent sets: sets of points whose finite subsets
are finitely independent, Definition 10.3), so that the basis calculus used later (Lemma 11.4
(4356) "choose any basis B_s of P(X_s) over D_s(X). Then the B_s form a witnessing partition",
Lemma 14.2 "Complete them by a relative basis at its top", "relative rank is invariant") can use
Mathlib's matroid theory. Also: independence and closure along strong embeddings over `M₀`
(aec.tex 4012 "Strong embeddings over M₀ preserve and reflect both membership in P and finite
independence", 4031 "preserve and reflect finite closure").
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- `PointClosureOf` of finite independence is the point closure of Definition 10.3. -/
theorem pointClosureOf_pointIndep {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (S : Set M.carrier) :
    PointClosureOf (pointIndep D M incl) S = pointClosure D M incl S := by
  ext x
  simp only [PointClosureOf, pointClosure, Set.mem_ofPred_eq,
    pointIndep_singleton_iff D hD M incl hM x]

/-- **Exchange for one new point** (aec.tex 4026, Theorem 10.5(1)). Over a finite independent set, adding a point
outside it keeps independence exactly when the point is not in the closure. -/
theorem infra_pm_indep_insert (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) {F : Set M.carrier} (hF : pointIndep D M incl F)
    {x : M.carrier} (hx : InPointSet D M incl x) (hxF : x ∉ F) :
    pointIndep D M incl (insert x F) ↔ x ∉ pointClosure D M incl F := by
  sorry

/-- **Augmentation** (Steinitz exchange in the pregeometry of Theorem 10.5). -/
theorem infra_pm_augment (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) {I J : Set M.carrier} (hI : pointIndep D M incl I)
    (hJ : pointIndep D M incl J) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ pointIndep D M incl (insert e I) := by
  sorry

/-- Sets of points all of whose finite subsets are finitely independent. -/
def PointIndepSet {K : AbstractElementaryClass.{u}} (D : MinimalData K) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (I : Set M.carrier) : Prop :=
  I ⊆ {x | InPointSet D M incl x} ∧ ∀ J ⊆ I, J.Finite → pointIndep D M incl J

theorem pointIndep_empty {K : AbstractElementaryClass.{u}} (D : MinimalData K) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) : pointIndep D M incl ∅ :=
  ⟨[], ⟨List.nodup_nil, fun a ha => by simp at ha,
    fun N f g ys _ _ _ _ _ hys => by
      have : ys = [] := List.map_eq_nil_iff.1 hys
      subst this; exact D.empty N f⟩, fun z => by simp⟩

theorem pointIndep_finite {K : AbstractElementaryClass.{u}} {D : MinimalData K} {M : Model K.τ}
    {incl : Language.Embedding K.τ D.M0.carrier M.carrier} {S : Set M.carrier}
    (h : pointIndep D M incl S) : S.Finite := by
  obtain ⟨ys, -, hys⟩ := h
  exact (List.finite_toSet ys).subset fun z hz => (hys z).1 hz

/-- The point geometry of `M` as a finitary matroid on the point set (Theorem 10.5). -/
noncomputable def pointMatroid (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) : Matroid M.carrier :=
  (IndepMatroid.ofFinitaryCardAugment {x | InPointSet D M incl x} (PointIndepSet D M incl)
    ⟨Set.empty_subset _, fun J hJ _ => (Set.subset_empty_iff.1 hJ) ▸ pointIndep_empty D M incl⟩
    (fun I J hJ hIJ => ⟨hIJ.trans hJ.1, fun F hF hFin => hJ.2 F (hF.trans hIJ) hFin⟩)
    (fun I J hI hIfin hJ hJfin hlt => by
      obtain ⟨e, heJ, heI, hins⟩ := infra_pm_augment K D hD M incl hM hstrong hcard hls0
        (hI.2 I le_rfl hIfin) (hJ.2 J le_rfl hJfin) hlt
      refine ⟨e, heJ, heI, ?_, fun F hF hFin => ?_⟩
      · rintro y (rfl | hy)
        · exact hJ.1 heJ
        · exact hI.1 hy
      · exact infra_10_5_indep_subset K D hD M incl hM hstrong hcard hls0 hF hins)
    (fun I hI => ⟨fun x hx =>
        (hI {x} (Set.singleton_subset_iff.2 hx) (Set.finite_singleton x)).1 rfl,
      fun J hJ hJfin => (hI J hJ hJfin).2 J le_rfl hJfin⟩)
    (fun I hI => hI.1)).matroid

theorem pointMatroid_indep_iff (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) (I : Set M.carrier) :
    (pointMatroid K D hD M incl hM hstrong hcard hls0).Indep I ↔ PointIndepSet D M incl I :=
  Iff.rfl

theorem pointMatroid_E (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    (pointMatroid K D hD M incl hM hstrong hcard hls0).E = {x | InPointSet D M incl x} :=
  rfl

instance pointMatroid_finitary (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) : (pointMatroid K D hD M incl hM hstrong hcard hls0).Finitary := by
  refine ⟨fun I hI => ⟨fun x hx =>
    (hI {x} (Set.singleton_subset_iff.2 hx) (Set.finite_singleton x)).1 rfl,
    fun J hJ hJfin => (hI J hJ hJfin).2 J le_rfl hJfin⟩⟩

/-- **The matroid closure is the point closure** (Theorem 10.5). -/
theorem infra_pm_closure (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) {S : Set M.carrier} (hS : S ⊆ {x | InPointSet D M incl x}) :
    (pointMatroid K D hD M incl hM hstrong hcard hls0).closure S = pointClosure D M incl S := by
  sorry

/-- **Strong embeddings over `M₀` preserve and reflect independence** (aec.tex 4012). -/
theorem infra_pm_indep_map (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) (M' : Model K.τ)
    (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
    (f : Language.Embedding K.τ M.carrier M'.carrier) (hM' : K.Mem M')
    (hstrong' : K.Strong incl') (hf : K.Strong f) (hcomp : f.comp incl = incl')
    (S : Set M.carrier) :
    pointIndep D M incl S ↔ pointIndep D M' incl' (f '' S) := by
  sorry

/-- **Strong embeddings over `M₀` carry closures into closures** (aec.tex 4031). -/
theorem infra_pm_closure_map (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) (M' : Model K.τ)
    (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
    (f : Language.Embedding K.τ M.carrier M'.carrier) (hM' : K.Mem M')
    (hstrong' : K.Strong incl') (hf : K.Strong f) (hcomp : f.comp incl = incl')
    {S : Set M.carrier} (hS : S ⊆ {x | InPointSet D M incl x}) {x : M.carrier}
    (hx : x ∈ pointClosure D M incl S) : f x ∈ pointClosure D M' incl' (f '' S) := by
  sorry

/-- **Skew transfer** (matroid calculus behind Lemma 11.4): if `J ∪ W` is independent with `J`,
`W` disjoint, any independent `B` spanned by `J` stays independent together with `W`. -/
theorem infra_pm_skew {α : Type*} (M : Matroid α) [M.Finitary] {B J W : Set α}
    (hB : M.Indep B) (hBJ : B ⊆ M.closure J) (hJW : M.Indep (J ∪ W)) (hdisj : Disjoint J W) :
    M.Indep (B ∪ W) ∧ Disjoint B W := by
  sorry

/-- **Lemma 11.4, assembly of relative bases** (aec.tex 4356 "For each active s, choose any basis
B_s of P(X_s) over D_s(X). Then the B_s form a witnessing partition for X."), in matroid form: pieces `B r` that,
at every face `t`, give an independent family spanning the same closure as the witnessing pieces
`J r` below `t`, assemble to an independent disjoint family with the same closure. -/
theorem infra_pm_cube_assemble {α : Type*} (M : Matroid α) [M.Finitary] {n : ℕ}
    (Fs : Finset (Finset (Fin n))) (J B : Finset (Fin n) → Set α)
    (hJ : M.Indep (⋃ r ∈ Fs, J r))
    (hJdisj : ∀ r ∈ Fs, ∀ t ∈ Fs, r ≠ t → Disjoint (J r) (J t))
    (hB : ∀ t ∈ Fs, M.Indep (⋃ r ∈ Fs.filter (· ⊆ t), B r))
    (hcl : ∀ t ∈ Fs, M.closure (⋃ r ∈ Fs.filter (· ⊆ t), B r) =
      M.closure (⋃ r ∈ Fs.filter (· ⊆ t), J r))
    (hBdisj : ∀ t ∈ Fs, ∀ r ∈ Fs, r ⊆ t → r ≠ t → Disjoint (B r) (B t)) :
    M.Indep (⋃ r ∈ Fs, B r) ∧ M.closure (⋃ r ∈ Fs, B r) = M.closure (⋃ r ∈ Fs, J r) ∧
      ∀ r ∈ Fs, ∀ t ∈ Fs, r ≠ t → Disjoint (B r) (B t) := by
  sorry

end
end AEC
