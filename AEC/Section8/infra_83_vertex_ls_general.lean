module

public import AEC.Section8.Lemma83GeneralStages
public import AEC.Section8.TiedAlongGeneral

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: The vertex LS witnesses prove X_H → Y_H → L_H componentwise strong.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A `τ`-isomorphism is a strong embedding (reflexivity transported along it). -/
theorem strong_equiv83 {K : AbstractElementaryClass.{u}} {A B : Model K.τ} (hA : K.Mem A)
    (e : A.carrier ≃[K.τ] B.carrier) : K.Strong e.toEmbedding := by
  have h := K.transport_strong (Language.Embedding.refl K.τ A.carrier) e (K.strong_refl A hA)
  have he : e.toEmbedding.comp (Language.Embedding.refl K.τ A.carrier) = e.toEmbedding := by
    ext x; rfl
  rwa [he] at h

/-- **Transport of a doubled-shape arrow along vertexwise presentations** (shared by both
components of the transported `F^b(f)`): read one side `side` of `g : A → B` through the
isomorphisms `eA`, `eB` that carry the specified maps. -/
def transport83 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} {A B : SystemObject K S.doubled}
    (side : S.Vertex → S.doubled.Vertex)
    (hs : ∀ {i j}, S.specified i j → S.doubled.specified (side i) (side j))
    (g : SystemArrow K S.doubled A B)
    (eA : ∀ v, (A.obj (side v)).carrier ≃[K.τ] (X.obj v).carrier)
    (eB : ∀ v, (B.obj (side v)).carrier ≃[K.τ] (Y.obj v).carrier)
    (hA : ∀ i j (h : S.specified i j) x, X.edge h (eA i x) = eA j (A.edge (hs h) x))
    (hB : ∀ i j (h : S.specified i j) x, Y.edge h (eB i x) = eB j (B.edge (hs h) x)) :
    SystemArrow K S X Y where
  onVertex v := ((eB v).toEmbedding.comp (g.onVertex (side v))).comp (eA v).symm.toEmbedding
  onVertex_strong v :=
    K.strong_trans _ _ (strong_equiv83 (X.inK v) (eA v).symm)
      (K.transport_strong _ (eB v) (g.onVertex_strong (side v)))
  comm {i j} h := by
    ext y
    obtain ⟨x, rfl⟩ := (eA i).surjective y
    have hg := DFunLike.congr_fun (g.comm (hs h)) x
    simp only [Language.Embedding.comp_apply] at hg ⊢
    rw [hA i j h x]
    simp only [Language.Equiv.coe_toEmbedding, Language.Equiv.symm_apply_apply]
    rw [hg, hB]

theorem transport83_apply {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} {A B : SystemObject K S.doubled}
    (side : S.Vertex → S.doubled.Vertex)
    (hs : ∀ {i j}, S.specified i j → S.doubled.specified (side i) (side j))
    (g : SystemArrow K S.doubled A B)
    (eA : ∀ v, (A.obj (side v)).carrier ≃[K.τ] (X.obj v).carrier)
    (eB : ∀ v, (B.obj (side v)).carrier ≃[K.τ] (Y.obj v).carrier) hA hB v x :
    (transport83 side hs g eA eB hA hB).onVertex v (eA v x) = eB v (g.onVertex (side v) x) := by
  simp [transport83]

/-- English (Lemma 8.3 proof, 3368-3370): "The vertex LS witnesses prove X_H → Y_H → L_H
componentwise strong over X_H → L_H. They also prove this for maps induced by order embeddings of H,
including mixed sizes." REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): new stage stub
of the general `Template83G`. Proof: the inclusions and the transported `F^b(f)` (`transport83`)
are componentwise strong system arrows carrying the distinguished data (`ddIncl`, `ddL`, `ddOrdX`,
`ddOrdY`), hence arrows of `C` (`Section8Arrows`). -/
theorem infra_83_vertex_ls_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hord : IsOrdinaryScheme W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc) :
    D.VertexLS := by
  classical
  -- arrows of C: componentwise strong (system arrows) and carrying the distinguished data
  refine ⟨fun I _ _ _ hI => ⟨(harr _ _ _).2 ⟨(D.incl I hI).onVertex_strong, D.ddIncl I hI⟩,
    (harr _ _ _).2 ⟨(D.toLH I hI).onVertex_strong, D.ddL I hI⟩⟩, ?_⟩
  intro I J _ _ _ _ _ _ f hI hJ
  constructor
  · -- the `X` component of `F^b(f)` through the presentations
    let gX := transport83 Sum.inl (fun h => h) (D.F.onOrder f) (D.eX I hI) (D.eX J hJ)
      (fun i j h x => (D.hpres I hI).2.1 i j h x) (fun i j h x => (D.hpres J hJ).2.1 i j h x)
    obtain ⟨σ, hσ⟩ := D.ddOrdX I J f hI hJ
    refine ⟨gX, (harr _ _ _).2 ⟨gX.onVertex_strong, σ, fun i => ⟨(hσ i).1, ?_⟩⟩,
      fun v x => transport83_apply _ _ _ _ _ _ _ v x⟩
    exact (hσ i).2
  · let gY := transport83 Sum.inr (fun h => h) (D.F.onOrder f) (D.eY I hI) (D.eY J hJ)
      (fun i j h x => (D.hpres I hI).2.2 i j h x) (fun i j h x => (D.hpres J hJ).2.2 i j h x)
    obtain ⟨σ, hσ⟩ := D.ddOrdY I J f hI hJ
    refine ⟨gY, (harr _ _ _).2 ⟨gY.onVertex_strong, σ, fun i => ⟨(hσ i).1, ?_⟩⟩,
      fun v x => transport83_apply _ _ _ _ _ _ _ v x⟩
    exact (hσ i).2

end
end AEC
