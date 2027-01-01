module

public import AEC.Section10.ResultsSupport
public import AEC.Section2.DirectedLimit
public import AEC.Section9.CubeChainKinds
public import AEC.Section10.PointSet
public import AEC.Section10.PointedModel
public import AEC.Section10.NamedSeedConstruction
public import AEC.Section10.Infra_10_6_b
public import AEC.Section10.Infra_10_2_a
public import AEC.Section10.Infra_10_7_s0
public import AEC.Section4.StableDiagramConstruction
public import AEC.Section4.ClosedLevels
public import AEC.Section7.ChainEngine
public import AEC.Section9.FaceRestrict
public import AEC.Section10.Infra_10_10_s0
public import Mathlib.Data.Finset.Sort

@[expose] public section
/-! ### From infra_10_9_compare -/
section
/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:539-546
- step: Pointed categoricity at µ would make this model isomorphic to N over $ M_{0}. $
- excerpt: Pointed categoricity at µ would make this model isomorphic to N over $ M_{0}, a $ contradiction.
- note: the tower model is grown from `N` by a strong copy-preserving map, so the two copies of
  `M₀` have the same stabilized diagram (Proposition 4.2), and bounded-diagram homogeneity at the
  sufficiently closed level µ (Proposition 4.3) identifies the models over `M₀`.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **Pointed categoricity at a sufficiently closed level (Theorem 10.9, last step).** Two
pointed models of one single-model level `μ > λ₀` joined by a strong copy-preserving map are
isomorphic over `M₀`. -/
theorem infra_10_9_compare (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ (singleModelData_of_categorical K).eligible) (hlμ : D.lam0 < μ)
    (N M : PointedModel K D) (hN : Model.card N.M = μ) (hM : Model.card M.M = μ)
    (g : Language.Embedding K.τ N.M.carrier M.M.carrier) (hg : K.Strong g)
    (hgc : g.comp N.copy = M.copy) :
    ∃ e : N.M.carrier ≃[K.τ] M.M.carrier,
      K.Strong e.toEmbedding ∧ e.toEmbedding.comp N.copy = M.copy := by
  let P := singleModelData_of_categorical K
  have hα : #D.M0.carrier < μ := D.card_eq.trans_lt hlμ
  have hS : P.D.SameD N.M M.M N.copy M.copy :=
    P.sameD_of_strong hμ hμ hN hM g hg N.copy M.copy
      (fun a => DFunLike.congr_fun hgc a) hα hα
  obtain ⟨e, he⟩ := P.sameD_equiv hμ hN hM hS hα
  refine ⟨e, strong_of_equiv K e (K.strong_mem_cod N.copy N.copy_strong), ?_⟩
  ext a
  exact he a

end
end AEC
end

/-! ### From infra_10_9_defs -/
section
/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:510-516
- step: For each n < ω choose an object $ J_{n} ∈ C_{n}. $ For every s ⊆ {1,..., n} choose an
  isomorphism $ e_{n,s}: J_{|s|} \longrightarrow P_{s} J_{n} $ such that these maps commute with all
  further face projections, using the increasing identifications of finite index sets.
- excerpt: For the finite subsets s of any ordinal I, take a tagged copy of the top vertex of
  $ J_{|s|}. $ If s ⊆ t, use the top component of $ e_{|t|,u} $ followed by the inclusion of that
  face into the top, where u records the positions of s in the increasing list of t. The preceding
  commutation gives a directed system of strong maps. All its roots are copies of the same actual
  $ J_{0}, $ and no vertex has more P-points than that root.
- note: the interface between the cube construction and the colimit in the proof of Theorem 10.9.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **The coherent finite systems of Theorem 10.9** (text.md 152–158), read at the top vertices.

`obj n` is the top vertex of the chosen `J_n ∈ C_n`, a pointed model. A strictly increasing
`u : Fin m ↪o Fin n` records the positions of an `m`-element face among `n` axes; `map u` is the top
component of `e_{n,u} : J_m ≅ P_u J_n` followed by the inclusion of that face into the top.

* `map_trans`: the maps `e_{n,s}` commute with all further face projections.
* `map_refl`: the full face map is the identity.
* `points`: the P-points of the top of `J_n` are those of its root (the empty face, a copy of
  `J_0`).
* `marks`: the marks of a two-axis object are distinct. The mark of `J_1` is sent by the two faces
  of `J_2` to its old and its new mark. -/
structure PointedFaceSystem (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K) where
  obj : ℕ → PointedModel K D
  map : ∀ {m n : ℕ}, (Fin m ↪o Fin n) →
    Language.Embedding K.τ (obj m).M.carrier (obj n).M.carrier
  strong : ∀ {m n : ℕ} (u : Fin m ↪o Fin n), K.Strong (map u)
  map_copy : ∀ {m n : ℕ} (u : Fin m ↪o Fin n), (map u).comp (obj m).copy = (obj n).copy
  map_refl : ∀ (n : ℕ) (u : Fin n ↪o Fin n) (x : (obj n).M.carrier), map u x = x
  map_trans : ∀ {l m n : ℕ} (u : Fin l ↪o Fin m) (v : Fin m ↪o Fin n)
    (x : (obj l).M.carrier), map (u.trans v) x = map v (map u x)
  points : ∀ (n : ℕ) (u : Fin 0 ↪o Fin n) (y : (obj n).M.carrier),
    InPointSet D (obj n).M (obj n).copy y → ∃ x, map u x = y
  marks : ∃ x : (obj 1).M.carrier, ∀ u v : Fin 1 ↪o Fin 2, u ≠ v → map u x ≠ map v x

end
end AEC
end

/-! ### From infra_10_9_iso_preserves_points -/
section
/-!
# Hole tip `infra_10_9_iso_preserves_points`

An isomorphism of pointed models over the copy of `M₀` preserves the cardinality of `P`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_9_iso_preserves_points (K : AbstractElementaryClass.{u})
    (D : MinimalTypeData K) (pN pM : PointedModel K D)
    (e : pN.M.carrier ≃[K.τ] pM.M.carrier)
    (hS : K.Strong e.toEmbedding) (hcopy : e.toEmbedding.comp pN.copy = pM.copy) :
    #{x | InPointSet D pN.M pN.copy x} = #{x | InPointSet D pM.M pM.copy x} := by
  have hSsymm : K.Strong e.symm.toEmbedding :=
    strong_of_equiv K e.symm (K.strong_mem_cod pM.copy pM.copy_strong)
  have hcopySymm : e.symm.toEmbedding.comp pM.copy = pN.copy := by
    ext a
    simp only [Language.Embedding.comp_apply]
    have h := congrFun (congrArg DFunLike.coe hcopy) a
    rw [← h]
    exact e.symm_apply_apply (pN.copy a)
  let toM : {x // InPointSet D pN.M pN.copy x} → {y // InPointSet D pM.M pM.copy y} :=
    fun x => ⟨e x.1, by
      obtain ⟨S, f0, g, b, hmem, hf0, hg, hcard, hcomp, hb, hreal⟩ := x.2
      refine ⟨S, f0, e.toEmbedding.comp g, b, hmem, hf0,
        K.strong_trans g e.toEmbedding hg hS, hcard, ?_, ?_, hreal⟩
      · rw [Language.Embedding.comp_assoc, hcomp, hcopy]
      · rw [Language.Embedding.comp_apply, hb]
        simp [Language.Equiv.coe_toEmbedding]⟩
  let toN : {y // InPointSet D pM.M pM.copy y} → {x // InPointSet D pN.M pN.copy x} :=
    fun y => ⟨e.symm y.1, by
      obtain ⟨S, f0, g, b, hmem, hf0, hg, hcard, hcomp, hb, hreal⟩ := y.2
      refine ⟨S, f0, e.symm.toEmbedding.comp g, b, hmem, hf0,
        K.strong_trans g e.symm.toEmbedding hg hSsymm, hcard, ?_, ?_, hreal⟩
      · rw [Language.Embedding.comp_assoc, hcomp, hcopySymm]
      · rw [Language.Embedding.comp_apply, hb]
        simp [Language.Equiv.coe_toEmbedding]⟩
  apply Cardinal.mk_congr
  exact
    { toFun := toM
      invFun := toN
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }

end
end AEC
end

/-! ### From infra_10_9_named_chain -/
section
/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:457-465
- step: Choose λ at a common level for all finite marked constructions for these descriptors. ...
  We work in the pointed scheme also naming this list, with its fixed joint diagram. Write
  $ C_{n} $ for its n-fold marked iteration with the root prescription r, as in Theorem 9.3. Every
  one-step all-dominated increment of this scheme has no new P-points.
- excerpt: Take the set of anchored descriptors from Lemma 10.8. Choose λ at a common level for all
  finite marked constructions for these descriptors, using Theorem 13.5. Require also all the
  relevant single-model and pointed bounds, and $ λ > λ_{0} + $ β. This is a choice uniform in the
  possible descriptor. In particular the choice does not depend on a pair that might later be
  assumed to exist. Suppose toward a contradiction that $ A <_{K} B $ is such a pair, and choose
  $a \in B \setminus A$. Apply Lemma 10.8 to r = tp(a/A) and name its list c. We work in the
  pointed scheme also naming this list, with its fixed joint diagram. Write $ C_{n} $ for its
  n-fold marked iteration with the root prescription r, as in Theorem 9.3. Every one-step
  all-dominated increment of this scheme has no new P-points. Indeed, pointed categoricity carries
  its base, including the named list c, onto A. Transporting the witness $ A <_{K} B $ back gives
  an extension with a realization of the required r and unchanged P. Primeness embeds the
  all-dominated increment into that extension over its base and mark. Since strong maps preserve
  and reflect P and fix the base, the increment has exactly the base points.
- note: the named chain `C_0, C_1, …` at the uniform level `λ` (`NamedChainAt`): Theorem 9.8 at `λ`
  for every `C_n`, the names (the copy of `M₀`) as root marks of `C_0`, the nonalgebraic component
  of the prescription, and the one-step claim. `infra_10_9_cube_level_of_chain` reads the
  `CubeLevel` off it.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The named marked constructions at one level `λ` (Theorem 10.9, text.md 149–153).**

* `W`, `r`, `ch`: the pointed scheme also naming the list `c` of Lemma 10.8, its root prescription
  `r`, and the marked iterations `C_0 → C_1 → …` of Theorem 9.3 (`CubeChain`). `λ` is a level of
  every `C_n` (`mem`).
* `exact`: Theorem 9.8 for every `C_n` at `λ`, the common level chosen before the pair.
* `nameLabel`, `copy`: the names. The distinguished copy of `M₀` is part of the named data, so its
  entries are root marks of `C_0` (`copy_mark`), with the pointed copy invariant.
* `axisIdx`, `fresh`: the component of the prescription that realizes the nonalgebraic type. In a
  one-step increment it lies outside the base ("the old mark is the nonalgebraic mark of that layer
  and is outside its root").
* `one_step`: "Every one-step all-dominated increment of this scheme has no new P-points." -/
structure NamedChainAt (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (lam : Cardinal.{u}) where
  W : WorkingScheme K oneVertexShape
  r : StationaryPrescription K _ W
  ch : CubeChain W r
  mem : ∀ n, lam ∈ (ch.C n).W.eligible
  exact : ∀ (n : ℕ) (J Kf : (ch.C n).W.Object lam (mem n))
    (h : BoundaryMap K ((ch.C n).faces _ J) ((ch.C n).faces _ Kf)),
    IsBoundaryIso h → h.PreservesMarks (ch.C n) →
    ∃ e : SystemArrow K (cubeShape.{u} n) ((ch.C n).W.asSystem _ J) ((ch.C n).W.asSystem _ Kf),
      (ch.C n).W.IsStructIso (X := J) (Y := Kf) e ∧
      ∀ (s : Set (Fin n)) (hs : IsProper s) (x : (((ch.C n).faces _ J).obj s).carrier),
        e.onVertex ⟨s⟩ x = h.onFace hs x
  nameLabel : D.M0.carrier → (ch.C 0).markData.Label
  copy : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ (ch.C 0).W.eligible} (X : (ch.C 0).W.Object μ hμ),
    Language.Embedding K.τ D.M0.carrier (((ch.C 0).W.asSystem hμ X).obj ⟨∅⟩).carrier
  copy_strong : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ (ch.C 0).W.eligible}
    (X : (ch.C 0).W.Object μ hμ), K.Strong (copy X)
  copy_delta : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ (ch.C 0).W.eligible}
    (X : (ch.C 0).W.Object μ hμ), D.Delta (((ch.C 0).W.asSystem hμ X).obj ⟨∅⟩) (copy X)
  copy_mark : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ (ch.C 0).W.eligible}
    (X : (ch.C 0).W.Object μ hμ) (a : D.M0.carrier),
    ∃ i, (ch.C 0).markData.lab X i = nameLabel a ∧ (ch.C 0).markData.dat X i = ⟨⟨∅⟩, copy X a⟩
  axisIdx : Fin (ch.p 0).n
  fresh : ∀ (X : (ch.C 0).W.Object lam (mem 0)) (i : ((ch.p 0).assign (mem 0) X).idx),
    (ch.p 0).arity (mem 0) X i = axisIdx →
    ((ch.p 0).assign (mem 0) X).val i ∉ Set.range ((ch.p 0).assign (mem 0) X).incl.mapOcc
  one_step : ∀ (M : MarkedPair K _ (ch.C 0).W (ch.p 0)), M.μ = lam →
    ∀ y : (((ch.C 0).W.asSystem M.hμ M.Y).obj ⟨∅⟩).carrier,
      InPointSet D (((ch.C 0).W.asSystem M.hμ M.Y).obj ⟨∅⟩) (copy M.Y) y →
      ∃ z, M.incl.onVertex ⟨∅⟩ z = y

private theorem chainAt_of_seed {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K]
    {D : MinimalTypeData K} {L : NamedChain.Levels D} {d : NamedChain.Descriptor D L.κ}
    (s : NamedChain.Seed L d) {μ : Cardinal.{u}}
    (ex : ∀ n, ∃ hμ : μ ∈ (s.chain.C n).W.eligible, NamedChain.Exact (s.chain.C n) μ hμ)
    (step : NamedChain.OneStep s μ) : Nonempty (NamedChainAt K D μ) := by
  have hsub : Subsingleton (Fin s.p.n) := s.singleton.symm ▸ (inferInstance : Subsingleton (Fin 1))
  refine ⟨⟨s.W, s.r, s.chain, fun n => (ex n).choose, fun n => (ex n).choose_spec,
    s.nameLabel, @s.copy, @s.copy_strong, ?_, @s.copy_mark, (finCongr s.singleton).symm 0,
    ?_, step⟩⟩
  · intro ν hν X
    simpa using D.Delta_strong _ _ (Language.Embedding.refl K.τ _) (s.copy X) D.inM0
      ((s.C.W.asSystem hν X).inK ⟨∅⟩) (s.copy_strong X) D.Delta_base
  · intro X i _
    obtain ⟨j, _, hj⟩ := CubeScheme.root_fresh s.iter s.newEntry X
    have he := (s.p.arity _ X).injective (hsub.elim (s.p.arity _ X j) (s.p.arity _ X i))
    exact he ▸ hj

/-- **The named marked constructions at a uniform level (Theorem 10.9).** There is `λ > λ₀`,
chosen uniformly before any pair, such that every proper strong pointed pair of size `λ` with
unchanged points yields the named marked constructions `C_n` at `λ`. -/
theorem infra_10_9_named_chain (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ lsNumber K ≤ lam ∧
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy →
        Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        ¬ Function.Surjective f →
        Nonempty (NamedChainAt K D lam) := by
  classical
  obtain ⟨L, cover⟩ := NamedChain.exists_levels D hD hD0
  let seed := fun d : {d : NamedChain.Descriptor D L.κ // NamedChain.Anchored L d} =>
    Classical.choice (NamedChain.exists_seed L d.1 d.2 hD0)
  obtain ⟨μ, hμ, common⟩ := NamedChain.uniform L seed
  refine ⟨μ, L.above.trans_le (L.tail μ hμ), (L.closed μ hμ).closedLevel.ls_lt.le, ?_⟩
  intro A B f hf hc hA hB hP hproper
  obtain ⟨a, ha⟩ : ∃ a, ∀ x, f x ≠ a := by
    simpa [Function.Surjective] using hproper
  obtain ⟨d, hd⟩ := cover A B f a (hA ▸ hμ) hf ha
  exact chainAt_of_seed (seed d) (common d).1 ((common d).2 A B f a hd hf hc hA hB hP)

end
end AEC
end

/-! ### From infra_10_9_tower -/
section
/-!
- result: Theorem 10.9 (Large point sets)
- source: source/openai-tex/build/sections/10-geometry.tex:427-434
- step: Above a pointed model of size μ there is one of size μ with more than λ points.
- excerpt: The type $p^{N}$ over $N$ is nonalgebraic, so realizing it repeatedly in a continuous
  chain of extensions at the level μ adds new points of $P$.
- note: the last step of the paper's contradiction compares the colimit, whose point set has size
  at most λ, with a pointed model of the same size and the same copy diagram whose point set is
  larger. This file builds that second model: a continuous chain of length `λ⁺ ≤ μ` on the
  fixed carrier of size `μ`, each successor stage realizing `p₀` over the carried copy of `M₀`
  outside the previous stage (`infra_10_6_pB_seed`), unions at limits (Definition 1.1).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

namespace Tower109

variable {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K} {μ : Cardinal.{u}}

/-- A stage of the tower: a structure on the fixed carrier of size `μ` and the carried copy of
`M₀`. -/
abbrev Stage (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K) (μ : Cardinal.{u}) : Type u :=
  K.τ.Structure (TCar μ) × (D.M0.carrier → TCar μ)

/-- The stage is a model of `K` and its carried copy is a strong embedding of `M₀`. -/
def Valid (st : Stage K D μ) : Prop :=
  K.Mem (TM K st.1) ∧ ∃ c : Language.Embedding K.τ D.M0.carrier (TM K st.1).carrier,
    ⇑c = st.2 ∧ K.Strong c

/-- A strong map of stages carrying the copy. -/
def Map (st st' : Stage K D μ) (f : TCar μ → TCar μ) : Prop :=
  SR K st.1 st'.1 f ∧ f ∘ st.2 = st'.2

/-- Composition "first `f`, then `g`". -/
abbrev compM (f g : TCar μ → TCar μ) : TCar μ → TCar μ := g ∘ f

theorem map_comp {s t w : Stage K D μ} {f g : TCar μ → TCar μ} (h : Map s t f)
    (h' : Map t w g) : Map s w (compM f g) :=
  ⟨Chain102.SR.comp h.1 h'.1, by rw [compM, Function.comp_assoc, h.2, h'.2]⟩

theorem map_id {s : Stage K D μ} (hs : Valid s) : Map s s id :=
  ⟨Chain102.SR.id hs.1, rfl⟩

/-- Limit stage: the union of the models (Definition 1.1), carrying the copy of the first
stage. -/
theorem stage_limit [CategoricalInUnboundedlyMany K] (hL : LamClosedLevel K μ) (κ : Ordinal.{u})
    (hκ0 : κ ≠ 0) (hκ : κ ≤ μ.ord) (G : ∀ i, i < κ → Stage K D μ)
    (Mf : ∀ i j, i < κ → j < κ → TCar μ → TCar μ) (hV : ∀ i hi, Valid (G i hi))
    (hM : ∀ i j hi hj, i ≤ j → Map (G i hi) (G j hj) (Mf i j hi hj))
    (hcomp : ∀ i j l hi hj hl, i ≤ j → j ≤ l →
      Mf i l hi hl = compM (Mf i j hi hj) (Mf j l hj hl)) :
    ∃ (F : Stage K D μ) (f : ∀ i, i < κ → TCar μ → TCar μ), Valid F ∧
      (∀ i hi, Map (G i hi) F (f i hi)) ∧
      ∀ i j hi hj, i ≤ j → compM (Mf i j hi hj) (f j hj) = f i hi := by
  have h0 : (0 : Ordinal) < κ := pos_iff_ne_zero.2 hκ0
  obtain ⟨s', u, hs', hSR, hcoh, -, -⟩ := Chain102.union_on_carrier hL κ hκ0 hκ
    (fun i hi => (G i hi).1) Mf (fun i hi => (hV i hi).1)
    (fun i j hi hj hij => (hM i j hi hj hij).1) hcomp
  obtain ⟨c0, hc0, hc0s⟩ := (hV 0 h0).2
  obtain ⟨E, hE, hEs⟩ := hSR 0 h0
  refine ⟨(s', u 0 h0 ∘ (G 0 h0).2), u, ⟨hs', E.comp c0, ?_, K.strong_trans _ _ hc0s hEs⟩,
    fun i hi => ⟨hSR i hi, ?_⟩, hcoh⟩
  · funext x
    show E (c0 x) = u 0 h0 ((G 0 h0).2 x)
    rw [hE, hc0]
  · show u i hi ∘ (G i hi).2 = u 0 h0 ∘ (G 0 h0).2
    rw [← (hM 0 i h0 hi (zero_le : (0 : Ordinal) ≤ i)).2, ← Function.comp_assoc]
    exact congrArg (· ∘ (G 0 h0).2) (hcoh 0 i h0 hi (zero_le : (0 : Ordinal) ≤ i))

def OV (s : Option (Stage K D μ)) : Prop := ∃ F, s = some F ∧ Valid F

def OMap (s t : Option (Stage K D μ)) (f : TCar μ → TCar μ) : Prop :=
  ∃ F F', s = some F ∧ t = some F' ∧ Map F F' f

/-- Arrows of the recursion: validity of the target forces validity of the source and a map. -/
def Arr (s t : Option (Stage K D μ)) (f : TCar μ → TCar μ) : Prop := OV t → OV s ∧ OMap s t f

theorem arr_id (s : Option (Stage K D μ)) : Arr s s id := by
  rintro ⟨F, rfl, hF⟩
  exact ⟨⟨F, rfl, hF⟩, F, F, rfl, rfl, map_id hF⟩

theorem arr_comp {s t w : Option (Stage K D μ)} {f g : TCar μ → TCar μ} (h1 : Arr s t f)
    (h2 : Arr t w g) : Arr s w (compM f g) := by
  intro hw
  obtain ⟨ht, F', F'', rfl, rfl, hm2⟩ := h2 hw
  obtain ⟨hs, F, F'2, rfl, hF', hm1⟩ := h1 ht
  cases hF'
  exact ⟨hs, F, F'', rfl, rfl, map_comp hm1 hm2⟩

theorem getD_of_eq {s : Option (Stage K D μ)} {F F0 : Stage K D μ} (h : s = some F) :
    s.getD F0 = F := by rw [h]; rfl

theorem choose_valid {β : Sort*} {P : Stage K D μ → β → Prop}
    (h : ∃ F : Stage K D μ, ∃ f : β, Valid F ∧ P F f) : Valid (Classical.choose h) :=
  (Classical.choose_spec (Classical.choose_spec h)).1

theorem choose_maps {κ : Ordinal.{u}} {G : ∀ i, i < κ → Stage K D μ}
    {Mf : ∀ i j, i < κ → j < κ → TCar μ → TCar μ}
    (h : ∃ (F : Stage K D μ) (f : ∀ i, i < κ → TCar μ → TCar μ), Valid F ∧
      (∀ i hi, Map (G i hi) F (f i hi)) ∧
      ∀ i j hi hj, i ≤ j → compM (Mf i j hi hj) (f j hj) = f i hi) :
    (∀ i hi, Map (G i hi) (Classical.choose h) (Classical.choose (Classical.choose_spec h) i hi)) ∧
    ∀ i j hi hj, i ≤ j → compM (Mf i j hi hj) (Classical.choose (Classical.choose_spec h) j hj) =
      Classical.choose (Classical.choose_spec h) i hi :=
  (Classical.choose_spec (Classical.choose_spec h)).2

end Tower109

/-- Transfinite construction of a continuous chain of length `δ ≤ μ` of models of size `μ`
carrying a copy of `M₀`: any successor rule `step`, unions at limits. -/
theorem infra_10_9_tower_chain (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) {μ : Cardinal.{u}} (hL : LamClosedLevel K μ)
    (δ : Ordinal.{u}) (hδ : δ ≤ μ.ord) (F0 : Tower109.Stage K D μ) (h0 : Tower109.Valid F0)
    (Good : Ordinal.{u} → Tower109.Stage K D μ → Tower109.Stage K D μ → (TCar μ → TCar μ) → Prop)
    (step : ∀ j, j < δ → ∀ F : Tower109.Stage K D μ, Tower109.Valid F →
      ∃ (F' : Tower109.Stage K D μ) (e : TCar μ → TCar μ),
        Tower109.Valid F' ∧ Tower109.Map F F' e ∧ Good j F F' e) :
    ∃ (F : Ordinal.{u} → Tower109.Stage K D μ) (e : Ordinal.{u} → Ordinal.{u} → TCar μ → TCar μ),
      F 0 = F0 ∧ (∀ j, j ≤ δ → Tower109.Valid (F j)) ∧
      (∀ j k, j < k → k ≤ δ → Tower109.Map (F j) (F k) (e j k)) ∧
      (∀ j k l, j < k → k < l → l ≤ δ → ∀ x, e k l (e j k x) = e j l x) ∧
      ∀ j, j < δ → Good j (F j) (F (j + 1)) (e j (j + 1)) := by
  classical
  have hTne : Nonempty (TCar μ) := by
    rw [Ordinal.nonempty_toType_iff]
    intro h; rw [Cardinal.ord_eq_zero] at h; rw [h] at hL; exact absurd hL.1 (by simp)
  obtain ⟨x0⟩ := hTne
  let S := Option (Tower109.Stage K D μ)
  let M := TCar μ → TCar μ
  let ι := Set.Iic δ
  let sop : ι → S → S × M := fun β s =>
    if h : ∃ F, s = some F ∧ Tower109.Valid F ∧ β.1 < δ then
      (some (Classical.choose (step β.1 (Classical.choose_spec h).2.2 (Classical.choose h)
        (Classical.choose_spec h).2.1)),
       Classical.choose (Classical.choose_spec (step β.1 (Classical.choose_spec h).2.2
          (Classical.choose h) (Classical.choose_spec h).2.1)))
    else (none, id)
  let junk : M := fun _ => x0
  let lop : (k : ι) → (Set.Iio k → S) → (Set.Iio k → Set.Iio k → M) → S × (Set.Iio k → M) :=
    fun k cf mf =>
      if h : (∀ j, Tower109.OV (cf j)) ∧
          (∀ i j, i ≤ j → Tower109.OMap (cf i) (cf j) (mf i j)) ∧
          (∀ i j l, i ≤ j → j ≤ l → mf i l = Tower109.compM (mf i j) (mf j l)) ∧ k.1 ≠ 0 then
        have hex := Tower109.stage_limit (D := D) hL k.1 h.2.2.2 (k.2.trans hδ)
          (fun i hi => (cf ⟨⟨i, hi.le.trans k.2⟩, hi⟩).getD F0)
          (fun i j hi hj => mf ⟨⟨i, hi.le.trans k.2⟩, hi⟩ ⟨⟨j, hj.le.trans k.2⟩, hj⟩)
          (fun i hi => by
            obtain ⟨F, hF, hv⟩ := h.1 ⟨⟨i, hi.le.trans k.2⟩, hi⟩
            rw [Tower109.getD_of_eq hF]; exact hv)
          (fun i j hi hj hij => by
            obtain ⟨F, F', hF, hF', hm⟩ :=
              h.2.1 ⟨⟨i, hi.le.trans k.2⟩, hi⟩ ⟨⟨j, hj.le.trans k.2⟩, hj⟩ hij
            rw [Tower109.getD_of_eq hF, Tower109.getD_of_eq hF']; exact hm)
          (fun i j l hi hj hl hij hjl => h.2.2.1 _ _ _ hij hjl)
        (some (Classical.choose hex), fun j => Classical.choose (Classical.choose_spec hex) j.1.1 j.2)
      else (none, fun _ => junk)
  have hsop : ∀ β s, Tower109.Arr s (sop β s).1 (sop β s).2 := by
    intro β s
    by_cases h : ∃ F, s = some F ∧ Tower109.Valid F ∧ β.1 < δ
    · simp only [sop, dite_eq_left h]
      have hs := Classical.choose_spec (step β.1 (Classical.choose_spec h).2.2 (Classical.choose h)
        (Classical.choose_spec h).2.1)
      obtain ⟨hv, hm, -⟩ := Classical.choose_spec hs
      intro _
      exact ⟨⟨_, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩, _, _,
        (Classical.choose_spec h).1, rfl, hm⟩
    · simp only [sop, dite_eq_right h]
      rintro ⟨F, hF, -⟩; cases hF
  have hlop : ∀ (k : ι), ¬ IsMin k → (¬ ∃ β, β ⋖ k) →
      ∀ (cf : Set.Iio k → S) (mf : Set.Iio k → Set.Iio k → M),
      (∀ i j, i ≤ j → Tower109.Arr (cf i) (cf j) (mf i j)) → (∀ i, mf i i = id) →
      (∀ i j l, i ≤ j → j ≤ l → mf i l = Tower109.compM (mf i j) (mf j l)) →
      (∀ j, Tower109.Arr (cf j) (lop k cf mf).1 ((lop k cf mf).2 j)) ∧
      (∀ i j, i ≤ j → Tower109.compM (mf i j) ((lop k cf mf).2 j) = (lop k cf mf).2 i) := by
    intro k hk hs cf mf harr hid hcomp
    by_cases h : (∀ j, Tower109.OV (cf j)) ∧
        (∀ i j, i ≤ j → Tower109.OMap (cf i) (cf j) (mf i j)) ∧
        (∀ i j l, i ≤ j → j ≤ l → mf i l = Tower109.compM (mf i j) (mf j l)) ∧ k.1 ≠ 0
    · simp only [lop, dite_eq_left h]
      refine ⟨fun j _ => ⟨h.1 j, ?_⟩,
        fun i j hij => (Tower109.choose_maps _).2 i.1.1 j.1.1 i.2 j.2 hij⟩
      obtain ⟨F, hF, -⟩ := h.1 j
      refine ⟨F, _, hF, rfl, ?_⟩
      rw [← Tower109.getD_of_eq (F0 := F0) hF]
      exact (Tower109.choose_maps _).1 j.1.1 j.2
    · simp only [lop, dite_eq_right h]
      exact ⟨fun j hv => (by obtain ⟨F, hF, -⟩ := hv; cases hF), fun i j _ => rfl⟩
  have hEng := infra_78_coherent_chain_engine (some F0) id Tower109.compM sop lop
    Tower109.Arr Tower109.arr_id (fun h1 h2 => Tower109.arr_comp h1 h2) (fun _ => rfl)
    (fun _ _ _ => rfl) hsop hlop
  set c := infra_78_engineObj (some F0) id Tower109.compM sop lop with hc
  set m := infra_78_engineMap (some F0) id Tower109.compM sop lop with hm
  obtain ⟨hA, hI, hC⟩ := hEng
  have hval : ∀ k, Tower109.OV (c k) := by
    intro k
    induction k using WellFoundedLT.induction with
    | _ k IH =>
    by_cases hs : ∃ β, β ⋖ k
    · obtain ⟨β, hβ⟩ := hs
      have h1 := (infra_78_engine_succ_eq (some F0) id Tower109.compM sop lop hβ).1
      rw [← hc] at h1
      obtain ⟨F, hF, hv⟩ := IH β hβ.lt
      have hcond : ∃ F, c β = some F ∧ Tower109.Valid F ∧ β.1 < δ :=
        ⟨F, hF, hv, lt_of_lt_of_le (show β.1 < k.1 from hβ.lt) k.2⟩
      rw [h1]
      simp only [sop, dite_eq_left hcond]
      exact ⟨_, rfl, (Classical.choose_spec (Classical.choose_spec (step β.1
        (Classical.choose_spec hcond).2.2 (Classical.choose hcond)
        (Classical.choose_spec hcond).2.1))).1⟩
    by_cases hmin : IsMin k
    · have h1 := (infra_78_engine_min_eq (some F0) id Tower109.compM sop lop hmin).1
      rw [← hc] at h1
      exact ⟨F0, h1, h0⟩
    · have h1 := (infra_78_engine_lim_eq (some F0) id Tower109.compM sop lop hmin hs).1
      rw [← hc, ← hm] at h1
      have hk0 : k.1 ≠ 0 := by
        intro h0'
        apply hmin
        intro b _
        show k.1 ≤ b.1
        rw [h0']; exact (zero_le : (0 : Ordinal) ≤ b.1)
      have hcond : (∀ j : Set.Iio k, Tower109.OV (c j.1)) ∧
          (∀ i j : Set.Iio k, i ≤ j → Tower109.OMap (c i.1) (c j.1) (m i.1 j.1)) ∧
          (∀ i j l : Set.Iio k, i ≤ j → j ≤ l →
            m i.1 l.1 = Tower109.compM (m i.1 j.1) (m j.1 l.1)) ∧ k.1 ≠ 0 :=
        ⟨fun j => IH j.1 j.2, fun i j hij => (hA i.1 j.1 hij (IH j.1 j.2)).2,
          fun i j l hij hjl => hC i.1 j.1 l.1 hij hjl, hk0⟩
      rw [h1]
      simp only [lop, dite_eq_left hcond]
      refine ⟨_, rfl, ?_⟩
      exact Tower109.choose_valid _
  let Fo : Ordinal.{u} → Tower109.Stage K D μ := fun j =>
    if h : j ≤ δ then (c ⟨j, h⟩).getD F0 else F0
  let eo : Ordinal.{u} → Ordinal.{u} → TCar μ → TCar μ := fun j k =>
    if h : j ≤ δ ∧ k ≤ δ then m ⟨j, h.1⟩ ⟨k, h.2⟩ else id
  have h0δ : (0 : Ordinal) ≤ δ := (zero_le : (0 : Ordinal) ≤ δ)
  refine ⟨Fo, eo, ?_, ?_, ?_, ?_, ?_⟩
  · have hmin0 : IsMin (⟨0, h0δ⟩ : ι) := fun b _ => (zero_le : (0 : Ordinal) ≤ b.1)
    have h1 := (infra_78_engine_min_eq (some F0) id Tower109.compM sop lop hmin0).1
    rw [← hc] at h1
    simp only [Fo, dite_eq_left h0δ]
    rw [Tower109.getD_of_eq h1]
  · intro j hj
    simp only [Fo, dite_eq_left hj]
    obtain ⟨F, hF, hv⟩ := hval ⟨j, hj⟩
    rw [Tower109.getD_of_eq hF]; exact hv
  · intro j k hjk hk
    have hj : j ≤ δ := hjk.le.trans hk
    simp only [Fo, eo, dite_eq_left hj, dite_eq_left hk, dite_eq_left (And.intro hj hk)]
    obtain ⟨-, F, F', hF, hF', hmap⟩ := hA ⟨j, hj⟩ ⟨k, hk⟩ (show j ≤ k from hjk.le) (hval _)
    rw [Tower109.getD_of_eq hF, Tower109.getD_of_eq hF']; exact hmap
  · intro j k l hjk hkl hl
    have hk : k ≤ δ := hkl.le.trans hl
    have hj : j ≤ δ := hjk.le.trans hk
    have hjl := hC ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩ (show j ≤ k from hjk.le) (show k ≤ l from hkl.le)
    simp only [eo, dite_eq_left (And.intro hj hk), dite_eq_left (And.intro hk hl),
      dite_eq_left (And.intro hj hl)]
    rw [hjl]
    exact fun x => rfl
  · intro j hj
    have hj1 : j + 1 ≤ δ := Order.add_one_le_of_lt hj
    let β : ι := ⟨j, hj.le⟩
    let kk : ι := ⟨j + 1, hj1⟩
    have hβk : β ⋖ kk := by
      refine ⟨show j < j + 1 from Order.lt_add_one_iff.2 le_rfl, fun x h1 h2 => ?_⟩
      have h1' : j < x.1 := h1
      have h2' : x.1 < j + 1 := h2
      exact absurd (Order.lt_add_one_iff.1 h2') (not_le.2 h1')
    obtain ⟨hs1, hs2⟩ := infra_78_engine_succ_eq (some F0) id Tower109.compM sop lop hβk
    rw [← hc] at hs1
    simp only [← hc, ← hm] at hs2
    obtain ⟨F, hF, hv⟩ := hval β
    have hcond : ∃ F, c β = some F ∧ Tower109.Valid F ∧ β.1 < δ := ⟨F, hF, hv, hj⟩
    simp only [Fo, eo, dite_eq_left hj.le, dite_eq_left hj1, dite_eq_left (And.intro hj.le hj1)]
    change Good j ((c β).getD F0) ((c kk).getD F0) (m β kk)
    rw [hs1, hs2 β, ite_eq_left hβk.lt, hI β]
    simp only [sop, dite_eq_left hcond]
    rw [Tower109.getD_of_eq (Classical.choose_spec hcond).1]
    exact (Classical.choose_spec (Classical.choose_spec (step β.1
      (Classical.choose_spec hcond).2.2 (Classical.choose hcond)
      (Classical.choose_spec hcond).2.1))).2.2

/-- A realization of `p₀` over the copy is a point of `P`: a Löwenheim–Skolem hull of size `λ₀`
of the copy and the point is a witnessing section. -/
theorem infra_10_9_point_of_realizes {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
    (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) (hinf0 : ℵ₀ ≤ D.lam0)
    (A : PointedModel K D) {x : A.M.carrier} (hrealA : D.realizes A.M A.copy x) :
    InPointSet D A.M A.copy x := by
  classical
  have hMemA : K.Mem A.M := K.strong_mem_cod A.copy A.copy_strong
  have hprodA : D.productCopies A.M A.copy [x] := (D.singleton A.M A.copy x).mpr hrealA
  let gen : Set A.M.carrier := Set.range A.copy ∪ {x}
  have hgen : #gen ≤ D.lam0 := by
    have hrange : #(Set.range A.copy) ≤ D.lam0 := by
      have hmk : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
      exact mk_range_le.trans (le_of_eq hmk)
    have hsing : #({x} : Set A.M.carrier) ≤ D.lam0 := by
      rw [mk_singleton]
      exact one_le_aleph0.trans hinf0
    calc #gen ≤ #(Set.range A.copy) + #({x} : Set A.M.carrier) := mk_union_le _ _
      _ ≤ D.lam0 + D.lam0 := add_le_add hrange hsing
      _ = D.lam0 := add_eq_self hinf0
  have hAle : D.lam0 ≤ Model.card A.M := by
    have hmk : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
    have hle : #D.M0.carrier ≤ #A.M.carrier := mk_le_of_injective A.copy.injective
    simpa [Model.card] using (hmk.symm.trans_le hle)
  obtain ⟨A0, i, hA0, hi, hcard0, hcov⟩ :=
    exists_strong_hull_exact_card K D.lam0 hls0 hinf0 A.M hMemA hAle gen hgen
  have hcopyimg : ∀ z, ∃ w, i w = A.copy z :=
    fun z => hcov (A.copy z) (Set.mem_union_left {x} (Set.mem_range_self z))
  obtain ⟨x0, hx0⟩ : ∃ x0, i x0 = x :=
    hcov x (Set.mem_union_right (Set.range A.copy) (Set.mem_singleton x))
  let copy0 := factorEmbedding A.copy i hcopyimg
  have hcopy0 : K.Strong copy0 :=
    strong_factorEmbedding A.copy i A.copy_strong hi hcopyimg
  have hcomp0 : i.comp copy0 = A.copy := factorEmbedding_comp A.copy i hcopyimg
  have hprod0 : D.productCopies A0 copy0 [x0] := by
    have hthere : D.productCopies A.M (i.comp copy0) (List.map i [x0]) := by
      simpa [hcomp0, hx0, List.map_cons, List.map_nil] using hprodA
    exact (hD.map_strong A0 A.M copy0 i [x0] hA0 hMemA hcopy0 hi).mpr hthere
  have hreal0 : D.realizes A0 copy0 x0 := (D.singleton A0 copy0 x0).mp hprod0
  exact ⟨A0, copy0, i, x0, hA0, hcopy0, hi, hcard0, hcomp0, hx0, hreal0⟩

/-- **Tower (Theorem 10.9, last step).** Above a pointed model `N` of size `μ` (a sufficiently
closed level above `λ`) there is a strong copy-preserving extension of size `μ` whose point set
has more than `λ` elements: a continuous chain of length `λ⁺ ≤ μ` realizing `p₀` anew over the
carried copy of `M₀` at every successor step. -/
theorem infra_10_9_tower (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) {lam μ : Cardinal.{u}}
    (hlam : D.lam0 < lam) (hμ : LamClosedLevel K μ) (hlamμ : lam < μ)
    (N : PointedModel K D) (hN : Model.card N.M = μ) :
    ∃ (M : PointedModel K D) (g : Language.Embedding K.τ N.M.carrier M.M.carrier),
      K.Strong g ∧ g.comp N.copy = M.copy ∧ Model.card M.M = μ ∧
      lam < #{x | InPointSet D M.M M.copy x} := by
  classical
  have hinf0 : ℵ₀ ≤ D.lam0 := hD0.1.le
  have hls0 : lsNumber K ≤ D.lam0 := hD0.closedLevel.ls_lt.le
  have hlμ : D.lam0 < μ := hlam.trans hlamμ
  have hlinf : ℵ₀ ≤ lam := hinf0.trans hlam.le
  have hcardT : ∀ s : K.τ.Structure (TCar μ), Model.card (TM K s) = μ := fun s =>
    Cardinal.mk_ord_toType μ
  have hNmem : K.Mem N.M := K.strong_mem_cod N.copy N.copy_strong
  -- the starting stage: `N` transported to the fixed carrier
  let φ0 : N.M.carrier ≃ TCar μ :=
    Classical.choice (Cardinal.eq.1 (hN.trans (Cardinal.mk_ord_toType μ).symm))
  let _ : K.τ.Structure N.M.carrier := N.M.str
  let s0 : K.τ.Structure (TCar μ) := φ0.inducedStructure
  let ψ0 : N.M.carrier ≃[K.τ] (TM K s0).carrier := φ0.inducedStructureEquiv
  have hM0 : K.Mem (TM K s0) := K.iso_closed ⟨ψ0⟩ hNmem
  have hψ0 : K.Strong ψ0.toEmbedding := strong_of_equiv K ψ0 hNmem
  let F0 : Tower109.Stage K D μ := (s0, ⇑(ψ0.toEmbedding.comp N.copy))
  have hF0v : Tower109.Valid F0 :=
    ⟨hM0, ψ0.toEmbedding.comp N.copy, rfl, K.strong_trans _ _ N.copy_strong hψ0⟩
  -- successor stages realize `p₀` over the carried copy, outside the previous stage
  let Good : Ordinal.{u} → Tower109.Stage K D μ → Tower109.Stage K D μ →
      (TCar μ → TCar μ) → Prop := fun _ _ F' e =>
    ∃ b : TCar μ, (∀ y, e y ≠ b) ∧
      ∀ c : Language.Embedding K.τ D.M0.carrier (TM K F'.1).carrier, ⇑c = F'.2 →
        D.realizes (TM K F'.1) c b
  have step : ∀ j, j < (Order.succ lam).ord → ∀ F : Tower109.Stage K D μ, Tower109.Valid F →
      ∃ (F' : Tower109.Stage K D μ) (e : TCar μ → TCar μ),
        Tower109.Valid F' ∧ Tower109.Map F F' e ∧ Good j F F' e := by
    intro j _ F hF
    obtain ⟨hFm, c, hc, hcs⟩ := hF
    obtain ⟨H, g, b, hH, hg, hHc, hout, hreal⟩ :=
      infra_10_6_pB_seed K D hD hD0 μ hμ hlμ (TM K F.1) c hFm hcs (hcardT F.1)
    let φ : H.carrier ≃ TCar μ :=
      Classical.choice (Cardinal.eq.1 (hHc.trans (Cardinal.mk_ord_toType μ).symm))
    let _ : K.τ.Structure H.carrier := H.str
    let sH : K.τ.Structure (TCar μ) := φ.inducedStructure
    let ψ : H.carrier ≃[K.τ] (TM K sH).carrier := φ.inducedStructureEquiv
    have hHm : K.Mem (TM K sH) := K.iso_closed ⟨ψ⟩ hH
    have hψ : K.Strong ψ.toEmbedding := strong_of_equiv K ψ hH
    let G : Language.Embedding K.τ (TM K F.1).carrier (TM K sH).carrier := ψ.toEmbedding.comp g
    have hG : K.Strong G := K.strong_trans _ _ hg hψ
    refine ⟨(sH, ⇑(G.comp c)), ⇑G, ⟨hHm, G.comp c, rfl, K.strong_trans _ _ hcs hG⟩,
      ⟨⟨G, rfl, hG⟩, ?_⟩, ψ b, ?_, ?_⟩
    · rw [← hc]; rfl
    · intro y hy
      exact hout y (ψ.injective hy)
    · intro c' hc'
      have hcc : c' = ψ.toEmbedding.comp (g.comp c) := DFunLike.coe_injective hc'
      subst hcc
      exact (D.realizes_strong hD (g.comp c) ψ.toEmbedding hH hHm (K.strong_trans _ _ hcs hg)
        hψ b).mpr hreal
  -- the chain of length `λ⁺ ≤ μ`
  let δ : Ordinal.{u} := (Order.succ lam).ord
  have hδμ : δ ≤ μ.ord := Cardinal.ord_le_ord.2 (Order.succ_le_of_lt hlamμ)
  have hδlim : Order.IsSuccLimit δ :=
    Cardinal.isSuccLimit_ord (hlinf.trans (Order.le_succ lam))
  have h0δ : (0 : Ordinal) < δ := hδlim.bot_lt
  obtain ⟨F, e, hF0, hV, hMap, hcomp, hGood⟩ :=
    infra_10_9_tower_chain K D hμ δ hδμ F0 hF0v Good step
  have hm0 := hMap 0 δ h0δ le_rfl
  rw [hF0] at hm0
  obtain ⟨⟨E, hE, hEs⟩, hdec0⟩ := hm0
  let Gm : Language.Embedding K.τ N.M.carrier (TM K (F δ).1).carrier := E.comp ψ0.toEmbedding
  have hGs : K.Strong Gm := K.strong_trans _ _ hψ0 hEs
  have hVδ := hV δ le_rfl
  let M : PointedModel K D :=
    { M := TM K (F δ).1
      copy := Gm.comp N.copy
      copy_strong := K.strong_trans _ _ N.copy_strong hGs
      hasDiagram := D.Delta_strong N.M _ N.copy Gm hNmem hVδ.1 hGs N.hasDiagram }
  refine ⟨M, Gm, hGs, rfl, hcardT _, ?_⟩
  choose b hbout hbreal using hGood
  -- the new realizations survive as points of the top stage
  have hpt : ∀ j (hj : j < δ), InPointSet D M.M M.copy (e (j + 1) δ (b j hj)) := by
    intro j hj
    have hj1 : j + 1 < δ := hδlim.add_one_lt hj
    obtain ⟨⟨E', hE', hE's⟩, hdec⟩ := hMap (j + 1) δ hj1 le_rfl
    obtain ⟨hVm, c, hc, hcs⟩ := hV (j + 1) hj1.le
    have hr' := (D.realizes_strong hD c E' hVm hVδ.1 hcs hE's (b j hj)).mpr (hbreal j hj c hc)
    have hcopyeq : E'.comp c = M.copy := by
      apply DFunLike.coe_injective
      show ⇑E' ∘ ⇑c = ⇑E ∘ ⇑(ψ0.toEmbedding.comp N.copy)
      rw [hE', hc]
      refine hdec.trans (hdec0.symm.trans ?_)
      rw [hE]
      rfl
    rw [hcopyeq, hE'] at hr'
    exact infra_10_9_point_of_realizes hD hls0 hinf0 M hr'
  -- distinct stages give distinct points
  have hinj : ∀ j k (hj : j < δ) (hk : k < δ), j < k →
      e (j + 1) δ (b j hj) ≠ e (k + 1) δ (b k hk) := by
    intro j k hj hk hjk heq
    have hk1 : k + 1 < δ := hδlim.add_one_lt hk
    have hjk' : j + 1 ≤ k := Order.add_one_le_of_lt hjk
    have hjk1 : j + 1 < k + 1 := Order.lt_add_one_iff.2 hjk'
    rw [← hcomp (j + 1) (k + 1) δ hjk1 hk1 le_rfl] at heq
    have heq' := Chain102.SR.injective (hMap (k + 1) δ hk1 le_rfl).1 heq
    rcases hjk'.lt_or_eq with hlt | hEq
    · refine hbout k hk (e (j + 1) k (b j hj)) ?_
      rw [hcomp _ _ _ hlt (Order.lt_add_one_iff.2 le_rfl) hk1.le]
      exact heq'
    · refine hbout k hk (b j hj) ?_
      rw [hEq] at heq'
      exact heq'
  let f : δ.ToType → {x | InPointSet D M.M M.copy x} := fun t =>
    ⟨e (Ordinal.typein (α := δ.ToType) (· < ·) t + 1) δ (b _ (Ordinal.typein_lt_self t)),
      hpt _ _⟩
  have hf : Function.Injective f := by
    intro t t' htt
    have hv := congrArg Subtype.val htt
    by_contra hne
    have hne' : Ordinal.typein (α := δ.ToType) (· < ·) t ≠
        Ordinal.typein (α := δ.ToType) (· < ·) t' := fun h =>
      hne ((Ordinal.typein_inj _).1 h)
    rcases lt_or_gt_of_ne hne' with h | h
    · exact hinj _ _ _ _ h hv
    · exact hinj _ _ _ _ h hv.symm
  have hle := Cardinal.mk_le_of_injective hf
  rw [Cardinal.mk_toType, Cardinal.card_ord] at hle
  exact (Order.lt_succ lam).trans_le hle

end
end AEC
end

/-! ### From infra_10_9_cube_level -/
section
/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:518-523
- step: For each n < ω choose an object $ J_{n} ∈ C_{n}. $ For every s ⊆ {1,..., n} choose an
  isomorphism $ e_{n,s}: J_{|s|} \longrightarrow P_{s} J_{n} $ such that these maps commute with all
  further face projections ...
- note: the data of the marked constructions `C_n` at the chosen level `λ` that the coherent
  systems use (`CubeLevel`).
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **The marked constructions at one level `λ` (Theorem 10.9, text.md 150–158).** These are the facts
about the objects of `C_n` at `λ` that the construction of the coherent systems `e_{n,s}` uses.

* `Obj n`, `faces`: the `C_n` objects at `λ` and their face families. All vertices have size `λ`.
* Marks: `occ X i` is the `i`-th mark of `X`, an occurrence at a vertex. Its label is the pair of
  its vertex and its `kind`, and labels are injective (`mark_ext`). For the iterated construction the
  kinds are the root names and the components of the axis marks. A name sits at every vertex, and
  the axis-`k` mark sits at the vertices whose least axis is `k`.
* `extend` is **Theorem 9.8** at `λ`. A boundary isomorphism `∂X ≅ ∂Y` that carries the proper marks
  label by label extends to a face isomorphism `X ≅ Y` that carries all marks.
* `restrict` is **Theorem 9.3**, retained axes. Retaining the axes listed by `u` gives a `C_m`
  object `P_u X`. Its marks are the marks of `X` located in that face, with the vertex read through
  `u`.
* `rootCopy`: the distinguished copy of `M₀` is part of the fixed names of the pointed scheme. These
  are marks of kind `nameKind a` at the root.
* `points`: "the P-points in the top of every `C_n` object are precisely those in its root."
* `axisKind`: one component of the axis mark. A one-axis object has it at its top vertex. In a
  two-axis object the marks of axes `0` and `1` are different in the top: "its new mark lies in the
  root of its upper one-axis layer, whereas the old mark is the nonalgebraic mark of that layer and
  is outside its root." -/
structure CubeLevel (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K) (lam : Cardinal.{u}) where
  Obj : ℕ → Type u
  faces : ∀ {n : ℕ}, Obj n → FaceFamily K n
  nonempty : ∀ n, Nonempty (Obj n)
  card_top : ∀ {n : ℕ} (X : Obj n), Model.card ((faces X).obj Set.univ) ≤ lam
  Kind : Type u
  idx : ∀ {n : ℕ}, Obj n → Type u
  occ : ∀ {n : ℕ} (X : Obj n), idx X → Σ s : Set (Fin n), ((faces X).obj s).carrier
  kind : ∀ {n : ℕ} (X : Obj n), idx X → Kind
  mark_ext : ∀ {n : ℕ} (X : Obj n) (i j : idx X),
    (occ X i).1 = (occ X j).1 → kind X i = kind X j → i = j
  extend : ∀ {m : ℕ} (X Y : Obj m) (h : BoundaryMap K (faces X) (faces Y)), IsBoundaryIso h →
    (∀ (i : idx X) (hi : IsProper (occ X i).1), ∃ j : idx Y, kind Y j = kind X i ∧
      occ Y j = ⟨(occ X i).1, h.onFace hi (occ X i).2⟩) →
    (∀ j : idx Y, IsProper (occ Y j).1 →
      ∃ i : idx X, kind X i = kind Y j ∧ (occ X i).1 = (occ Y j).1) →
    ∃ e : (faces X).FaceIso (faces Y),
      (∀ (s : Set (Fin m)) (hs : IsProper s) (x : ((faces X).obj s).carrier),
        e.on s x = h.onFace hs x) ∧
      (∀ i : idx X, ∃ j : idx Y, kind Y j = kind X i ∧
        occ Y j = ⟨(occ X i).1, e.on _ (occ X i).2⟩) ∧
      (∀ j : idx Y, ∃ i : idx X, kind X i = kind Y j ∧ (occ X i).1 = (occ Y j).1)
  restrict : ∀ {m n : ℕ} (X : Obj n) (u : Fin m ↪o Fin n),
    ∃ (Y : Obj m) (ι : (faces Y).FaceIso ((faces X).restrict u)),
      (∀ i : idx Y, ∃ j : idx X, kind X j = kind Y i ∧
        occ X j = ⟨u '' (occ Y i).1, ι.on _ (occ Y i).2⟩) ∧
      (∀ j : idx X, (occ X j).1 ⊆ u '' Set.univ →
        ∃ i : idx Y, kind Y i = kind X j ∧ u '' (occ Y i).1 = (occ X j).1)
  nameKind : D.M0.carrier → Kind
  rootCopy : ∀ {n : ℕ} (X : Obj n), Language.Embedding K.τ D.M0.carrier ((faces X).obj ∅).carrier
  rootCopy_strong : ∀ {n : ℕ} (X : Obj n), K.Strong (rootCopy X)
  rootCopy_delta : ∀ {n : ℕ} (X : Obj n), D.Delta ((faces X).obj ∅) (rootCopy X)
  rootCopy_mark : ∀ {n : ℕ} (X : Obj n) (a : D.M0.carrier),
    ∃ i : idx X, kind X i = nameKind a ∧ occ X i = ⟨∅, rootCopy X a⟩
  points : ∀ {n : ℕ} (X : Obj n) (y : ((faces X).obj Set.univ).carrier),
    InPointSet D ((faces X).obj Set.univ)
      (((faces X).incl (Set.empty_subset _)).comp (rootCopy X)) y →
    ∃ z, (faces X).incl (Set.empty_subset _) z = y
  axisKind : Kind
  axis_mark : ∀ X : Obj 1, ∃ i : idx X, kind X i = axisKind ∧ (occ X i).1 = Set.univ
  axis_distinct : ∀ (X : Obj 2) (i j : idx X), kind X i = axisKind → kind X j = axisKind →
    (occ X i).1 = {0} → (occ X j).1 = {1} → (faces X).top (occ X i) ≠ (faces X).top (occ X j)

end
end AEC
end

/-! ### From infra_10_9_direct_limit -/
section
/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:525-534
- step: Take I of cardinality µ > λ. The ordinary directed colimit in the AEC exists. There are µ
  finite subsets of I, each contributing at most λ elements, and there are µ distinct marks. Thus
  the colimit N has size exactly µ. Preservation and reflection of P give P (N) $ = P (J_{0}), $
  |P (N)| ≤ λ.
- excerpt: The marks corresponding to different indices of I are distinct in this directed system.
  It suffices to inspect a two-axis object. ... Face isomorphisms preserve the marks, so the
  distinction persists under all transition maps. Take I of cardinality µ > λ, where µ is a
  sufficiently closed single-model pointed level. The ordinary directed colimit in the AEC exists:
  a coherent diagram of injective maps is realized as a diagram of inclusions in its direct limit,
  and the directed-union axioms apply. There are µ finite subsets of I, each contributing at most λ
  elements, and there are µ distinct marks. Thus the colimit N has size exactly µ. Every element of
  N comes from one finite vertex. Preservation and reflection of P give P (N) $ = P (J_{0}), $
  |P (N)| ≤ λ. The enumeration of its distinguished $ M_{0} $ retains the fixed stabilized diagram
  ∆ under the strong colimit embeddings.
- note: the colimit step of Theorem 10.9, from the coherent finite systems (`PointedFaceSystem`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

namespace PointedFaceSystem

/-- The face of `Fin m` with the single axis `k`. -/
def pointEmb {m : ℕ} (k : Fin m) : Fin 1 ↪o Fin m :=
  OrderEmbedding.ofStrictMono (fun _ => k) (fun p q h => by
    exact absurd h (by rw [Subsingleton.elim p q]; exact lt_irrefl q))

theorem pointEmb_apply {m : ℕ} (k : Fin m) (p : Fin 1) : pointEmb k p = k := rfl

theorem pointEmb_injective {m : ℕ} : Function.Injective (pointEmb (m := m)) := by
  intro k l h
  have := congrArg (fun u : Fin 1 ↪o Fin m => u 0) h
  simpa [pointEmb_apply] using this

/-- The two-axis face with axes `a < b`. -/
def pairEmb {n : ℕ} (a b : Fin n) (hab : a < b) : Fin 2 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![a, b] (by
    refine Fin.strictMono_iff_lt_succ.mpr ?_
    intro i
    rw [Subsingleton.elim i 0]
    simpa using hab)

/-- The marks of the distinct one-axis faces of every `J_n` are distinct ("face isomorphisms
preserve the marks, so the distinction persists"): factor both faces through a two-axis face. -/
theorem marks_ne {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
    (F : PointedFaceSystem K D) {x : (F.obj 1).M.carrier}
    (hx : ∀ u v : Fin 1 ↪o Fin 2, u ≠ v → F.map u x ≠ F.map v x)
    {n : ℕ} {u v : Fin 1 ↪o Fin n} (huv : u ≠ v) : F.map u x ≠ F.map v x := by
  have hu : u = pointEmb (u 0) := by
    ext p; rw [Subsingleton.elim p 0]; rfl
  have hv : v = pointEmb (v 0) := by
    ext p; rw [Subsingleton.elim p 0]; rfl
  have h0 : u 0 ≠ v 0 := by
    intro h; exact huv (by rw [hu, hv, h])
  have key : ∀ a b : Fin n, a < b →
      F.map (pointEmb a) x ≠ F.map (pointEmb b) x := by
    intro a b hab
    have ha : pointEmb a = (pointEmb (0 : Fin 2)).trans (pairEmb a b hab) := by
      ext p; rfl
    have hb : pointEmb b = (pointEmb (1 : Fin 2)).trans (pairEmb a b hab) := by
      ext p; rfl
    rw [ha, hb, F.map_trans, F.map_trans]
    intro h
    exact hx _ _ (fun h' => by
      have := congrArg (fun w : Fin 1 ↪o Fin 2 => w 0) h'
      simp [pointEmb_apply] at this) ((F.map _).injective h)
  rw [hu, hv]
  rcases lt_or_gt_of_ne h0 with h | h
  · exact key _ _ h
  · exact fun e => key _ _ h e.symm

end PointedFaceSystem

namespace FaceColimit

variable {I : Type u} [LinearOrder I]

/-- The positions of `s` in the increasing list of `t ⊇ s`. -/
noncomputable def pos (s t : Finset I) (h : s ⊆ t) : Fin s.card ↪o Fin t.card :=
  OrderEmbedding.ofStrictMono
    (fun i => (t.orderIsoOfFin rfl).symm ⟨s.orderEmbOfFin rfl i, h (s.orderEmbOfFin_mem rfl i)⟩)
    (fun i j hij => (t.orderIsoOfFin rfl).symm.strictMono (by
      change s.orderEmbOfFin rfl i < s.orderEmbOfFin rfl j
      exact (s.orderEmbOfFin rfl).strictMono hij))

theorem orderEmbOfFin_pos (s t : Finset I) (h : s ⊆ t) (i : Fin s.card) :
    t.orderEmbOfFin rfl (pos s t h i) = s.orderEmbOfFin rfl i := by
  rw [← Finset.coe_orderIsoOfFin_apply]
  change ((t.orderIsoOfFin rfl ((t.orderIsoOfFin rfl).symm _) : t) : I) = _
  rw [OrderIso.apply_symm_apply]

theorem pos_trans (s t w : Finset I) (h : s ⊆ t) (h' : t ⊆ w) :
    (pos s t h).trans (pos t w h') = pos s w (h.trans h') := by
  ext i
  refine congrArg Fin.val ((w.orderEmbOfFin rfl).injective ?_)
  rw [RelEmbedding.coe_trans, Function.comp_apply, orderEmbOfFin_pos, orderEmbOfFin_pos,
    orderEmbOfFin_pos]

/-- The position of `i ∈ s` in the increasing list of `s`. -/
noncomputable def posOf (s : Finset I) (i : I) (hi : i ∈ s) : Fin s.card :=
  (s.orderIsoOfFin rfl).symm ⟨i, hi⟩

theorem orderEmbOfFin_posOf (s : Finset I) (i : I) (hi : i ∈ s) :
    s.orderEmbOfFin rfl (posOf s i hi) = i := by
  rw [← Finset.coe_orderIsoOfFin_apply]
  change ((s.orderIsoOfFin rfl ((s.orderIsoOfFin rfl).symm _) : s) : I) = _
  rw [OrderIso.apply_symm_apply]

theorem pos_posOf (s t : Finset I) (h : s ⊆ t) (i : I) (hi : i ∈ s) :
    pos s t h (posOf s i hi) = posOf t i (h hi) :=
  (t.orderEmbOfFin rfl).injective (by
    rw [orderEmbOfFin_pos, orderEmbOfFin_posOf, orderEmbOfFin_posOf])

variable {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}

/-- The directed system of Theorem 10.9 over the finite subsets of `I`. -/
noncomputable def system (F : PointedFaceSystem K D) (I : Type u) [LinearOrder I] :
    DirectedSystem K.τ where
  ι := Finset I
  nonempty := ⟨∅⟩
  rel := fun s t => s ⊆ t
  refl := fun s => Finset.Subset.refl s
  trans := fun h h' => Finset.Subset.trans h h'
  directed := fun s t => ⟨s ∪ t, Finset.subset_union_left, Finset.subset_union_right⟩
  obj := fun s => (F.obj s.card).M
  map := fun {s t} h => F.map (pos s t h)
  map_refl := fun s => Language.Embedding.ext (fun x => F.map_refl _ _ x)
  map_trans := fun {s t w} h h' => Language.Embedding.ext (fun x => by
    change F.map (pos s w _) x = F.map (pos t w h') (F.map (pos s t h) x)
    rw [← F.map_trans, pos_trans])

end FaceColimit

open FaceColimit in
/-- **The colimit (Theorem 10.9).** The directed system of tagged top vertices over the finite
subsets of `I` has an AEC direct limit `N`. Its distinguished copy of `M₀` is that of the root
`J_0`; `P(N)` lies in the image of the root, so it has at most `λ` elements; the marks of the
indices of `I` are distinct, and every element comes from one finite vertex, so `|N| = |I|`. -/
theorem infra_10_9_direct_limit {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
    (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) (F : PointedFaceSystem K D)
    {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) (hcard : ∀ n, Model.card (F.obj n).M ≤ lam)
    (I : Type u) [LinearOrder I] (hI : lam < #I) :
    ∃ N : PointedModel K D, Model.card N.M = #I ∧
      #{x | InPointSet D N.M N.copy x} ≤ lam := by
  classical
  let S := system F I
  have hmem : ∀ s : Finset I, K.Mem (S.obj s) :=
    fun s => K.strong_mem_cod _ (F.obj s.card).copy_strong
  obtain ⟨L, hLmem, hLstrong, -⟩ :=
    directLimit_in_class K S hmem (fun {s t} h => F.strong (pos s t h))
  let N : PointedModel K D :=
    { M := L.obj
      copy := (L.canon (∅ : Finset I)).comp (F.obj 0).copy
      copy_strong := K.strong_trans _ _ (F.obj 0).copy_strong (hLstrong (∅ : Finset I))
      hasDiagram := D.Delta_strong _ _ _ _ (hmem (∅ : Finset I)) hLmem (hLstrong (∅ : Finset I))
        (F.obj 0).hasDiagram }
  have hcopy : ∀ s : Finset I,
      (L.canon s).comp (F.obj s.card).copy = N.copy := by
    intro s
    have hc := L.compat (i := (∅ : Finset I)) (j := s) (Finset.empty_subset s)
    change (L.canon s).comp (F.obj s.card).copy = (L.canon (∅ : Finset I)).comp (F.obj 0).copy
    rw [← hc, ← F.map_copy (pos ∅ s (Finset.empty_subset s))]
    rfl
  refine ⟨N, le_antisymm ?_ ?_, ?_⟩
  · -- every element comes from one finite vertex
    have hinf : ℵ₀ ≤ #I := hlam.trans hI.le
    have : Infinite I := Cardinal.infinite_iff.mpr hinf
    have hsurj : Function.Surjective
        (fun p : Σ s : Finset I, (S.obj s).carrier => L.canon p.1 p.2) := by
      intro y
      obtain ⟨s, z, hz⟩ := L.joint y
      exact ⟨⟨s, z⟩, hz⟩
    calc Model.card N.M = #L.obj.carrier := rfl
      _ ≤ #(Σ s : Finset I, (S.obj s).carrier) := Cardinal.mk_le_of_surjective hsurj
      _ = Cardinal.sum (fun s : Finset I => #(S.obj s).carrier) := Cardinal.mk_sigma _
      _ ≤ #(Finset I) * ⨆ s : Finset I, #(S.obj s).carrier := Cardinal.sum_le_mk_mul_iSup _
      _ ≤ #I * #I := by
          rw [Cardinal.mk_finset_of_infinite]
          exact mul_le_mul' le_rfl (ciSup_le' fun s => (hcard _).trans hI.le)
      _ = #I := Cardinal.mul_eq_self hinf
  · -- the marks of distinct indices are distinct
    obtain ⟨x, hx⟩ := F.marks
    let mk : I → L.obj.carrier := fun i =>
      L.canon ({i} : Finset I)
        (F.map (PointedFaceSystem.pointEmb (posOf {i} i (Finset.mem_singleton_self i))) x)
    have hmk : ∀ (i : I) (w : Finset I) (hi : i ∈ w),
        mk i = L.canon w (F.map (PointedFaceSystem.pointEmb (posOf w i hi)) x) := by
      intro i w hi
      have hsub : ({i} : Finset I) ⊆ w := Finset.singleton_subset_iff.mpr hi
      have hc := L.compat (i := ({i} : Finset I)) (j := w) hsub
      change L.canon ({i} : Finset I) _ = _
      rw [← hc]
      change L.canon w (F.map (pos {i} w hsub) (F.map _ x)) = _
      rw [← F.map_trans]
      congr 3
      ext p
      exact congrArg Fin.val (pos_posOf ({i} : Finset I) w hsub i (Finset.mem_singleton_self i))
    have hinj : Function.Injective mk := by
      intro i j hij
      by_contra hne
      let w : Finset I := {i, j}
      have hi : i ∈ w := Finset.mem_insert_self i {j}
      have hj : j ∈ w := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      rw [hmk i w hi, hmk j w hj] at hij
      have hpos : posOf w i hi ≠ posOf w j hj := by
        intro h
        apply hne
        have := congrArg (w.orderEmbOfFin rfl) h
        rwa [orderEmbOfFin_posOf, orderEmbOfFin_posOf] at this
      exact PointedFaceSystem.marks_ne F hx
        (fun h => hpos (PointedFaceSystem.pointEmb_injective h)) ((L.canon w).injective hij)
    exact Cardinal.mk_le_of_injective hinj
  · -- `P(N)` lies in the image of the root
    have hsub : {x | InPointSet D N.M N.copy x} ⊆ Set.range (L.canon (∅ : Finset I)) := by
      intro y hy
      obtain ⟨s, z, rfl⟩ := L.joint y
      obtain ⟨z', hz', hzP⟩ := infra_10_10_inPoint_down (A := F.obj s.card) (B := N) hD hls0
        (L.canon s) (hLstrong s) (hcopy s) hy ⟨z, rfl⟩
      obtain ⟨x, hx⟩ := F.points s.card (pos ∅ s (Finset.empty_subset s)) z' hzP
      refine ⟨x, ?_⟩
      rw [← hz', ← hx]
      exact (congrArg (fun g => g x) (L.compat (Finset.empty_subset s))).symm
    calc #{x | InPointSet D N.M N.copy x}
        ≤ #(Set.range (L.canon (∅ : Finset I))) := Cardinal.mk_le_mk_of_subset hsub
      _ ≤ #(S.obj (∅ : Finset I)).carrier := Cardinal.mk_range_le
      _ ≤ lam := hcard 0

end
end AEC
end

/-! ### From infra_10_9_chain_extend -/
section
/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:518-523
- step: For each n < ω choose an object $ J_{n} ∈ C_{n}. $ For every s ⊆ {1,..., n} choose an
  isomorphism $ e_{n,s}: J_{|s|} \longrightarrow P_{s} J_{n} $ ... it extends uniquely by
  Theorem 9.8.
- note: the objects and marks of the named chain at `λ`, read in subset coordinates, and
  Theorem 9.8 at `λ` in the form used by the coherent systems (`CubeLevel.extend`). The kind
  conditions give `BoundaryMap.PreservesMarks`; the structural isomorphism of Theorem 9.8 is a
  permitted componentwise bijection, hence a face isomorphism carrying all marks.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

namespace NamedChainAt

variable {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K] {D : MinimalTypeData K}
  {lam : Cardinal.{u}} (N : NamedChainAt K D lam)

/-- The `C_n` objects at `λ`. -/
abbrev Obj (n : ℕ) : Type u := (N.ch.C n).W.Object lam (N.mem n)

/-- The face family of a `C_n` object at `λ`. -/
abbrev faces {n : ℕ} (X : N.Obj n) : FaceFamily K n := (N.ch.C n).faces (N.mem n) X

/-- The marks of a `C_n` object at `λ`. -/
abbrev idx {n : ℕ} (X : N.Obj n) : Type u := (N.ch.C n).markData.idx X

/-- A mark, read in subset coordinates. -/
abbrev occ {n : ℕ} (X : N.Obj n) (i : N.idx X) : Σ s : Set (Fin n), ((N.faces X).obj s).carrier :=
  CubeScheme.occOf ((N.ch.C n).markData.dat X i)

/-- The kind of a mark: a root name or a component of an axis mark. -/
abbrev kind {n : ℕ} (X : N.Obj n) (i : N.idx X) : N.ch.Kind := N.ch.kind n X i

variable {N}

theorem mark_ext {n : ℕ} (X : N.Obj n) (i j : N.idx X) (hv : (N.occ X i).1 = (N.occ X j).1)
    (hk : N.kind X i = N.kind X j) : i = j :=
  CubeChain.mark_ext X i j (ULift.ext hv) hk

theorem card_top {n : ℕ} (X : N.Obj n) : Model.card ((N.faces X).obj Set.univ) ≤ lam :=
  ((N.ch.C n).W.vertex_card (N.mem n) X ⟨Set.univ⟩).le

/-- **Theorem 9.8 at `λ`, with marks read by kind.** A boundary isomorphism carrying the proper
marks kind by kind extends to a face isomorphism carrying all marks. -/
theorem extend {m : ℕ} (X Y : N.Obj m) (h : BoundaryMap K (N.faces X) (N.faces Y))
    (hiso : IsBoundaryIso h)
    (h1 : ∀ (i : N.idx X) (hi : IsProper (N.occ X i).1), ∃ j : N.idx Y,
      N.kind Y j = N.kind X i ∧ N.occ Y j = ⟨(N.occ X i).1, h.onFace hi (N.occ X i).2⟩)
    (h2 : ∀ j : N.idx Y, IsProper (N.occ Y j).1 →
      ∃ i : N.idx X, N.kind X i = N.kind Y j ∧ (N.occ X i).1 = (N.occ Y j).1) :
    ∃ e : (N.faces X).FaceIso (N.faces Y),
      (∀ (s : Set (Fin m)) (hs : IsProper s) (x : ((N.faces X).obj s).carrier),
        e.on s x = h.onFace hs x) ∧
      (∀ i : N.idx X, ∃ j : N.idx Y, N.kind Y j = N.kind X i ∧
        N.occ Y j = ⟨(N.occ X i).1, e.on _ (N.occ X i).2⟩) ∧
      (∀ j : N.idx Y, ∃ i : N.idx X, N.kind X i = N.kind Y j ∧ (N.occ X i).1 = (N.occ Y j).1) := by
  classical
  choose f hf using h1
  have hv : ∀ (i : N.idx X) (hi : IsProper (N.occ X i).1), (N.occ Y (f i hi)).1 = (N.occ X i).1 :=
    fun i hi => congrArg Sigma.fst (hf i hi).2
  let F : (N.ch.C m).ProperMarkIdx X → (N.ch.C m).ProperMarkIdx Y := fun i =>
    ⟨f i.1 i.2, show IsProper (N.occ Y (f i.1 i.2)).1 from (hv i.1 i.2).symm ▸ i.2⟩
  have hinj : Function.Injective F := by
    intro i i' hii
    have he : f i.1 i.2 = f i'.1 i'.2 := congrArg Subtype.val hii
    apply Subtype.ext
    apply mark_ext X
    · rw [← hv i.1 i.2, ← hv i'.1 i'.2, he]
    · rw [← (hf i.1 i.2).1, ← (hf i'.1 i'.2).1, he]
  have hsurj : Function.Surjective F := by
    intro j
    obtain ⟨i, hk, hvi⟩ := h2 j.1 j.2
    have hi : IsProper (N.occ X i).1 := hvi ▸ j.2
    refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
    apply mark_ext Y
    · exact (hv i hi).trans hvi
    · exact (hf i hi).1.trans hk
  let σ := Equiv.ofBijective F ⟨hinj, hsurj⟩
  have hpm : h.PreservesMarks (N.ch.C m) := by
    refine ⟨σ, fun i => ⟨?_, ?_⟩⟩
    · exact CubeChain.lab_eq_of_kind m Y X _ _ (ULift.ext (hv i.1 i.2)) (hf i.1 i.2).1
    · apply CubeScheme.occOf_injective
      exact (hf i.1 i.2).2.symm
  obtain ⟨e, hse, hagree⟩ := N.exact m X Y h hiso hpm
  obtain ⟨hperm, hbij⟩ := ((N.ch.marked m).componentwiseIso X Y e).1 hse
  obtain ⟨-, σ', hσ'⟩ := ((N.ch.marked m).arrows X Y e).1 hperm
  refine ⟨{ on := fun s => e.onVertex ⟨s⟩
            strong := fun s => e.onVertex_strong ⟨s⟩
            bij := fun s => hbij ⟨s⟩
            comm := fun hst => e.comm (i := ⟨_⟩) (j := ⟨_⟩) hst }, hagree, ?_, ?_⟩
  · intro i
    refine ⟨σ' i, CubeChain.kind_eq_of_lab m Y X _ _ (hσ' i).1, ?_⟩
    change CubeScheme.occOf ((N.ch.C m).markData.dat Y (σ' i)) = _
    rw [← (hσ' i).2]
    rfl
  · intro j
    obtain ⟨i, rfl⟩ := σ'.surjective j
    refine ⟨i, CubeChain.kind_eq_of_lab m X Y _ _ (hσ' i).1.symm, ?_⟩
    change ((N.ch.C m).markData.dat X i).1.down = ((N.ch.C m).markData.dat Y (σ' i)).1.down
    rw [← (hσ' i).2]
    rfl

end NamedChainAt

end
end AEC
end

/-! ### From infra_10_9_faces -/
section
/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:518-523
- step: For each n < ω choose an object $ J_{n} ∈ C_{n}. $ For every s ⊆ {1,..., n} choose an
  isomorphism $ e_{n,s}: J_{|s|} \longrightarrow P_{s} J_{n} $ such that these maps commute with all
  further face projections, using the increasing identifications of finite index sets. Do this by
  induction on n and, inside it, on |s|. For a proper s, the already chosen maps on the faces of s
  give a boundary isomorphism from $ J_{|s|} $ to $ P_{s} J_{n}. $ It preserves the corresponding
  labelled marks. Theorem 9.8 extends it to a face isomorphism preserving the marks. This constructs
  every $ e_{n,s} $ with the asserted commutation.
- note: the construction of the coherent systems from the marked constructions at `λ`
  (`CubeLevel`), read at the top vertices (`PointedFaceSystem`).
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

/-- Factor an embedding through another one whose range contains its range. -/
noncomputable def embFactor {L : Language} {A B C : Type*}
    [L.Structure A] [L.Structure B] [L.Structure C]
    (a : Language.Embedding L A C) (b : Language.Embedding L B C) (h : ∀ x, ∃ y, b y = a x) :
    Language.Embedding L A B where
  toFun x := Classical.choose (h x)
  inj' x y hxy := by
    have hx := Classical.choose_spec (h x)
    have hy := Classical.choose_spec (h y)
    apply a.injective
    rw [← hx, ← hy]
    exact congrArg b hxy
  map_fun' {n} f xs := by
    apply b.injective
    rw [Classical.choose_spec (h _), a.map_fun, b.map_fun]
    congr 1
    funext i
    exact (Classical.choose_spec (h (xs i))).symm
  map_rel' {n} r xs := by
    rw [← b.map_rel r, ← a.map_rel r xs]
    have : (b ∘ fun x => Classical.choose (h x)) ∘ xs = a ∘ xs := by
      funext i
      exact Classical.choose_spec (h (xs i))
    rw [← Function.comp_assoc, this]

theorem embFactor_spec {L : Language} {A B C : Type*}
    [L.Structure A] [L.Structure B] [L.Structure C]
    (a : Language.Embedding L A C) (b : Language.Embedding L B C) (h : ∀ x, ∃ y, b y = a x)
    (x : A) : b (embFactor a b h x) = a x :=
  Classical.choose_spec (h x)

theorem comp_embFactor {L : Language} {A B C : Type*}
    [L.Structure A] [L.Structure B] [L.Structure C]
    (a : Language.Embedding L A C) (b : Language.Embedding L B C) (h : ∀ x, ∃ y, b y = a x) :
    b.comp (embFactor a b h) = a := by
  ext x
  exact embFactor_spec a b h x

namespace CubeLevel

/-- A strictly increasing self-map of `Fin m` is the identity. -/
theorem fin_self_eq {m : ℕ} (u : Fin m ↪o Fin m) (i : Fin m) : u i = i := by
  have hs : Function.Surjective u := Finite.surjective_of_injective u.injective
  have : (u : Fin m → Fin m) = id := by
    apply (StrictMono.range_inj_of_wellFoundedLT u.strictMono strictMono_id).mp
    rw [hs.range_eq, Set.range_id]
  exact congrFun this i

theorem fin_le_of_emb {l m : ℕ} (u : Fin l ↪o Fin m) : l ≤ m := by
  simpa using Fintype.card_le_of_injective u u.injective

/-- A proper face of `m` axes is listed increasingly by fewer than `m` axes. -/
theorem exists_enum {m : ℕ} (t : Set (Fin m)) (ht : IsProper t) :
    ∃ k, k < m ∧ ∃ w : Fin k ↪o Fin m, w '' Set.univ = t := by
  classical
  refine ⟨t.toFinset.card, ?_, t.toFinset.orderEmbOfFin rfl, ?_⟩
  · have hne : t.toFinset ≠ Finset.univ := by
      intro h
      apply ht
      ext x
      simpa using Finset.ext_iff.mp h x
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
  · rw [Set.image_univ, Finset.range_orderEmbOfFin, Set.coe_toFinset]

/-- An increasing map whose range lies in the range of another factors through it. -/
theorem exists_factor_emb {k k' m : ℕ} (w : Fin k ↪o Fin m) (w' : Fin k' ↪o Fin m)
    (h : w' '' Set.univ ⊆ w '' Set.univ) : ∃ v : Fin k' ↪o Fin k, v.trans w = w' := by
  have hex : ∀ i, ∃ j, w j = w' i := by
    intro i
    obtain ⟨j, -, hj⟩ := h ⟨i, Set.mem_univ _, rfl⟩
    exact ⟨j, hj⟩
  choose f hf using hex
  refine ⟨OrderEmbedding.ofStrictMono f ?_, ?_⟩
  · intro a b hab
    have : w (f a) < w (f b) := by rw [hf, hf]; exact w'.strictMono hab
    exact w.lt_iff_lt.mp this
  · ext i
    exact congrArg Fin.val (hf i)

theorem image_trans {k m n : ℕ} (w : Fin k ↪o Fin m) (u : Fin m ↪o Fin n) (s : Set (Fin k)) :
    (w.trans u) '' s = u '' (w '' s) := by
  rw [Set.image_image]
  rfl

/-- Move an element of a face to an equal face, keeping its image in a common larger vertex. -/
theorem _root_.AEC.FaceFamily.exists_incl_of_eq {K : AbstractElementaryClass.{u}} {n : ℕ}
    (F : FaceFamily K n) {s s' r : Set (Fin n)} (h : s = s') (hs : s ⊆ r) (hs' : s' ⊆ r)
    (z : (F.obj s).carrier) : ∃ z' : (F.obj s').carrier, F.incl hs' z' = F.incl hs z := by
  subst h
  exact ⟨z, rfl⟩

/-- Two occurrences at the same vertex with the same top image are equal. -/
theorem _root_.AEC.FaceFamily.occ_ext {K : AbstractElementaryClass.{u}} {n : ℕ}
    (F : FaceFamily K n) (o o' : Σ s : Set (Fin n), (F.obj s).carrier) (h1 : o.1 = o'.1)
    (h2 : F.top o = F.top o') : o = o' := by
  obtain ⟨s, x⟩ := o
  obtain ⟨s', x'⟩ := o'
  simp only at h1
  subst h1
  have : x = x' := (F.incl (Set.subset_univ s)).injective h2
  rw [this]

variable {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K} {lam : Cardinal.{u}}
  (M : CubeLevel K D lam) (J : ∀ n, M.Obj n)

/-- The top vertex of the chosen `J_n`. -/
abbrev Top (n : ℕ) : Type u := ((M.faces (J n)).obj Set.univ).carrier

/-- The top image of the `i`-th mark of `J_n`. -/
def topMark {n : ℕ} (i : M.idx (J n)) : M.Top J n := (M.faces (J n)).top (M.occ (J n) i)

/-- A top map `J_m → J_n` along `u`: the top component of a mark-preserving `J_m ≅ P_u J_n`
followed by the inclusion of that face. -/
structure GoodMap {m n : ℕ} (u : Fin m ↪o Fin n)
    (φ : Language.Embedding K.τ (M.Top J m) (M.Top J n)) : Prop where
  strong : K.Strong φ
  range : ∀ y, (∃ x, φ x = y) ↔
    ∃ z : ((M.faces (J n)).obj (u '' Set.univ)).carrier,
      (M.faces (J n)).incl (Set.subset_univ _) z = y
  fwd : ∀ i : M.idx (J m), ∃ j : M.idx (J n), M.kind (J n) j = M.kind (J m) i ∧
    (M.occ (J n) j).1 = u '' (M.occ (J m) i).1 ∧ M.topMark J j = φ (M.topMark J i)
  bwd : ∀ j : M.idx (J n), (M.occ (J n) j).1 ⊆ u '' Set.univ →
    ∃ i : M.idx (J m), M.kind (J m) i = M.kind (J n) j ∧ u '' (M.occ (J m) i).1 = (M.occ (J n) j).1

/-- The top maps out of `J_k`, along every increasing `u : Fin k ↪o Fin n`. -/
abbrev Lvl (k : ℕ) : Type u :=
  ∀ n : ℕ, (Fin k ↪o Fin n) → Language.Embedding K.τ (M.Top J k) (M.Top J n)

/-- The coherent top maps out of all `J_k` with `k < m`. -/
structure Stage (m : ℕ) where
  Φ : ∀ k, k < m → M.Lvl J k
  good : ∀ k (hk : k < m) n (u : Fin k ↪o Fin n), M.GoodMap J u (Φ k hk n u)
  refl : ∀ k (hk : k < m) (u : Fin k ↪o Fin k) x, Φ k hk k u x = x
  coh : ∀ l (hl : l < m) k (hk : k < m) n (w : Fin l ↪o Fin k) (u : Fin k ↪o Fin n) x,
    Φ l hl n (w.trans u) x = Φ k hk n u (Φ l hl k w x)

variable {M J}

/-- Equal images under two coherent maps into `J_m` stay equal after any further face map. -/
theorem Stage.indep {m : ℕ} (s : M.Stage J m) {k k' : ℕ} (hk : k < m) (hk' : k' < m)
    (w : Fin k ↪o Fin m) (w' : Fin k' ↪o Fin m) (hr : w' '' Set.univ ⊆ w '' Set.univ)
    (y : M.Top J k) (y' : M.Top J k') (hy : s.Φ k hk m w y = s.Φ k' hk' m w' y')
    {n : ℕ} (u : Fin m ↪o Fin n) :
    s.Φ k hk n (w.trans u) y = s.Φ k' hk' n (w'.trans u) y' := by
  obtain ⟨v, rfl⟩ := exists_factor_emb w w' hr
  rw [s.coh k' hk' k hk m v w y'] at hy
  have hy0 := (s.Φ k hk m w).injective hy
  rw [hy0, ← s.coh k' hk' k hk n v (w.trans u) y']
  rfl


/-- The number of axes listing a proper face. -/
noncomputable def enumK {m : ℕ} (t : Set (Fin m)) (ht : IsProper t) : ℕ :=
  Classical.choose (exists_enum t ht)

theorem enumK_lt {m : ℕ} (t : Set (Fin m)) (ht : IsProper t) : enumK t ht < m :=
  (Classical.choose_spec (exists_enum t ht)).1

/-- The increasing list of a proper face. -/
noncomputable def enumW {m : ℕ} (t : Set (Fin m)) (ht : IsProper t) : Fin (enumK t ht) ↪o Fin m :=
  Classical.choose (Classical.choose_spec (exists_enum t ht)).2

theorem enumW_image {m : ℕ} (t : Set (Fin m)) (ht : IsProper t) : enumW t ht '' Set.univ = t :=
  Classical.choose_spec (Classical.choose_spec (exists_enum t ht)).2

theorem isProper_image {l m : ℕ} (hl : l < m) (w : Fin l ↪o Fin m) : IsProper (w '' Set.univ) := by
  intro h
  have hs : Function.Surjective w := by
    intro y
    have : y ∈ w '' Set.univ := by rw [h]; exact Set.mem_univ y
    obtain ⟨x, -, hx⟩ := this
    exact ⟨x, hx⟩
  have := Fintype.card_le_of_surjective w hs
  simp at this
  omega

/-- The top of a retained face, read in the top of the original family. -/
theorem yTop_top {K : AbstractElementaryClass.{u}} {m n : ℕ} {G : FaceFamily K n}
    {FY : FaceFamily K m} {u : Fin m ↪o Fin n} (ι : FY.FaceIso (G.restrict u))
    (o : Σ s : Set (Fin m), (FY.obj s).carrier) :
    G.top ⟨u '' o.1, ι.on o.1 o.2⟩ = G.incl (Set.subset_univ _) (ι.on Set.univ (FY.top o)) := by
  rw [← ι.top_on]
  exact (G.restrict_top u o.1 (ι.on o.1 o.2)).symm

theorem yTop_incl {K : AbstractElementaryClass.{u}} {m n : ℕ} {G : FaceFamily K n}
    {FY : FaceFamily K m} {u : Fin m ↪o Fin n} (ι : FY.FaceIso (G.restrict u))
    {s t : Set (Fin m)} (hst : s ⊆ t) (y : (FY.obj s).carrier) :
    G.incl (Set.subset_univ (u '' t)) (ι.on t (FY.incl hst y)) =
      G.incl (Set.subset_univ (u '' s)) (ι.on s y) := by
  have := DFunLike.congr_fun (ι.comm hst) y
  simp only [Language.Embedding.comp_apply] at this
  rw [this]
  exact G.incl_apply_trans (Set.image_mono hst) (Set.subset_univ _) _

namespace Stage

variable {m : ℕ} (s : M.Stage J m)

theorem down_ex (t : Set (Fin m)) (ht : IsProper t) (x : ((M.faces (J m)).obj t).carrier) :
    ∃ y, s.Φ (enumK t ht) (enumK_lt t ht) m (enumW t ht) y =
      (M.faces (J m)).incl (Set.subset_univ t) x := by
  obtain ⟨z, hz⟩ := (M.faces (J m)).exists_incl_of_eq (enumW_image t ht).symm
    (Set.subset_univ t) (Set.subset_univ _) x
  exact ((s.good _ _ m _).range _).mpr ⟨z, hz⟩

/-- A proper face of `J_m`, read in the top of its own `J_k` through the chosen coherent map. -/
noncomputable def down (t : Set (Fin m)) (ht : IsProper t) :
    Language.Embedding K.τ ((M.faces (J m)).obj t).carrier (M.Top J (enumK t ht)) :=
  embFactor _ _ (s.down_ex t ht)

theorem down_spec (t : Set (Fin m)) (ht : IsProper t) (x : ((M.faces (J m)).obj t).carrier) :
    s.Φ (enumK t ht) (enumK_lt t ht) m (enumW t ht) (s.down t ht x) =
      (M.faces (J m)).incl (Set.subset_univ t) x :=
  embFactor_spec _ _ _ x

theorem down_strong (t : Set (Fin m)) (ht : IsProper t) : K.Strong (s.down t ht) :=
  K.coherence _ _ _ ((M.faces (J m)).incl_strong _) (s.good _ _ m _).strong
    (comp_embFactor _ _ _)

variable {n : ℕ} (u : Fin m ↪o Fin n) {Y : M.Obj m}
  (ι : (M.faces Y).FaceIso ((M.faces (J n)).restrict u))

/-- A proper face of a retained object, read in the top of `J_n`. -/
def yTop (t : Set (Fin m)) :
    Language.Embedding K.τ ((M.faces Y).obj t).carrier (M.Top J n) :=
  ((M.faces (J n)).incl (Set.subset_univ (u '' t))).comp (ι.on t)

omit s in
theorem yTop_strong (t : Set (Fin m)) : K.Strong (yTop u ι t) :=
  K.strong_trans _ _ (ι.strong t) ((M.faces (J n)).incl_strong _)

theorem bmap_ex (t : Set (Fin m)) (ht : IsProper t) (x : ((M.faces (J m)).obj t).carrier) :
    ∃ y, yTop u ι t y =
      ((s.Φ (enumK t ht) (enumK_lt t ht) n ((enumW t ht).trans u)).comp (s.down t ht)) x := by
  set z := s.down t ht x
  obtain ⟨z', hz'⟩ := ((s.good _ (enumK_lt t ht) n ((enumW t ht).trans u)).range
    (s.Φ _ (enumK_lt t ht) n ((enumW t ht).trans u) z)).mp ⟨z, rfl⟩
  have heq : (enumW t ht).trans u '' Set.univ = u '' t := by
    rw [image_trans, enumW_image]
  obtain ⟨z'', hz''⟩ := (M.faces (J n)).exists_incl_of_eq heq (Set.subset_univ _)
    (Set.subset_univ _) z'
  obtain ⟨y, hy⟩ := (ι.bij t).2 z''
  refine ⟨y, ?_⟩
  exact (congrArg ((M.faces (J n)).incl (Set.subset_univ (u '' t))) hy).trans (hz''.trans hz')

/-- The boundary map `∂J_m → ∂Y` assembled from the coherent maps on the proper faces. -/
noncomputable def bmap : BoundaryMap K (M.faces (J m)) (M.faces Y) where
  onFace {t} ht := embFactor _ (yTop u ι t) (s.bmap_ex u ι t ht)
  onFace_strong {t} ht := K.coherence _ _ _
    (K.strong_trans _ _ (s.down_strong t ht) (s.good _ _ n _).strong) (yTop_strong u ι t)
    (comp_embFactor _ _ _)
  compat {r t} hr ht hrt := by
    ext x
    apply (yTop u ι t).injective
    simp only [Language.Embedding.comp_apply]
    rw [embFactor_spec]
    have h1 : yTop u ι t ((M.faces Y).incl hrt (embFactor _ (yTop u ι r) (s.bmap_ex u ι r hr) x)) =
        yTop u ι r (embFactor _ (yTop u ι r) (s.bmap_ex u ι r hr) x) :=
      yTop_incl ι hrt _
    rw [h1, embFactor_spec]
    simp only [Language.Embedding.comp_apply]
    apply s.indep
    · rw [enumW_image, enumW_image]; exact hrt
    · rw [down_spec, down_spec, (M.faces (J m)).incl_apply_trans]

theorem bmap_spec (t : Set (Fin m)) (ht : IsProper t) (x : ((M.faces (J m)).obj t).carrier) :
    yTop u ι t ((s.bmap u ι).onFace ht x) =
      s.Φ (enumK t ht) (enumK_lt t ht) n ((enumW t ht).trans u) (s.down t ht x) :=
  embFactor_spec _ _ _ x

theorem bmap_iso : IsBoundaryIso (s.bmap u ι) := by
  intro t ht
  constructor
  · intro x x' hxx
    have := congrArg (yTop u ι t) hxx
    rw [bmap_spec, bmap_spec] at this
    exact (s.down t ht).injective ((s.Φ _ _ n _).injective this)
  · intro y
    have heq : u '' t = (enumW t ht).trans u '' Set.univ := by
      rw [image_trans, enumW_image]
    obtain ⟨z', hz'⟩ := (M.faces (J n)).exists_incl_of_eq heq (Set.subset_univ _)
      (Set.subset_univ _) (ι.on t y)
    obtain ⟨z, hz⟩ := ((s.good _ (enumK_lt t ht) n ((enumW t ht).trans u)).range _).mpr ⟨z', hz'⟩
    obtain ⟨z2, hz2⟩ := ((s.good _ (enumK_lt t ht) m (enumW t ht)).range _).mp ⟨z, rfl⟩
    obtain ⟨x, hx⟩ := (M.faces (J m)).exists_incl_of_eq (enumW_image t ht) (Set.subset_univ _)
      (Set.subset_univ _) z2
    refine ⟨x, (yTop u ι t).injective ?_⟩
    rw [bmap_spec]
    have hdz : s.down t ht x = z := by
      apply (s.Φ _ (enumK_lt t ht) m (enumW t ht)).injective
      rw [down_spec, hx, hz2]
    rw [hdz, hz]
    rfl

variable (hYf : ∀ i : M.idx Y, ∃ j : M.idx (J n), M.kind (J n) j = M.kind Y i ∧
    M.occ (J n) j = ⟨u '' (M.occ Y i).1, ι.on _ (M.occ Y i).2⟩)
  (hYb : ∀ j : M.idx (J n), (M.occ (J n) j).1 ⊆ u '' Set.univ →
    ∃ i : M.idx Y, M.kind Y i = M.kind (J n) j ∧ u '' (M.occ Y i).1 = (M.occ (J n) j).1)
include s hYf hYb

theorem bmap_fwd (i : M.idx (J m)) (hp : IsProper (M.occ (J m) i).1) :
    ∃ j : M.idx Y, M.kind Y j = M.kind (J m) i ∧
      M.occ Y j = ⟨(M.occ (J m) i).1, (s.bmap u ι).onFace hp (M.occ (J m) i).2⟩ := by
  set t := (M.occ (J m) i).1 with ht_def
  have hk := enumK_lt t hp
  set w := enumW t hp
  obtain ⟨i'', hki'', hvi''⟩ := (s.good _ hk m w).bwd i (by rw [enumW_image])
  obtain ⟨i2, hki2, hvi2, hti2⟩ := (s.good _ hk m w).fwd i''
  have hi2 : i2 = i := M.mark_ext _ _ _ (hvi2.trans hvi'') (hki2.trans hki'')
  subst hi2
  obtain ⟨j', hkj', hvj', htj'⟩ := (s.good _ hk n (w.trans u)).fwd i''
  have hvj't : (M.occ (J n) j').1 = u '' t := by rw [hvj', image_trans, hvi'']
  obtain ⟨j, hkj, hvj⟩ := hYb j' (by rw [hvj't]; exact Set.image_mono (Set.subset_univ _))
  have hvjt : (M.occ Y j).1 = t :=
    (Set.image_injective.mpr u.injective) (hvj.trans hvj't)
  obtain ⟨j'', hkj'', hoj''⟩ := hYf j
  have hj'' : j'' = j' := M.mark_ext _ _ _ (by rw [hoj'']; exact hvj) (hkj''.trans hkj)
  subst hj''
  refine ⟨j, hkj.trans (hkj'.trans hki''), (M.faces Y).occ_ext _ _ hvjt ?_⟩
  apply (ι.bij Set.univ).1
  apply ((M.faces (J n)).incl (Set.subset_univ (u '' Set.univ))).injective
  rw [← yTop_top, ← yTop_top]
  rw [← hoj'']
  change M.topMark J j'' = yTop u ι _ ((s.bmap u ι).onFace hp (M.occ (J m) i2).2)
  rw [htj', bmap_spec]
  congr 1
  apply (s.Φ _ hk m w).injective
  rw [down_spec, ← hti2]
  rfl

omit hYb in
theorem bmap_bwd (j : M.idx Y) (hp : IsProper (M.occ Y j).1) :
    ∃ i : M.idx (J m), M.kind (J m) i = M.kind Y j ∧ (M.occ (J m) i).1 = (M.occ Y j).1 := by
  set t := (M.occ Y j).1
  have hk := enumK_lt t hp
  set w := enumW t hp
  obtain ⟨j', hkj', hoj'⟩ := hYf j
  have hvj' : (M.occ (J n) j').1 = u '' t := by rw [hoj']
  obtain ⟨i'', hki'', hvi''⟩ := (s.good _ hk n (w.trans u)).bwd j'
    (by rw [hvj', image_trans, enumW_image])
  obtain ⟨i, hki, hvi, -⟩ := (s.good _ hk m w).fwd i''
  refine ⟨i, hki.trans (hki''.trans hkj'), (Set.image_injective.mpr u.injective) ?_⟩
  rw [hvi, ← image_trans, hvi'', hvj']

end Stage

/-- **The inductive step of the coherent systems (Theorem 10.9, text.md 152).** Given coherent top
maps out of all `J_k` with `k < m`, every `u : Fin m ↪o Fin n` gets a top map out of `J_m`. For a
proper face it is forced by the earlier maps; Theorem 9.8 (`extend`) fills in the top vertex. -/
theorem Stage.exists_next {m : ℕ} (s : M.Stage J m) (n : ℕ) (u : Fin m ↪o Fin n) :
    ∃ φ : Language.Embedding K.τ (M.Top J m) (M.Top J n), M.GoodMap J u φ ∧
      (∀ l (hl : l < m) (w : Fin l ↪o Fin m) x,
        s.Φ l hl n (w.trans u) x = φ (s.Φ l hl m w x)) ∧
      (∀ (h : m = n) x, φ x = cast (congrArg (M.Top J) h) x) := by
  by_cases hmn : m = n
  · subst hmn
    have hu : ∀ i, u i = i := fin_self_eq u
    have himg : ∀ t : Set (Fin m), u '' t = t := fun t => by
      ext x
      simp [hu]
    have htr : ∀ {l} (w : Fin l ↪o Fin m), w.trans u = w := fun w => by
      ext i
      simp [hu]
    refine ⟨Language.Embedding.refl K.τ _,
      ⟨K.strong_refl _ ((M.faces (J m)).inK _), ?_, ?_, ?_⟩, ?_, fun _ x => rfl⟩
    · intro y
      constructor
      · intro _
        obtain ⟨z, hz⟩ := (M.faces (J m)).exists_incl_of_eq (himg Set.univ).symm
          (Set.Subset.refl _) (Set.subset_univ _) y
        refine ⟨z, hz.trans ?_⟩
        rw [(M.faces (J m)).incl_refl]
        rfl
      · intro _
        exact ⟨y, rfl⟩
    · intro i
      exact ⟨i, rfl, (himg _).symm, rfl⟩
    · intro j _
      exact ⟨j, rfl, himg _⟩
    · intro l hl w x
      rw [htr]
      rfl
  · obtain ⟨Y, ι, hYf, hYb⟩ := M.restrict (J n) u
    obtain ⟨e, hagree, hefwd, hebwd⟩ := M.extend (J m) Y (s.bmap u ι) (s.bmap_iso u ι)
      (s.bmap_fwd u ι hYf hYb) (s.bmap_bwd u ι hYf)
    let φ : Language.Embedding K.τ (M.Top J m) (M.Top J n) :=
      ((M.faces (J n)).incl (Set.subset_univ (u '' Set.univ))).comp ((ι.on Set.univ).comp (e.on Set.univ))
    refine ⟨φ, ⟨?_, ?_, ?_, ?_⟩, ?_, fun h => absurd h hmn⟩
    · exact K.strong_trans _ _ (K.strong_trans _ _ (e.strong _) (ι.strong _)) ((M.faces (J n)).incl_strong _)
    · intro y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨ι.on Set.univ (e.on Set.univ x), rfl⟩
      · rintro ⟨z, rfl⟩
        obtain ⟨y', rfl⟩ := (ι.bij Set.univ).2 z
        obtain ⟨x, rfl⟩ := (e.bij Set.univ).2 y'
        exact ⟨x, rfl⟩
    · intro i
      obtain ⟨jY, hkjY, hojY⟩ := hefwd i
      obtain ⟨j, hkj, hoj⟩ := hYf jY
      refine ⟨j, hkj.trans hkjY, by rw [hoj, hojY], ?_⟩
      change (M.faces (J n)).top (M.occ (J n) j) = _
      rw [hoj, yTop_top, hojY, e.top_on]
      rfl
    · intro j hj
      obtain ⟨jY, hkjY, hvjY⟩ := hYb j hj
      obtain ⟨i, hki, hvi⟩ := hebwd jY
      exact ⟨i, hki.trans hkjY, by rw [hvi, hvjY]⟩
    · intro l hl w x
      have ht := isProper_image hl w
      set t := w '' Set.univ
      obtain ⟨z, hz⟩ := ((s.good l hl m w).range (s.Φ l hl m w x)).mp ⟨x, rfl⟩
      rw [← hz]
      have he : e.on Set.univ ((M.faces (J m)).incl (Set.subset_univ t) z) =
          (M.faces Y).incl (Set.subset_univ t) ((s.bmap u ι).onFace ht z) := by
        have := DFunLike.congr_fun (e.comm (Set.subset_univ t)) z
        simp only [Language.Embedding.comp_apply] at this
        rw [this, hagree t ht z]
      have hφ : φ ((M.faces (J m)).incl (Set.subset_univ t) z) =
          Stage.yTop u ι t ((s.bmap u ι).onFace ht z) := by
        change (M.faces (J n)).incl _ (ι.on Set.univ (e.on Set.univ _)) = _
        rw [he, yTop_incl]
        rfl
      rw [hφ, Stage.bmap_spec]
      symm
      apply s.indep
      · rw [enumW_image]
      · rw [Stage.down_spec, hz]


/-- The new level of top maps chosen by `Stage.exists_next`. -/
noncomputable def Stage.nextLvl {m : ℕ} (s : M.Stage J m) : M.Lvl J m :=
  fun n u => Classical.choose (s.exists_next n u)

theorem Stage.nextLvl_spec {m : ℕ} (s : M.Stage J m) (n : ℕ) (u : Fin m ↪o Fin n) :
    M.GoodMap J u (s.nextLvl n u) ∧
      (∀ l (hl : l < m) (w : Fin l ↪o Fin m) x,
        s.Φ l hl n (w.trans u) x = s.nextLvl n u (s.Φ l hl m w x)) ∧
      (∀ (h : m = n) x, s.nextLvl n u x = cast (congrArg (M.Top J) h) x) :=
  Classical.choose_spec (s.exists_next n u)

/-- Add the level `m` to the levels below `m`. -/
noncomputable def Stage.extLvl {m : ℕ} (s : M.Stage J m) (N : M.Lvl J m) (k : ℕ)
    (hk : k < m + 1) : M.Lvl J k :=
  if h : k < m then s.Φ k h else cast (congrArg (M.Lvl J) (by omega : m = k)) N

theorem Stage.extLvl_lt {m : ℕ} (s : M.Stage J m) (N : M.Lvl J m) {k : ℕ} (hk : k < m + 1)
    (h : k < m) : s.extLvl N k hk = s.Φ k h := by
  simp [Stage.extLvl, h]

theorem Stage.extLvl_self {m : ℕ} (s : M.Stage J m) (N : M.Lvl J m) (hm : m < m + 1) :
    s.extLvl N m hm = N := by
  simp [Stage.extLvl]

/-- One more level of coherent top maps. -/
noncomputable def Stage.next {m : ℕ} (s : M.Stage J m) : M.Stage J (m + 1) where
  Φ := s.extLvl s.nextLvl
  good k hk n u := by
    by_cases h : k < m
    · rw [s.extLvl_lt _ hk h]
      exact s.good k h n u
    · obtain rfl : k = m := by omega
      rw [s.extLvl_self]
      exact (s.nextLvl_spec n u).1
  refl k hk u x := by
    by_cases h : k < m
    · rw [s.extLvl_lt _ hk h]
      exact s.refl k h u x
    · obtain rfl : k = m := by omega
      rw [s.extLvl_self]
      exact (s.nextLvl_spec k u).2.2 rfl x
  coh l hl k hk n w u x := by
    by_cases h : l < m
    · by_cases h' : k < m
      · rw [s.extLvl_lt _ hl h, s.extLvl_lt _ hk h']
        exact s.coh l h k h' n w u x
      · obtain rfl : k = m := by omega
        rw [s.extLvl_lt _ hl h, s.extLvl_self]
        exact (s.nextLvl_spec n u).2.1 l h w x
    · obtain rfl : l = m := by omega
      have hkl := fin_le_of_emb w
      obtain rfl : k = l := by omega
      rw [s.extLvl_self]
      have hw : w.trans u = u := by
        ext i
        simp [fin_self_eq w]
      rw [hw, (s.nextLvl_spec k w).2.2 rfl x]
      rfl

variable (M J) in
/-- The stages of coherent top maps, by induction on the number of levels. -/
noncomputable def stages : ∀ m, M.Stage J m
  | 0 =>
    { Φ := fun k hk => absurd hk (Nat.not_lt_zero k)
      good := fun k hk => absurd hk (Nat.not_lt_zero k)
      refl := fun k hk => absurd hk (Nat.not_lt_zero k)
      coh := fun l hl => absurd hl (Nat.not_lt_zero l) }
  | m + 1 => (stages m).next

theorem stages_agree : ∀ (m k : ℕ) (hk : k < m),
    (M.stages J m).Φ k hk = (M.stages J (k + 1)).Φ k (Nat.lt_succ_self k)
  | 0, k, hk => absurd hk (Nat.not_lt_zero k)
  | m + 1, k, hk => by
    by_cases h : k < m
    · change (M.stages J m).extLvl (M.stages J m).nextLvl k hk = _
      rw [Stage.extLvl_lt _ _ hk h]
      exact stages_agree m k h
    · obtain rfl : k = m := by omega
      rfl

variable (M J) in
/-- The coherent top maps out of every `J_k`. -/
noncomputable def fam (k : ℕ) : M.Lvl J k :=
  (M.stages J (k + 1)).Φ k (Nat.lt_succ_self k)

theorem stages_eq_fam (m k : ℕ) (hk : k < m) : (M.stages J m).Φ k hk = M.fam J k :=
  stages_agree m k hk

theorem fam_good (k n : ℕ) (u : Fin k ↪o Fin n) : M.GoodMap J u (M.fam J k n u) :=
  (M.stages J (k + 1)).good k _ n u

theorem fam_refl (k : ℕ) (u : Fin k ↪o Fin k) (x : M.Top J k) : M.fam J k k u x = x :=
  (M.stages J (k + 1)).refl k _ u x

theorem fam_coh {l k n : ℕ} (w : Fin l ↪o Fin k) (u : Fin k ↪o Fin n) (x : M.Top J l) :
    M.fam J l n (w.trans u) x = M.fam J k n u (M.fam J l k w x) := by
  have := (M.stages J (l + k + 1)).coh l (by omega) k (by omega) n w u x
  simpa only [stages_eq_fam] using this

theorem topMark_eq {n : ℕ} {i : M.idx (J n)} {s : Set (Fin n)}
    {x : ((M.faces (J n)).obj s).carrier} (h : M.occ (J n) i = ⟨s, x⟩) :
    M.topMark J i = (M.faces (J n)).incl (Set.subset_univ s) x := by
  unfold topMark
  rw [h]
  rfl

variable (M J) in
/-- **Read-off (Theorem 10.9).** The top vertices of the chosen `J_n`, with the coherent top maps,
form the coherent finite systems. -/
noncomputable def toSystem : PointedFaceSystem K D where
  obj n :=
    { M := (M.faces (J n)).obj Set.univ
      copy := ((M.faces (J n)).incl (Set.empty_subset _)).comp (M.rootCopy (J n))
      copy_strong := K.strong_trans _ _ (M.rootCopy_strong _) ((M.faces (J n)).incl_strong _)
      hasDiagram := D.Delta_strong _ _ _ _ ((M.faces (J n)).inK _) ((M.faces (J n)).inK _)
        ((M.faces (J n)).incl_strong _) (M.rootCopy_delta _) }
  map {m n} u := M.fam J m n u
  strong {m n} u := (M.fam_good m n u).strong
  map_copy {m n} u := by
    ext a
    simp only [Language.Embedding.comp_apply]
    obtain ⟨i, hki, hoi⟩ := M.rootCopy_mark (J m) a
    obtain ⟨j, hkj, hvj, htj⟩ := (M.fam_good m n u).fwd i
    obtain ⟨j', hkj', hoj'⟩ := M.rootCopy_mark (J n) a
    have hjj : j = j' := M.mark_ext _ _ _ (by rw [hvj, hoi, hoj']; exact Set.image_empty _)
      (hkj.trans (hki.trans hkj'.symm))
    subst hjj
    rw [← topMark_eq hoi, ← htj, topMark_eq hoj']
  map_refl n u x := M.fam_refl n u x
  map_trans u v x := M.fam_coh u v x
  points n u y hy := by
    obtain ⟨z, hz⟩ := M.points (J n) y hy
    have hu : u '' Set.univ = ∅ := by
      ext x
      simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, -, -⟩
      exact y.elim0
    obtain ⟨z', hz'⟩ := (M.faces (J n)).exists_incl_of_eq hu.symm (Set.empty_subset _)
      (Set.subset_univ _) z
    exact ((M.fam_good 0 n u).range y).mpr ⟨z', hz'.trans hz⟩
  marks := by
    obtain ⟨i, hki, hvi⟩ := M.axis_mark (J 1)
    refine ⟨M.topMark J i, fun u v huv => ?_⟩
    obtain ⟨j, hkj, hvj, htj⟩ := (M.fam_good 1 2 u).fwd i
    obtain ⟨j', hkj', hvj', htj'⟩ := (M.fam_good 1 2 v).fwd i
    change M.fam J 1 2 u (M.topMark J i) ≠ M.fam J 1 2 v (M.topMark J i)
    rw [← htj, ← htj']
    have hu0 : (M.occ (J 2) j).1 = {u 0} := by
      rw [hvj, hvi, Set.image_univ, Set.range_unique]
      rfl
    have hv0 : (M.occ (J 2) j').1 = {v 0} := by
      rw [hvj', hvi, Set.image_univ, Set.range_unique]
      rfl
    have huv0 : u 0 ≠ v 0 := by
      intro h
      apply huv
      ext i
      rw [Subsingleton.elim i 0, h]
    have h01 : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
    rcases h01 _ _ huv0 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha] at hu0
      rw [hb] at hv0
      exact M.axis_distinct (J 2) j j' (hkj.trans hki) (hkj'.trans hki) hu0 hv0
    · rw [ha] at hu0
      rw [hb] at hv0
      exact fun h => M.axis_distinct (J 2) j' j (hkj'.trans hki) (hkj.trans hki) hv0 hu0 h.symm

end CubeLevel

/-- **The coherent finite systems from the marked constructions at `λ` (Theorem 10.9, text.md
152).** Choose `J_n ∈ C_n` at `λ` for every `n`. The maps `e_{n,s}` are built by induction on `n` and
`|s|`: on a proper face the earlier maps give a mark-preserving boundary isomorphism, and
Theorem 9.8 extends it. Their top components are a `PointedFaceSystem` of models of size `≤ λ`. -/
theorem infra_10_9_faces {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K} {lam : Cardinal.{u}}
    (M : CubeLevel K D lam) : ∃ F : PointedFaceSystem K D, ∀ n, Model.card (F.obj n).M ≤ lam :=
  ⟨M.toSystem (fun n => Classical.choice (M.nonempty n)), fun _ => M.card_top _⟩

end
end AEC
end
