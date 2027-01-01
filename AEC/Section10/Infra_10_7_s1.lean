module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.Infra_10_6_b
public import AEC.Section10.Infra_10_7_s0
public import AEC.Section10.Infra_10_5_a

@[expose] public section
/-! ### From infra_10_7_known_product -/
section
/-!
- result: Proposition 10.7 (Change of base for the geometry)
- source: source/openai-tex/build/sections/10-geometry.tex:322-338
- step: A product can be witnessed by successive free realizations in models containing all preceding entries.
- excerpt: Proof. A product can be witnessed by successive free realizations in models containing all preceding entries. Each realization is outside that model by Lemma 10.1. ... A known product of the $ p^{B} $ has this same joint diagram with Z: products of free lifts are free lifts of products, and one may restrict the resulting type to $ M_{0} $ together with Z.

A known product of `n` copies of `p^B` over a large pointed `B`: successive free realizations
`ys_0, …, ys_{n-1}` in one extension `N₀`, each realizing `p₀` and outside a strong submodel of
`N₀` containing `B` and the preceding entries (Proposition 10.6: `p^B` exists, as the mixed free
extension of `p₀`; Lemma 10.1 keeps it nonalgebraic).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

private theorem realizes_map {K : AbstractElementaryClass.{u}} (D : MinimalTypeData K)
    (hD : D.ProductAxioms) (M N : Model K.τ)
    (f : Language.Embedding K.τ D.M0.carrier M.carrier)
    (g : Language.Embedding K.τ M.carrier N.carrier)
    (hM : K.Mem M) (hN : K.Mem N) (hf : K.Strong f) (hg : K.Strong g) {x : M.carrier}
    (hx : D.realizes M f x) : D.realizes N (g.comp f) (g x) := by
  have h := (hD.map_strong M N f g [x] hM hN hf hg).mp ((D.singleton M f x).mpr hx)
  simpa [D.singleton] using h

/-- Successive nonalgebraic free realizations over an actual pointed model. The construction
of `p^B` works at the specified closed level without choosing a fixed-diagram scheme. -/
theorem infra_10_7_known_product_at (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (μ : Cardinal.{u}) (hμ : LamClosedLevel K μ) (hlμ : D.lam0 < μ) :
    ∀ (n : ℕ) (B : PointedModel K D), K.Mem B.M → Model.card B.M = μ →
      ∃ (N₀ : Model K.τ)
        (g₀ : Language.Embedding K.τ B.M.carrier N₀.carrier)
        (ys : List N₀.carrier),
        K.Mem N₀ ∧ K.Strong g₀ ∧ Model.card N₀ = μ ∧ ys.length = n ∧
        (∀ y ∈ ys, D.realizes N₀ (g₀.comp B.copy) y) ∧
        ∀ i : Fin ys.length,
          ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N₀.carrier)
            (b : Language.Embedding K.τ B.M.carrier M'.carrier),
            K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ (∀ x, k (b x) = g₀ x) ∧
            (∀ j : Fin ys.length, j < i → ∃ y, k y = ys.get j) ∧
            ∀ y, k y ≠ ys.get i := by
  intro n
  induction n with
  | zero =>
    intro B hB hBc
    refine ⟨B.M, Language.Embedding.refl K.τ _, [], hB, K.strong_refl _ hB, hBc,
      rfl, by simp, ?_⟩
    intro i
    exact absurd i.isLt (by simp)
  | succ n ih =>
    intro B hB hBc
    obtain ⟨H, g, y0, hH, hg, hHc, hout0, hy0⟩ :=
      infra_10_6_pB_seed K D hD hD0 μ hμ hlμ B.M B.copy hB B.copy_strong hBc
    let B' : PointedModel K D :=
      ⟨H, g.comp B.copy, K.strong_trans _ _ B.copy_strong hg,
        D.Delta_strong B.M H B.copy g hB hH hg B.hasDiagram⟩
    obtain ⟨N₀, g₁, ys', hN₀, hg₁, hcN₀, hlen, hreal, hwit⟩ := ih B' hH hHc
    refine ⟨N₀, g₁.comp g, g₁ y0 :: ys', hN₀,
      K.strong_trans _ _ hg hg₁, hcN₀, by simp [hlen], ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · have := realizes_map D hD H N₀ _ g₁ hH hN₀
          (K.strong_trans _ _ B.copy_strong hg) hg₁ hy0
        simpa [Language.Embedding.comp_assoc] using this
      · have := hreal y hy
        simpa only [B', Language.Embedding.comp_assoc] using this
    · rintro ⟨_ | j, hj⟩
      · refine ⟨B.M, g₁.comp g, Language.Embedding.refl K.τ _, hB,
          K.strong_trans _ _ hg hg₁, K.strong_refl _ hB, fun x => rfl, ?_, ?_⟩
        · rintro ⟨j, hj'⟩ hlt
          exact absurd hlt (Nat.not_lt_zero _)
        · intro y hy
          exact hout0 y (g₁.injective (by simpa using hy))
      · have hj' : j < ys'.length := by simpa using hj
        obtain ⟨M', k, b₁, hM', hk, hb₁, hkb, hprev, hout⟩ := hwit ⟨j, hj'⟩
        refine ⟨M', k, b₁.comp g, hM', hk,
          K.strong_trans _ _ hg hb₁, fun x => by simp [hkb], ?_, ?_⟩
        · rintro ⟨_ | j', hj''⟩ hlt
          · exact ⟨b₁ y0, by simpa using hkb y0⟩
          · have hlt' : j' < j := by
              have : j' + 1 < j + 1 := hlt
              omega
            obtain ⟨y, hy⟩ := hprev ⟨j', by simpa using hj''⟩ hlt'
            exact ⟨y, by simpa using hy⟩
        · intro y hy
          exact hout y (by simpa using hy)

theorem infra_10_7_known_product (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    (W : WorkingScheme K oneVertexShape.{u}) (hW : IsWorkingPackage W)
    (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) (hPS : C.IsPointedScheme) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      ∀ (T : Set Cardinal.{u}) (B : PointedModel K D), C.IsLargeObject T lam B → K.Mem B.M →
        ∀ n : ℕ,
        ∃ (N₀ : Model K.τ) (g₀ : Language.Embedding K.τ B.M.carrier N₀.carrier)
          (ys : List N₀.carrier),
          K.Mem N₀ ∧ K.Strong g₀ ∧ Model.card N₀ = Model.card B.M ∧ ys.length = n ∧
          (∀ y ∈ ys, D.realizes N₀ (g₀.comp B.copy) y) ∧
          ∀ i : Fin ys.length,
            ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N₀.carrier)
              (b : Language.Embedding K.τ B.M.carrier M'.carrier),
              K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ (∀ x, k (b x) = g₀ x) ∧
              (∀ j : Fin ys.length, j < i → ∃ y, k y = ys.get j) ∧
              ∀ y, k y ≠ ys.get i := by
  refine ⟨2 ^ D.lam0, Cardinal.cantor _, ?_⟩
  intro T B hBW hB n
  obtain ⟨μ, hμ, -, -, hBc⟩ := hBW.card_eq
  obtain ⟨N₀, g₀, ys, h1, h2, h3, h4⟩ :=
    infra_10_7_known_product_at K D hD hD0 μ (hPS.1 μ hμ) (hlev μ hμ) n B hB hBc
  exact ⟨N₀, g₀, ys, h1, h2, h3.trans hBc.symm, h4⟩

end
end AEC
end

/-! ### From infra_10_7_st_copies -/
section
/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:330-338
- step: Inside B choose lists x_i, i < θ ... Saturation realizes its joint diagram inside B.
- excerpt: Inside B choose lists $ x_{i}, i \textless$ θ, so that every $ D^{K} (x_{i},$ Z) equals $ D^{K}$ (x, Z) and all the $ x_{i}$ together are independent over $ M_{0}.$ To make the successor choice, include in the bounded match the entire enumeration of $ M_{0},$ Z, and all earlier copies. The original x, being independent over P (B), is independent from those earlier copies. Saturation realizes its joint diagram inside B. Diagram equality is witnessed by an isomorphism, so it preserves every finite independence comparison over $ M_{0}.$ The total parameters at every choice are bounded at the level of B.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

private theorem stc_list_map_eq {α β : Type u} (f : α → β) :
    ∀ xs : List β, (∀ a ∈ xs, ∃ b, f b = a) → ∃ l : List α, l.map f = xs
  | [], _ => ⟨[], rfl⟩
  | a :: as, h => by
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨l, hl⟩ := stc_list_map_eq f as (fun c hc => h c (List.mem_cons_of_mem a hc))
    exact ⟨b :: l, by simp [hb, hl]⟩

/-- Finite independence is invariant under permutation (products are permutation invariant). -/
private theorem stc_fi_perm {K : AbstractElementaryClass.{u}} (D : MinimalTypeData K)
    (hD : D.ProductAxioms) (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    {xs ys : List M.carrier} (hp : xs.Perm ys) (h : FiniteIndependent D M incl xs) :
    FiniteIndependent D M incl ys := by
  refine ⟨hp.nodup_iff.mp h.nodup, fun a ha => h.inP a (hp.mem_iff.mpr ha), ?_⟩
  intro N f0 g ws hN hf0 hg hc hface hmap
  have hr : ∀ a ∈ xs, ∃ b, g b = a := by
    intro a ha
    have : a ∈ ws.map g := hmap ▸ hp.mem_iff.mp ha
    obtain ⟨b, -, hb⟩ := List.mem_map.mp this
    exact ⟨b, hb⟩
  obtain ⟨vs, hvs⟩ := stc_list_map_eq g xs hr
  have hP := h.product N f0 g vs hN hf0 hg hc hface hvs
  have hvw : vs.Perm ws := (List.map_perm_map_iff g.injective).mp (by rw [hvs, hmap]; exact hp)
  exact hD.perm N f0 vs ws hvw hP

/-- Strong maps over `M₀` reflect finite independence of lists of points. -/
private theorem stc_fi_reflect {K : AbstractElementaryClass.{u}} (D : MinimalTypeData K)
    (M M' : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (f : Language.Embedding K.τ M.carrier M'.carrier) (hf : K.Strong f)
    (F : List M.carrier) (hpts : ∀ a ∈ F, InPointSet D M incl a)
    (hI : FiniteIndependent D M' (f.comp incl) (F.map f)) : FiniteIndependent D M incl F := by
  refine ⟨(List.nodup_map_iff f.injective).mp hI.nodup, hpts, ?_⟩
  intro N f0 g ys hN hf0 hg hcardN hface hmap
  have hg' : K.Strong (f.comp g) := K.strong_trans g f hg hf
  have hface' : (f.comp g).comp f0 = f.comp incl := by
    rw [show (f.comp g).comp f0 = f.comp (g.comp f0) from rfl, hface]
  have hmap' : ys.map (f.comp g) = F.map f := by
    calc
      ys.map (f.comp g) = (ys.map g).map f := by simp [List.map_map, Function.comp]
      _ = F.map f := by simp [hmap]
  exact hI.product N f0 (f.comp g) ys hN hf0 hg' hcardN hface' hmap'

/-- Copies of `x` inside `B` by saturation: `θ` lists in `B` with the joint diagram of `x` with
`Z`, all together independent over `M₀`. Only the closed level of the underlying model is
used; its copy need not belong to a previously chosen fixed-diagram scheme. -/
theorem infra_10_7_st_copies (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    (μ : Cardinal.{u})
    (hcl : ClosedLevel K (singleModelData_of_categorical K).E
      (singleModelData_of_categorical K).D (singleModelData_of_categorical K).g μ)
    (hlμ : D.lam0 < μ) :
    ∀ (B : PointedModel K D) (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier),
      Model.card B.M = μ → K.Mem B.M → K.Mem N → K.Strong g →
      ∀ xs : List N.carrier, (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
        (∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
          FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) →
      ∀ (β : Type u) (Z : β → B.M.carrier) (θ : Cardinal.{u}), θ.IsRegular → #β < θ →
        θ < D.lam0 →
        ∃ x : θ.ord.ToType → List B.M.carrier, ∃ hx : ∀ i, (x i).length = xs.length,
          (∀ i, JointAgree (singleModelData_of_categorical K).D D.lam0 ((x i).get ∘ Fin.cast (hx i).symm)
            (xs.get) Z (g ∘ Z)) ∧
          ∀ l : List θ.ord.ToType, l.Nodup →
            FiniteIndependent D B.M B.copy (l.flatMap x) := by
  classical
  intro B N g hcB hBm hN hg xs hxs hind β Z θ hθ hβ hθl
  set P := singleModelData_of_categorical K
  have hμ : μ ∈ P.eligible := ⟨hcl.closure, hcl.ls_lt⟩
  have hinf0 : ℵ₀ ≤ D.lam0 := (hasLSTBound_lsNumber K).1.trans hls0
  have hθ0 : ℵ₀ ≤ θ := hθ.aleph0_le
  -- one successor choice for every bounded parameter set (aec.tex 4080, saturation)
  have S' : ∀ Par : Set B.M.carrier, ∃ y : List B.M.carrier, #Par < μ →
      ∃ k : Language.Embedding K.τ B.M.carrier N.carrier,
        K.Strong k ∧ (∀ p ∈ Par, k p = g p) ∧ y.map k = xs := by
    intro Par
    by_cases h : #Par < μ
    · obtain ⟨y, k, hk⟩ := infra_10_7_st_copies_step K hμ B.M N hBm hN hcB g hg xs Par h
      exact ⟨y, fun _ => ⟨k, hk⟩⟩
    · exact ⟨[], fun h' => (h h').elim⟩
  choose Y hY using S'
  -- the parameters at stage `i`: `M₀`, `Z`, and all earlier copies
  let Par : (i : θ.ord.ToType) → (∀ j, j < i → List B.M.carrier) → Set B.M.carrier :=
    fun i prev => Set.range B.copy ∪ Set.range Z ∪
      ⋃ j : {j : θ.ord.ToType // j < i}, {a | a ∈ prev j.1 j.2}
  obtain ⟨x, hxeq⟩ : ∃ x : θ.ord.ToType → List B.M.carrier,
      ∀ i, x i = Y (Par i (fun j _ => x j)) :=
    ⟨_, fun i => WellFounded.fix_eq (wellFounded_lt (α := θ.ord.ToType))
      (fun i prev => Y (Par i prev)) i⟩
  -- the total parameters at every choice are bounded at the level of `B`
  have hPar : ∀ i, #(Par i (fun j _ => x j)) < μ := by
    intro i
    have h1 : #(Set.range B.copy) ≤ D.lam0 :=
      Cardinal.mk_range_le.trans (le_of_eq (by simpa [Model.card] using D.card_eq))
    have h2 : #(Set.range Z) ≤ D.lam0 := Cardinal.mk_range_le.trans (hβ.trans hθl).le
    have h3 : #(⋃ j : {j : θ.ord.ToType // j < i}, {a | a ∈ x j.1}) ≤ D.lam0 := by
      refine (Cardinal.mk_iUnion_le _).trans ?_
      have hs : #{j : θ.ord.ToType // j < i} ≤ θ :=
        (Cardinal.mk_subtype_le _).trans (Cardinal.mk_ord_toType θ).le
      have hf : (⨆ j : {j : θ.ord.ToType // j < i}, #({a | a ∈ x j.1} : Set B.M.carrier)) ≤ ℵ₀ :=
        ciSup_le' fun j => (List.finite_toSet (x j.1)).lt_aleph0.le
      calc _ ≤ θ * ℵ₀ := mul_le_mul' hs hf
        _ = θ := Cardinal.mul_eq_left hθ0 hθ0 (by simp)
        _ ≤ D.lam0 := hθl.le
    have : #(Par i (fun j _ => x j)) ≤ D.lam0 := by
      refine (Cardinal.mk_union_le _ _).trans ?_
      refine (add_le_add ((Cardinal.mk_union_le _ _).trans (add_le_add h1 h2)) h3).trans ?_
      rw [Cardinal.add_eq_self hinf0, Cardinal.add_eq_self hinf0]
    exact this.trans_lt hlμ
  have hk : ∀ i, ∃ k : Language.Embedding K.τ B.M.carrier N.carrier, K.Strong k ∧
      (∀ p ∈ Par i (fun j _ => x j), k p = g p) ∧ (x i).map k = xs := by
    intro i
    obtain ⟨k, hk1, hk2, hk3⟩ := hY _ (hPar i)
    exact ⟨k, hk1, hk2, by rw [hxeq i]; exact hk3⟩
  have hx : ∀ i, (x i).length = xs.length := by
    intro i
    obtain ⟨k, -, -, hk3⟩ := hk i
    rw [← hk3, List.length_map]
  refine ⟨x, hx, ?_, ?_⟩
  · -- every `D^K(x_i, Z)` equals `D^K(x, Z)`: the isomorphism carries the joint diagram
    intro i
    obtain ⟨k, hk1, hk2, hk3⟩ := hk i
    refine JointAgree.of_strong (SD := P.D) D.lam0 k hk1 _ _ (fun j => ?_) Z (g ∘ Z)
      (fun z => hk2 _ (Or.inl (Or.inr ⟨z, rfl⟩)))
    have := List.get_of_eq hk3.symm j
    simpa [List.get_eq_getElem] using this.symm
  · -- all the `x_i` together are independent over `M₀`
    have base : FiniteIndependent D B.M B.copy [] := by
      refine ⟨List.nodup_nil, fun a ha => by simp at ha, ?_⟩
      intro N' f0 g' ys _ _ _ _ _ hmap
      rw [List.map_eq_nil_iff.mp hmap]
      exact D.empty N' f0
    have main : ∀ n (l : List θ.ord.ToType), l.length = n → l.Nodup →
        FiniteIndependent D B.M B.copy (l.flatMap x) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro l hln hnd
        by_cases hnil : l = []
        · subst hnil; simpa using base
        have hfs : l.toFinset.Nonempty := by
          obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hnil
          exact ⟨a, List.mem_toFinset.mpr ha⟩
        set i := l.toFinset.max' hfs with hi_def
        have hil : i ∈ l := List.mem_toFinset.mp (Finset.max'_mem _ hfs)
        have hlen : (l.erase i).length < n := by
          rw [List.length_erase_of_mem hil, ← hln]
          exact Nat.sub_lt (List.length_pos_of_mem hil) Nat.one_pos
        have hF := ih _ hlen (l.erase i) rfl (hnd.erase i)
        set F := (l.erase i).flatMap x
        have hlt : ∀ j ∈ l.erase i, j < i := by
          intro j hj
          obtain ⟨hji, hjl⟩ := (hnd.mem_erase_iff).mp hj
          exact lt_of_le_of_ne (Finset.le_max' _ _ (List.mem_toFinset.mpr hjl)) hji
        obtain ⟨k, hk1, hk2, hk3⟩ := hk i
        have hFk : ∀ a ∈ F, k a = g a := by
          intro a ha
          obtain ⟨j, hj, haj⟩ := List.mem_flatMap.mp ha
          exact hk2 a (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hlt j hj⟩, haj⟩))
        have hcomp : g.comp B.copy = k.comp B.copy := by
          ext m
          exact (hk2 _ (Or.inl (Or.inl ⟨m, rfl⟩))).symm
        have hI := hind F hF
        have hlist : F.map g ++ xs = (F ++ x i).map k := by
          rw [List.map_append, ← hk3]
          congr 1
          exact List.map_congr_left (fun a ha => (hFk a ha).symm)
        rw [hlist, hcomp] at hI
        have hcard : D.lam0 ≤ Model.card B.M := hcB ▸ hlμ.le
        have hFi : FiniteIndependent D B.M B.copy (F ++ x i) :=
          stc_fi_reflect D B.M N B.copy k hk1 _ (fun a ha =>
            point_of_image K D hD B.M N B.copy (k.comp B.copy) k hBm hN B.copy_strong hk1 rfl
              hcard hls0 (hI.inP (k a) (List.mem_map_of_mem ha))) hI
        have hp1 : (F ++ x i).Perm ((i :: l.erase i).flatMap x) := by
          simpa [List.flatMap_cons] using List.perm_append_comm
        have hp2 : ((i :: l.erase i).flatMap x).Perm (l.flatMap x) :=
          List.Perm.flatMap_right x (List.perm_cons_erase hil).symm
        exact stc_fi_perm D hD B.M B.copy (hp1.trans hp2) hFi
    exact fun l hl => main _ l rfl hl

end
end AEC
end

/-! ### From infra_10_7_same_type -/
section
/-!
- result: Proposition 10.7 (Change of base for the geometry)
- source: source/openai-tex/build/sections/10-geometry.tex:308-309
- step: Since $ D^{K} $ (x, Z) \(= D^{K} (x_{j},\) Z), the two candidate types over B agree on every test of the uniform comparison size. Bounded testing makes their full types equal.
- interpretation (Dec 8, NOT a repair of the English proof): "a sufficiently closed level much
  larger than λ₀" (aec.tex 4074) is read as Prop 6.15's "closed under the bounds below with that
  cardinal included in their fixed input data". The converse's last step "Bounded testing makes
  their full types equal" (aec.tex 4090) needs the level closed under the testing bounds; our
  bounded testing (`TestingBoundAt`) holds only on such levels. So B's level must lie in an
  unbounded set T ⊆ W.eligible of levels above λ₀ closed under W's testing function
  (`general_tail_closed_under`), NOT merely be any eligible level ≥ a threshold. This is reading
  the paper's own closure condition, not patching a gap.
- excerpt: For the converse let x be a finite list independent over P (B). Fix a parameter test Z ⊆ B large enough to be used in the uniform comparison of the type of x over B, but with |Z| < λ₀. ... A known product of the $ p^{B} $ has this same joint diagram with Z ... Since $ D^{K} $ (x, Z) \(= D^{K} (x_{j},\) Z), the two candidate types over B agree on every test of the uniform comparison size. Bounded testing makes their full types equal. This proves the converse.

A list `xs` independent over `P(B)` has, over `B`, the type of a known product `ys` of copies of
`p^B` of the same length: the two extensions amalgamate over `B` with `xs` sent to `ys`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The base-change comparison at a specified closed level. The proof uses the underlying
models and their actual common copy, not membership in one fixed-diagram scheme. -/
theorem infra_10_7_same_type_at (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    (μ : Cardinal.{u})
    (hcl : ClosedLevel K (singleModelData_of_categorical K).E
      (singleModelData_of_categorical K).D (singleModelData_of_categorical K).g μ)
    (hlt : D.lam0 < μ) :
    ∀ (B : PointedModel K D) (N : Model K.τ)
        (g : Language.Embedding K.τ B.M.carrier N.carrier),
        Model.card B.M = μ → K.Mem B.M → K.Mem N → K.Strong g → Model.card N = Model.card B.M →
        ∀ xs : List N.carrier, (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
          (∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
              FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) →
        ∀ (N₀ : Model K.τ) (g₀ : Language.Embedding K.τ B.M.carrier N₀.carrier)
          (ys : List N₀.carrier),
          K.Mem N₀ → K.Strong g₀ → Model.card N₀ = Model.card B.M → ys.length = xs.length →
          (∀ y ∈ ys, D.realizes N₀ (g₀.comp B.copy) y) →
          (∀ i : Fin ys.length,
            ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N₀.carrier)
              (b : Language.Embedding K.τ B.M.carrier M'.carrier),
              K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ (∀ x, k (b x) = g₀ x) ∧
              (∀ j : Fin ys.length, j < i → ∃ y, k y = ys.get j) ∧
              ∀ y, k y ≠ ys.get i) →
          ∃ (N' : Model K.τ) (h : Language.Embedding K.τ N.carrier N'.carrier)
            (h₀ : Language.Embedding K.τ N₀.carrier N'.carrier),
            K.Mem N' ∧ K.Strong h ∧ K.Strong h₀ ∧ (∀ x, h (g x) = h₀ (g₀ x)) ∧
            xs.map h = ys.map h₀ := by
  intro B N g hμ hB hN hg hNc xs hpts hindep N₀ g₀ ys hN₀ hg₀ hcN₀ hlen hreal hwit
  have hcardB : D.lam0 < Model.card B.M := hμ ▸ hlt
  have hBc : ∀ ρ, aleph0 ≤ ρ → ρ < μ →
      (singleModelData_of_categorical K).D.t ρ ≤ Model.card B.M :=
    fun ρ h0 hρ => hμ ▸ (hcl.t_lt h0 hρ).le
  have hBl : ∀ ρ, aleph0 ≤ ρ → ρ < D.lam0 →
      (singleModelData_of_categorical K).D.t ρ ≤ Model.card B.M :=
    fun ρ h0 hρ => (hD0.closedLevel.t_lt h0 hρ).le.trans hcardB.le
  -- the uniform comparison size fits below λ₀ (aec.tex 4078)
  have hls : aleph0 ≤ lsNumber K := (hasLSTBound_lsNumber K).1
  have hsz : (singleModelData_of_categorical K).g aleph0 + lsNumber K < D.lam0 :=
    Cardinal.add_lt_of_lt (hD0.1.le) (hD0.closedLevel.g_lt le_rfl hD0.1) hD0.closedLevel.ls_lt
  have hθl : Order.succ ((singleModelData_of_categorical K).g aleph0 + lsNumber K) < D.lam0 := by
    obtain ⟨ℓ, -, h1, h2⟩ := hD0.2.2.2 _ hsz
    exact (Order.succ_le_of_lt h1).trans_lt h2
  have hθreg : (Order.succ ((singleModelData_of_categorical K).g aleph0 + lsNumber K)).IsRegular :=
    Cardinal.isRegular_succ (hls.trans le_add_self)
  have htest : ∀ (β : Type u), #β ≤ (singleModelData_of_categorical K).g aleph0 + lsNumber K →
      ∀ Z : β → B.M.carrier, JointAgree (singleModelData_of_categorical K).D D.lam0 xs.get
        (ys.get ∘ Fin.cast hlen.symm) (g ∘ Z) (g₀ ∘ Z) := by
    intro β hβ Z
    have hβθ : #β < Order.succ ((singleModelData_of_categorical K).g aleph0 + lsNumber K) :=
      hβ.trans_lt (Order.lt_succ _)
    obtain ⟨x, hx, hagree, hindx⟩ := infra_10_7_st_copies K D hD hD0 hls0 μ hcl hlt
      B N g hμ hB hN hg xs hpts hindep β Z _ hθreg hβθ hθl
    obtain ⟨Ns, s, fs, xN, hNs, hfs, hNsc, d, hs, hsc, hsZ, hxN, C, -⟩ :=
      infra_10_7_st_chain K D hD hD0 hls0 B hB hcardB β Z _ hθreg hβθ hθl x xs.length hx hindx
    obtain ⟨j, hj⟩ := infra_10_7_st_local K D hD hD0 hls0 B hB hcardB (hμ ▸ hcl.cat) β Z _ hθreg
      hβθ hθl x xs.length hx hindx Ns s fs xN hNs hfs hNsc d hs hsc hsZ hxN C
    have hk := infra_10_7_st_known K D hD hD0 hls0 B hB N₀ g₀ ys hN₀ hg₀ hreal hwit β Z
      (hβ.trans hsz.le)
    have hu := infra_10_7_st_uniq K D hD hD0 hls0 μ hcl B hμ hB B.M N₀
      (Language.Embedding.refl K.τ B.M.carrier) g₀ hB hN₀ (K.strong_refl _ hB) hg₀ (x j) ys
      xs.length (hx j) hlen β Z hj hk
    have hc := hagree j
    exact JointAgree.trans hB hBl hc.symm hu
  obtain ⟨N', h, h₀, hN', hh, hh₀, -, hcomm, hmap⟩ :=
    infra_10_7_st_testing_level K D hD0 μ hcl B.M N N₀ hμ (hNc.trans hμ) (hcN₀.trans hμ) hB g g₀ hN hN₀ hg hg₀ xs.length
      xs.get (ys.get ∘ Fin.cast hlen.symm) htest
  refine ⟨N', h, h₀, hN', hh, hh₀, hcomm, ?_⟩
  apply List.ext_get (by simp [hlen])
  intro i h1 h2
  simpa using hmap ⟨i, by simpa using h1⟩


end
end AEC
end
