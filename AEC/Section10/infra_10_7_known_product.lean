module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.infra_10_6_pB

/-!
- result: Proposition 10.7 (Change of base for the geometry)
- source: aec.tex:4078 (proof of Proposition 10.7)
- step: A product can be witnessed by successive free realizations in models containing all preceding entries.
- excerpt: Proof. A product can be witnessed by successive free realizations in models containing all preceding entries. Each realization is outside that model by Lemma 10.1. ... A known product of the $ p^{B} $ has this same joint diagram with Z: products of free lifts are free lifts of products, and one may restrict the resulting type to $ M_{0} $ together with Z.

A known product of `n` copies of `p^B` over a large pointed `B`: successive free realizations
`ys_0, …, ys_{n-1}` in one extension `N₀`, each realizing `p₀` and outside a strong submodel of
`N₀` containing `B` and the preceding entries (Proposition 10.6: `p^B` exists, as the mixed free
extension of `p₀`; Lemma 10.1 keeps it nonalgebraic).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

private theorem realizes_map {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M N : Model K.τ)
    (f : Language.Embedding K.τ D.M0.carrier M.carrier)
    (g : Language.Embedding K.τ M.carrier N.carrier)
    (hM : K.Mem M) (hN : K.Mem N) (hf : K.Strong f) (hg : K.Strong g) {x : M.carrier}
    (hx : D.realizes M f x) : D.realizes N (g.comp f) (g x) := by
  have h := (hD.map_strong M N f g [x] hM hN hf hg).mp ((D.singleton M f x).mpr hx)
  simpa [D.singleton] using h

/-- "A product can be witnessed by successive free realizations in models containing all
preceding entries": realize `p^H` over the current object `H` (Proposition 10.6), then continue
over the host of that realization, which contains `H` and the entry just realized. -/
private theorem successive (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (W : WorkingScheme K oneVertexShape.{u}) (C : PointedCopies D W)
    (hP : ∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ),
      ∃ q : TupleOver K oneVertexShape.{u} W hμ B,
        q.ν = μ ∧ Nonempty (q.idx ≃ PUnit.{u + 1}) ∧ q.NonAlg ∧ q.ExtendsP0 D C) :
    ∀ (n : ℕ) (ν : Cardinal.{u}) (hν : ν ∈ W.eligible) (H : W.Object ν hν),
      ∃ (N₀ : Model K.τ)
        (g₀ : Language.Embedding K.τ ((W.asSystem hν H).obj PUnit.unit).carrier N₀.carrier)
        (ys : List N₀.carrier),
        K.Mem N₀ ∧ K.Strong g₀ ∧ Model.card N₀ = ν ∧ ys.length = n ∧
        (∀ y ∈ ys, D.realizes N₀ (g₀.comp (C.copy H)) y) ∧
        ∀ i : Fin ys.length,
          ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N₀.carrier)
            (b : Language.Embedding K.τ ((W.asSystem hν H).obj PUnit.unit).carrier M'.carrier),
            K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ (∀ x, k (b x) = g₀ x) ∧
            (∀ j : Fin ys.length, j < i → ∃ y, k y = ys.get j) ∧
            ∀ y, k y ≠ ys.get i := by
  intro n
  induction n with
  | zero =>
    intro ν hν H
    have hM : K.Mem ((W.asSystem hν H).obj PUnit.unit) := (W.asSystem hν H).inK PUnit.unit
    refine ⟨_, Language.Embedding.refl K.τ _, [], hM, K.strong_refl _ hM, W.vertex_card hν H PUnit.unit, rfl, by simp, ?_⟩
    intro i
    exact absurd i.isLt (by simp)
  | succ n ih =>
    intro ν hν H
    obtain ⟨q, hqν, ⟨eq⟩, hna, hext⟩ := hP ν hν H
    obtain ⟨N₀, g₁, ys', hN₀, hg₁, hcN₀, hlen, hreal, hwit⟩ := ih q.ν q.hν q.host
    have hH : K.Mem ((W.asSystem hν H).obj PUnit.unit) := (W.asSystem hν H).inK PUnit.unit
    have hH₁ : K.Mem ((W.asSystem q.hν q.host).obj PUnit.unit) :=
      (W.asSystem q.hν q.host).inK PUnit.unit
    have ha : K.Strong (q.incl.onVertex PUnit.unit) := q.incl.onVertex_strong PUnit.unit
    have hcopy : (q.incl.onVertex PUnit.unit).comp (C.copy H) = C.copy q.host := by
      ext x
      exact C.arrow H q.host q.incl q.incl_arrow x
    let i0 : q.idx := eq.symm PUnit.unit
    let y0 : ((W.asSystem q.hν q.host).obj PUnit.unit).carrier := (q.val i0).2
    have hy0 : D.realizes _ ((q.incl.onVertex PUnit.unit).comp (C.copy H)) y0 := hext i0
    have hout0 : ∀ x, q.incl.onVertex PUnit.unit x ≠ y0 := hna i0
    refine ⟨N₀, g₁.comp (q.incl.onVertex PUnit.unit), g₁ y0 :: ys', hN₀,
      K.strong_trans _ _ ha hg₁, hcN₀.trans hqν, by simp [hlen], ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · have := realizes_map D hD _ N₀ _ g₁ hH₁ hN₀
          (K.strong_trans _ _ (C.strong H) ha) hg₁ hy0
        simpa [Language.Embedding.comp_assoc] using this
      · have := hreal y hy
        rw [← hcopy] at this
        simpa [Language.Embedding.comp_assoc] using this
    · rintro ⟨_ | j, hj⟩
      · refine ⟨_, g₁.comp (q.incl.onVertex PUnit.unit), Language.Embedding.refl K.τ _, hH,
          K.strong_trans _ _ ha hg₁, K.strong_refl _ hH, fun x => rfl, ?_, ?_⟩
        · rintro ⟨j, hj'⟩ hlt
          exact absurd hlt (Nat.not_lt_zero _)
        · intro y hy
          exact hout0 y (g₁.injective (by simpa using hy))
      · have hj' : j < ys'.length := by simpa using hj
        obtain ⟨M', k, b₁, hM', hk, hb₁, hkb, hprev, hout⟩ := hwit ⟨j, hj'⟩
        refine ⟨M', k, b₁.comp (q.incl.onVertex PUnit.unit), hM', hk,
          K.strong_trans _ _ ha hb₁, fun x => by simp [hkb], ?_, ?_⟩
        · rintro ⟨_ | j', hj''⟩ hlt
          · exact ⟨b₁ y0, by simpa using hkb y0⟩
          · have hlt' : j' < j := by
              have : j' + 1 < j + 1 := hlt
              omega
            obtain ⟨y, hy⟩ := hprev ⟨j', by simpa using hj''⟩ hlt'
            exact ⟨y, by simpa using hy⟩
        · intro y hy
          exact hout y (by simpa using hy)

theorem infra_10_7_known_product (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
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
  obtain ⟨hP, -, -⟩ := infra_10_6_pB K D hD hD0 W hW hlev hne C hPS
  refine ⟨2 ^ D.lam0, Cardinal.cantor _, ?_⟩
  intro T B hBW hB n
  obtain ⟨μ, hμ, X, -, -, rfl⟩ := hBW
  obtain ⟨N₀, g₀, ys, h1, h2, h3, h4⟩ := successive K D hD W C hP n μ hμ X
  exact ⟨N₀, g₀, ys, h1, h2, h3.trans (W.vertex_card hμ X PUnit.unit).symm, h4⟩

end
end AEC
