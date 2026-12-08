module

public import AEC.Section11.Lemma115

/-!
- result: Lemma 11.5, unions of same-level chains in G_L: the union maps by an arrow into every common upper bound
- excerpt: aec.tex 4378 "If each stage maps by an arrow into Z, a finite tuple independent over the lower span of the union is independent over the lower span at any stage containing it. Its image is independent over D_t(Z). The componentwise AEC common-upper-bound axiom supplies the strong maps, so the union map is an arrow. This argument also permits a larger level for Z."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_5_union_upper (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (μ : Cardinal.{u}) (hμ : D.lam0 ≤ μ)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ≤ μ)
    (X : I → GeometricSystem K n L) (P : ∀ i, (X i).IsPointed D) (hX : ∀ i, (X i).UniformAt μ)
    (f : ∀ {i j : I}, i ≤ j → PointedSystemMap (P i) (P j))
    (hf : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t,
      (f (hij.trans hjk)).onVertex t = ((f hjk).onVertex t).comp ((f hij).onVertex t))
    (R : ∀ i s, s ∈ L → Set ((X i).vertex s).carrier) (hR : ∀ i, (X i).IsWitnessingPartition (R i))
    (hRf : ∀ {i j : I} (hij : i ≤ j) s (hs : s ∈ L), (f hij).onVertex s '' R i s hs ⊆ R j s hs)
    (U : GeometricSystem K n L) (PU : U.IsPointed D) (g : ∀ i, PointedSystemMap (P i) PU)
    (hU : U.UniformAt μ)
    (hg : ∀ {i j : I} (hij : i ≤ j) t,
      ((g j).onVertex t).comp ((f hij).onVertex t) = (g i).onVertex t)
    (hcov : ∀ t (y : (U.vertex t).carrier), ∃ i x, (g i).onVertex t x = y)
    (hpiece : ∀ s (hs : s ∈ L), U.piece s hs = ⋃ i, (g i).onVertex s '' R i s hs) :
    ∀ ν, μ ≤ ν → ∀ (Z : GeometricSystem K n L) (PZ : Z.IsPointed D), Z.UniformAt ν →
      ∀ (h : ∀ i, PointedSystemMap (P i) PZ),
        (∀ {i j : I} (hij : i ≤ j) t,
          ((h j).onVertex t).comp ((f hij).onVertex t) = (h i).onVertex t) →
        ∃ v : PointedSystemMap PU PZ, ∀ i t,
          (v.onVertex t).comp ((g i).onVertex t) = (h i).onVertex t := by
  sorry

end
end AEC
