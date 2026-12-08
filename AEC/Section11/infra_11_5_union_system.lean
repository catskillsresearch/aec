module

public import AEC.Section11.Lemma115

/-!
- result: Lemma 11.5, unions of same-level chains in G_L: the componentwise union with the union pieces
- excerpt: aec.tex 4376 "Every finite independent sublist and every finite dependence witness occurs at a stage. The resulting union pieces are independent and span every vertex of the componentwise union. Each contains µ elements from the first stage and has size at most µ, so all pieces still have size µ."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_5_union_system (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (μ : Cardinal.{u}) (hμ : D.lam0 ≤ μ)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ≤ μ)
    (X : I → GeometricSystem K n L) (P : ∀ i, (X i).IsPointed D) (hX : ∀ i, (X i).UniformAt μ)
    (f : ∀ {i j : I}, i ≤ j → PointedSystemMap (P i) (P j))
    (hf : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t,
      (f (hij.trans hjk)).onVertex t = ((f hjk).onVertex t).comp ((f hij).onVertex t))
    (R : ∀ i s, s ∈ L → Set ((X i).vertex s).carrier) (hR : ∀ i, (X i).IsWitnessingPartition (R i))
    (hRf : ∀ {i j : I} (hij : i ≤ j) s (hs : s ∈ L), (f hij).onVertex s '' R i s hs ⊆ R j s hs) :
    ∃ (U : GeometricSystem K n L) (PU : U.IsPointed D) (g : ∀ i, PointedSystemMap (P i) PU),
      U.UniformAt μ ∧
      (∀ {i j : I} (hij : i ≤ j) t, ((g j).onVertex t).comp ((f hij).onVertex t) = (g i).onVertex t) ∧
      (∀ t (y : (U.vertex t).carrier), ∃ i x, (g i).onVertex t x = y) ∧
      ∀ s (hs : s ∈ L), U.piece s hs = ⋃ i, (g i).onVertex s '' R i s hs := by
  sorry

end
end AEC
