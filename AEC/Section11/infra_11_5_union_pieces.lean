module

public import AEC.Section11.Lemma115

/-!
- result: Lemma 11.5, unions of same-level chains in G_L: compatible witnessing partitions along the chain
- excerpt: aec.tex 4376 "For a continuous chain, extend witnessing pieces successively using Lemma 11.4, and take their unions at limit stages. ... For a chain which is not initially continuous, insert its earlier unions: the preceding construction applies recursively"
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_5_union_pieces (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) (μ : Cardinal.{u}) (hμ : D.lam0 ≤ μ)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ≤ μ)
    (X : I → GeometricSystem K n L) (P : ∀ i, (X i).IsPointed D) (hX : ∀ i, (X i).UniformAt μ)
    (f : ∀ {i j : I}, i ≤ j → PointedSystemMap (P i) (P j))
    (hf : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t,
      (f (hij.trans hjk)).onVertex t = ((f hjk).onVertex t).comp ((f hij).onVertex t)) :
    ∃ R : ∀ i s, s ∈ L → Set ((X i).vertex s).carrier, (∀ i, (X i).IsWitnessingPartition (R i)) ∧
      ∀ {i j : I} (hij : i ≤ j) s (hs : s ∈ L), (f hij).onVertex s '' R i s hs ⊆ R j s hs := by
  sorry

end
end AEC
