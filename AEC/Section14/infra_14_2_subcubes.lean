module

public import AEC.Section14.ResultsSupport
public import AEC.Section11.Repiece

/-!
- result: Lemma 14.2 (Choosing subcubes with prescribed supports)
- source: AEC/Section14/text.md:40
- step: We construct the desired subsystems by a countable closure process, on both sides and at all the finitely many vertices.
- excerpt: We construct the desired subsystems by a countable closure process, on both sides and at all the finitely many vertices. Begin with the requested sets, the fixed point, and any specified old subsystems. At every growing active label s ∈ Q, also request χ basis coordinates. In the extension version choose these outside the old selected piece.

Hypotheses (fidelity, aec.tex 5278–5330): the partitions are the fixed *witnessing global basis
partitions* ("One can choose witnessing global basis partitions ... Fix such partitions"), and the
proof uses that they are bases: "The selected pieces are subsets of the single global independent
basis and hence are independent together", "Being subsets of the same global basis proves the
relative independence requirement for their inclusions" (`hbasX`, `hbasY`). The Löwenheim–Skolem
step needs `LS(K) ≤ λ₀ < γ ≤ χ`: "Their sizes are at most χ: the LS bound, point, retained
smaller vertices, and requested data all fit within that cardinal" and Section 14's "In
particular γ > λ₀" (`hγ`, `hls0`, `hγ0`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_14_2_subcubes (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (γ χ κ : Cardinal.{u})
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (htop : Finset.univ ∈ L) (hγ : aleph0 ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hχ : γ ≤ χ) (hχκ : χ < κ)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (hsmall : ∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ χ)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hspanY : ∀ t, Y.inP t = PointClosureOf (Y.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (hface : ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
      (h.onFace s ht).toEmbedding '' HX s hs = HY s hs)
    (reqX : ∀ t : Finset (Fin n), Set (X.vertex t).carrier)
    (reqY : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier)
    (hreqX : #(Σ t, {x // x ∈ reqX t}) ≤ χ)
    (hreqY : #(Σ t, {x // x ∈ reqY t}) ≤ χ) :
    ∃ (UX UY : GeometricSystem K n L) (PUX : UX.IsPointed D) (PUY : UY.IsPointed D)
      (intoX : GeometricArrow K UX (X.repiece HX)) (intoY : GeometricArrow K UY (Y.repiece HY)),
      (∀ t, (intoX.onVertex t).comp (PUX.copy t) = PX.copy t) ∧
      (∀ t, (intoY.onVertex t).comp (PUY.copy t) = PY.copy t) ∧
      (∀ t, Function.Injective (intoX.onVertex t)) ∧
      (∀ t, Function.Injective (intoY.onVertex t)) ∧
      (∀ t x, x ∈ reqX t → ∃ y, intoX.onVertex t y = x) ∧
      (∀ t y, y ∈ reqY t → ∃ z, intoY.onVertex t z = y) ∧
      (∀ t, Model.card (X.vertex t) < κ → Function.Surjective (intoX.onVertex t)) ∧
      (∀ t, Model.card (Y.vertex t) < κ → Function.Surjective (intoY.onVertex t)) ∧
      (∀ s (hs : s ∈ L),
        intoX.onVertex s '' UX.piece s hs ⊆ HX s hs ∧
        intoY.onVertex s '' UY.piece s hs ⊆ HY s hs ∧
        (A.kappa s < κ →
          intoX.onVertex s '' UX.piece s hs = HX s hs ∧
          intoY.onVertex s '' UY.piece s hs = HY s hs) ∧
        (A.kappa s = κ → #(UX.piece s hs) = χ ∧ #(UY.piece s hs) = χ)) ∧
      (∀ s (ht : s ≠ Finset.univ),
        (h.onFace s ht).toEmbedding '' Set.range (intoX.onVertex s) =
          Set.range (intoY.onVertex s)) ∧
      ∀ (OldX OldY : GeometricSystem K n L) (POX : OldX.IsPointed D) (POY : OldY.IsPointed D)
        (oldX : GeometricArrow K OldX (X.repiece HX)) (oldY : GeometricArrow K OldY (Y.repiece HY)),
        (∀ t, (oldX.onVertex t).comp (POX.copy t) = PX.copy t) →
        (∀ t, (oldY.onVertex t).comp (POY.copy t) = PY.copy t) →
        (∀ t, Model.card (OldX.vertex t) ≤ χ) →
        (∀ t, Model.card (OldY.vertex t) ≤ χ) →
        (∀ s (hs : s ∈ L), oldX.onVertex s '' OldX.piece s hs ⊆ HX s hs) →
        (∀ s (hs : s ∈ L), oldY.onVertex s '' OldY.piece s hs ⊆ HY s hs) →
        (∀ t x, x ∈ Set.range (oldX.onVertex t) → x ∈ reqX t) →
        (∀ t y, y ∈ Set.range (oldY.onVertex t) → y ∈ reqY t) →
        ∃ (keepX : GeometricArrow K OldX UX) (keepY : GeometricArrow K OldY UY),
          keepX.IsPointed POX PUX ∧ keepY.IsPointed POY PUY ∧
          (∀ t, (intoX.onVertex t).comp (keepX.onVertex t) = oldX.onVertex t) ∧
          (∀ t, (intoY.onVertex t).comp (keepY.onVertex t) = oldY.onVertex t) ∧
          ∀ s (hs : s ∈ L), A.kappa s = κ →
            ∃ freshX : Set (X.vertex s).carrier, ∃ freshY : Set (Y.vertex s).carrier,
              #freshX = χ ∧ #freshY = χ ∧
              freshX ⊆ intoX.onVertex s '' UX.piece s hs ∧
              freshY ⊆ intoY.onVertex s '' UY.piece s hs ∧
              (∀ a ∈ freshX, ∀ b, oldX.onVertex s b ≠ a) ∧
              (∀ a ∈ freshY, ∀ b, oldY.onVertex s b ≠ a) := by
  sorry

end
end AEC
