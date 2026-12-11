module

public import AEC.Section9.ResultsSupport

/-!
- result: Theorem 9.6 (Amalgamated boundary completion)
- source: AEC/Section9/text.md:92
- step: If $J$ and $K$ are $C_n$-objects at the same level and $h \colon \partial J \to \partial K$ is a boundary map, there are arrows $K \to K^{\ast}$, $J \to K^{\ast}$ in $C_n$ such that the second restricts to the composite of $h$ with the first on every proper projection.
- excerpt: If $J$ and $K$ are $C_n$-objects at the same level and $h \colon \partial J \to \partial K$ is a boundary map, there are arrows $K \to K^{\ast}$, $J \to K^{\ast}$ in $C_n$ such that the second restricts to the composite of $h$ with the first on every proper projection. The extension is in the same scheme and at the same level.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_6_above (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ) (C : CubeScheme K n)
    (hC : C.IsMarked) {B : SingleModelData K} {r : StationaryPrescription K _ B.scheme}
    {p : StationaryPrescription K _ C.W} (hIter : CubeScheme.IteratedIncrement B.scheme r n C p) :
    ∃ T, ∃ hT : Tail C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J Kf : C.W.Object μ (Tail.mem hT hμ))
        (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)),
        ∃ (Star : C.W.Object μ (Tail.mem hT hμ))
          (toJ : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ J) (C.W.asSystem _ Star))
          (toK : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ Kf) (C.W.asSystem _ Star)),
          C.W.permitted (X := J) (Y := Star) toJ ∧ C.W.permitted (X := Kf) (Y := Star) toK ∧
          ∀ (s : Set (Fin n)) (hs : IsProper s) (x : ((C.faces _ J).obj s).carrier),
            toJ.onVertex ⟨s⟩ x = toK.onVertex ⟨s⟩ (h.onFace hs x) := by
  sorry

end
end AEC
