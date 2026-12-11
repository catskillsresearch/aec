module

public import AEC.Section9.ResultsSupport

/-!
- result: Theorem 9.8 (Exact boundary lifting)
- source: AEC/Section9/text.md:228
- step: For each finite n, at further sufficiently closed levels every boundary isomorphism $h \colon \partial J \overset{\simeq}{\longrightarrow} \partial K$ between $C_n$-objects at the same level extends to an isomorphism $J \simeq K$ onto the given target.
- excerpt: For each finite n, at further sufficiently closed levels every boundary isomorphism $h \colon \partial J \overset{\simeq}{\longrightarrow} \partial K$ between $C_n$-objects at the same level extends to an isomorphism $J \simeq K$ onto the given target. All the prescribed marks and bounded named data are preserved.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_8_above (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (n : ℕ) (C : CubeScheme K n)
    (hC : C.IsMarked) {B : SingleModelData K} {r : StationaryPrescription K _ B.scheme}
    {p : StationaryPrescription K _ C.W} (hIter : CubeScheme.IteratedIncrement B.scheme r n C p) :
    ∃ T, ∃ hT : Tail C.W.eligible T,
      ∀ μ (hμ : μ ∈ T) (J Kf : C.W.Object μ (Tail.mem hT hμ))
        (h : BoundaryMap K (C.faces _ J) (C.faces _ Kf)), IsBoundaryIso h →
        ∃ e : SystemArrow K (cubeShape.{u} n) (C.W.asSystem _ J) (C.W.asSystem _ Kf),
          C.W.IsStructIso (X := J) (Y := Kf) e ∧
          ∀ (s : Set (Fin n)) (hs : IsProper s) (x : ((C.faces _ J).obj s).carrier),
            e.onVertex ⟨s⟩ x = h.onFace hs x := by
  sorry

end
end AEC
