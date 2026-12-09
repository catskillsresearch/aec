module

public import AEC.Section7.infra_79s_galois_trans
public import AEC.Section7.GeneralIsolation

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: mixed Löwenheim–Skolem pairs — a level-λ pair inside a level-κ pair covering a given small part
- excerpt: aec.tex 2969 "Mixed Löwenheim--Skolem supplies the requested level-λ pairs."
- note: piece of `infra_78s_sc_close`; general-scheme counterpart of `infra_78_mixed_ls_pair` (MixedLevel.lean). Stub (Dec 8). Planned proof: Definition 5.2(2) mixed downward closure twice and factorization through the image (`infra_79s_factorImage`).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Mixed Löwenheim–Skolem pair (scheme).** -/
theorem infra_78s_scc_pair {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible) (hμκ : μ ≤ κ) {X Y : W.Object κ hκ}
    (j : SystemArrow K S (W.asSystem hκ X) (W.asSystem hκ Y)) (hj : W.permitted (X := X) (Y := Y) j)
    (A0 : Set (Occurrence K S (W.asSystem hκ X))) (B0 : Set (Occurrence K S (W.asSystem hκ Y)))
    (hA : #A0 ≤ μ) (hB : #B0 ≤ μ) :
    ∃ (A V : W.Object μ hμ)
      (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ X))
      (fv : SystemArrow K S (W.asSystem hμ V) (W.asSystem hκ Y))
      (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ V)),
      W.permitted (X := A) (Y := X) fa ∧ W.permitted (X := V) (Y := Y) fv ∧
      W.permitted (X := A) (Y := V) incl ∧
      SystemArrow.comp incl fv = SystemArrow.comp fa j ∧
      A0 ⊆ Set.range fa.mapOcc ∧ B0 ⊆ Set.range fv.mapOcc ∧
      #(Set.range fa.mapOcc) ≤ μ ∧ #(Set.range fv.mapOcc) ≤ μ := by
  sorry

end
end AEC
