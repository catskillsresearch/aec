module

public import AEC.Section11.Claim1112

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: aec.tex 4534
- step: "This is impossible by Claim 11.11: the free lift of its fresh singleton marginal must be
  fresh over U, whereas a_n ∈ P(U_s)."
- Claim 11.11's first clause (`FreeLiftFresh`) applied to `tp(a_k/X)` and its lift `tp(a_k/U)`
  along `X → U`: freshness over `U` through the identity arrow puts `a_k` outside `U`'s own piece.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- `tp(a_k/U)` is not free from `X`: Claim 11.11. -/
theorem infra_11_12_fb_contra (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfresh : FreeLiftFresh K S W Gd T hT)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X U Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (sg : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
    (hsg : W.permitted (X := X) (Y := U) sg)
    (sh : SystemArrow K S (W.asSystem _ U) (W.asSystem _ Y))
    (f : GeometricArrow K (Gd.G X) (Gd.G Y)) (g : GeometricArrow K (Gd.G X) (Gd.G U))
    (h : GeometricArrow K (Gd.G U) (Gd.G Y))
    (extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier)
    {ι : Type u} (dU : ι → Occurrence K S (W.asSystem _ U))
    (s : Finset (Fin n)) (hs : s ∈ L) (a : ℕ → ((Gd.G U).vertex s).carrier)
    (hset : FreshSequenceSetting K S W Gd sf sg hsg sh f g h extra dU s hs a) (k : ℕ) :
    ¬ General.IsTiedFree sg (singleOver sg hsg (seqOcc K S W Gd hs a k))
      (selfTuple W U (seqOcc K S W Gd hs a k)) (Equiv.refl _) := by
  sorry

end
end AEC
