module

public import AEC.Section11.Claim1112Chosen

/-!
- result: Claim 11.12, final assertion, in `G_L`: including the requested coordinates
- source: aec.tex 4540
- step: "Request all the latter supporting coordinates in their own vertices, and include them in
  the next subextension using the bounded construction just proved. At every step at most κ
  coordinates are requested and the total new rank remains at most κ."
- The bounded assertion (`BoundedRankCost`) applied to `U → Y` and the requested coordinates; the
  two subextensions compose.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- One round: a later stage containing the requested coordinates, of total rank at most `κ`. -/
theorem infra_11_12_ch_include (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T) (hbd : BoundedRankCost K S W Gd T hT)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (f : PointedSystemMap (Gd.P X) (Gd.P Y))
    (a : GLSubext Gd sf f) (R : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hκμ : κ < μ) (ha : complementTotal a.extra ≤ κ)
    (hR : ∀ s hs, #(R s hs) ≤ κ) :
    ∃ b : GLSubext Gd sf f, a.Le b ∧ complementTotal b.extra ≤ κ ∧
      ∀ s hs y, y ∈ R s hs → ∃ x, b.h.onVertex s x = y := by
  sorry

end
end AEC
