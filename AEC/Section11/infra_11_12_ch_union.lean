module

public import AEC.Section11.Claim1112Chosen

/-!
- result: Claim 11.12, final assertion, in `G_L`: the union and its pieces
- source: aec.tex 4542
- step: "In the union let C_s consist of the requested coordinates of label s. These sets are
  independent, together with the pieces of X, because they are subsets of the target partition.
  They span every union vertex over its old pieces: an element occurs at a stage, is spanned there
  by the gained pieces and the old pieces, and the finite target supports of those gained pieces
  were requested at the next stage. Conversely the closed P-set of each union vertex contains all
  the indicated coordinates below its label. Thus the span identities hold in both directions. The
  C_s are precisely complementary pieces of the union, have total size at most κ, and are subsets
  of the prescribed C_{s^Y}."
- The union of the ω-chain of stages (`BoundedLimitStep`, "take unions"), re-pieced by the old
  pieces and the requested coordinates, is an object of `G_L` (aec.tex 4332).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The union of the rounds, with the requested coordinates as complementary pieces. -/
theorem infra_11_12_ch_union (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T) (hlim : BoundedLimitStep K S W Gd T hT)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf) (f : PointedSystemMap (Gd.P X) (Gd.P Y))
    (hfa : SchemeFacesAgreeP f sf (Gd.F X) (Gd.F Y))
    (Q : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier) (hQ : (Gd.G Y).IsWitnessingPartition Q)
    (hfQ : ∀ s hs, f.onVertex s '' (Gd.G X).piece s hs ⊆ Q s hs)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hκμ : κ < μ)
    (a : ℕ → GLSubext Gd sf f) (R : ℕ → ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier)
    (hchain : ∀ m, (a m).Le (a (m + 1)))
    (hRC : ∀ m s hs, R m s hs ⊆ targetComplement Gd f Q s hs) (hRκ : ∀ m s hs, #(R m s hs) ≤ κ)
    (hsupp : ∀ m, (a m).SupportedBy Gd (R m))
    (hreq : ∀ m s hs y, y ∈ R m s hs → ∃ x, (a (m + 1)).h.onVertex s x = y) :
    ∃ (U : W.Object μ (Tail.mem hT hμ))
      (sg : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
      (hsg : W.permitted (X := X) (Y := U) sg)
      (sh : SystemArrow K S (W.asSystem _ U) (W.asSystem _ Y))
      (hsh : W.permitted (X := U) (Y := Y) sh)
      (g : GeometricArrow K (Gd.G X) (Gd.G U)) (h : PointedSystemMap (Gd.P U) (Gd.P Y))
      (extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier),
      GLSubextension K S W Gd sf sg sh f g h extra ∧
        (∀ t x, ∃ x', h.onVertex t x' = (a 0).h.onVertex t x) ∧
        complementTotal extra ≤ κ ∧
        ∀ s hs, h.onVertex s '' extra s hs ⊆ Q s hs \ f.onVertex s '' (Gd.G X).piece s hs := by
  sorry

end
end AEC
