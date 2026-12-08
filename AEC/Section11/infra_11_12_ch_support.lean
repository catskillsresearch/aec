module

public import AEC.Section11.Claim1112Chosen

/-!
- result: Claim 11.12, final assertion, in `G_L`: finite target supports
- source: aec.tex 4540
- step: "Choose relative bases for the current subextension over X. Each gained basis element in
  vertex t has a finite support in the fixed target basis, consisting of old coordinates and
  coordinates of C_{s^Y} with s ⊆ t. ... At every step at most κ coordinates are requested"
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The requested coordinates of one round: at most `κ` coordinates of the specified complementary
pieces supporting every gained basis element of the current stage. -/
theorem infra_11_12_ch_support (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X Y : W.Object μ hμ}
    {sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
    {f : PointedSystemMap (Gd.P X) (Gd.P Y)}
    (Q : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier) (hQ : (Gd.G Y).IsWitnessingPartition Q)
    (hfQ : ∀ s hs, f.onVertex s '' (Gd.G X).piece s hs ⊆ Q s hs)
    (a : GLSubext Gd sf f) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (ha : complementTotal a.extra ≤ κ) :
    ∃ R : ∀ s, s ∈ L → Set ((Gd.G Y).vertex s).carrier,
      (∀ s hs, R s hs ⊆ targetComplement Gd f Q s hs) ∧ (∀ s hs, #(R s hs) ≤ κ) ∧
        a.SupportedBy Gd R := by
  sorry

end
end AEC
