module

public import AEC.Section8.infra_82_orbit_diagram

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: aec.tex 3329
- step: "Matched small approximation lists can be matched in the two large bases ... Those lists
  compute the transported types": the joint lists `(b₁, f₁ t₁, f₁ Z)` of `N₁.Y` and
  `(b₂, f₂ t₂, f₂ (α Z))` of `N₂.Y` have the same diagram (both are images of one list of `M₁.Y`
  under arrows).
- note: any-scheme port of `infra_82_orbit_diagram_cross_single` (ComparisonSingle /
  PairOrbitSingle); same-level form `infra_82_orbit_diagram` (proved).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_compute_diag {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M₁ M₂ N₁ N₂ : MarkedPair K S W P}
    (f₁ : MarkedArrow K S W P M₁ N₁) (f₂ : MarkedArrow K S W P M₂ N₂)
    (α : MarkedArrow K S W P M₁ M₂)
    {ι γ : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
    (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y))
    (hα : ∀ i, α.onY.mapOcc (t₁ i) = t₂ i)
    (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X))
    (hb₁ : #((M₁.bIdx ⊕ ι) ⊕ γ) < M₁.μ) (hb₂ : #((M₁.bIdx ⊕ ι) ⊕ γ) < M₂.μ)
    (hbN₁ : #((M₁.bIdx ⊕ ι) ⊕ γ) < N₁.μ) (hbN₂ : #((M₁.bIdx ⊕ ι) ⊕ γ) < N₂.μ) :
    W.DiagramEq (X := N₁.Y) (Y := N₂.Y)
      (seqJoint (seqJoint (fun k => N₁.b (f₁.markMap k)) (fun i => f₁.onY.mapOcc (t₁ i)))
        (fun j => N₁.incl.mapOcc (f₁.onX.mapOcc (Z j))))
      (seqJoint (seqJoint (fun k => N₂.b (f₂.markMap (α.markMap k)))
          (fun i => f₂.onY.mapOcc (t₂ i)))
        (fun j => N₂.incl.mapOcc (f₂.onX.mapOcc (α.onX.mapOcc (Z j))))) := by
  sorry

end
end AEC
