module

public import AEC.Section8.Lemma82StepsSupport
public import AEC.Section7.infra_72s_mi_over_A

/-!
Inside the second small base, realize a copy of this list over the second small approximation list and the required base entries. This is a bounded realization problem: the diagram of the second list is unchanged under its mixed embedding, and mixed saturation in the underlying scheme realizes the joint diagram.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Lemma 8.2 proof, reflection (aec.tex 3331): "Inside the second small base, realize a copy of
this list over the second small approximation list and the required base entries. This is a bounded
realization problem: the diagram of the second list is unchanged under its mixed embedding, and mixed
saturation in the underlying scheme realizes the joint diagram."
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): the stub realized the copy `Wcopy` of the
transported list `β f₁ Z` alone, so nothing tied it to the second pair's tuple and the types step
could not be proved. The copy is now realized *over the second small approximation list* `Z₂`, as
the English says: the joint list `(Z₂, Wcopy)` of `M₂.X` has the diagram of `(f₂ Z₂, β f₁ Z)` in
`N₂.X`. Proof: `f₂` preserves the diagram of `Z₂` ("unchanged under its mixed embedding"),
saturation (Definition 5.2(3), `IsSaturated`) realizes the joint diagram in an extension, and
same-level homogeneity pulls it back into `M₂.X` (the argument of
`General.general_615_saturated_in_object`, "Consequently all objects at any one eligible level are
isomorphic"). -/
theorem infra_82_mixed_reflect_realize {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ R → θ ≤ M₁.μ → M₁.μ = M₂.μ → N₁.μ ∈ R → θ ≤ N₁.μ → N₁.μ = N₂.μ →
        M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ (β : MarkedArrow K S W P N₁ N₂) {γ : Type u}
            (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
            #γ < M₁.μ →
            W.DiagramEq (X := N₁.X) (Y := N₂.X)
              (fun j => f₁.onX.mapOcc (Z j))
              (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) →
          ∀ {γ₂ : Type u} (Z₂ : γ₂ → Occurrence K S (W.asSystem M₂.hμ M₂.X)),
            #γ₂ < M₁.μ →
            ∃ Wcopy : γ → Occurrence K S (W.asSystem M₂.hμ M₂.X),
              W.DiagramEq (X := M₂.X) (Y := N₂.X) (Sum.elim Z₂ Wcopy)
                (Sum.elim (fun j => f₂.onX.mapOcc (Z₂ j))
                  (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j)))) := by
  sorry

end
end AEC
