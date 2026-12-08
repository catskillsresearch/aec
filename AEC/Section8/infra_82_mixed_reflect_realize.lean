module

public import AEC.Section8.Lemma82StepsSupport

/-!
Inside the second small base, realize a copy of this list over the second small approximation list and the required base entries. This is a bounded realization problem: the diagram of the second list is unchanged under its mixed embedding, and mixed saturation in the underlying scheme realizes the joint diagram.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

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
            ∃ Wcopy : γ → Occurrence K S (W.asSystem M₂.hμ M₂.X),
              W.DiagramEq (X := M₂.X) (Y := N₂.X) Wcopy
                (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) := by
  classical
  refine ⟨0, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ _f₂ _hMR _hθ hMeq _hNR _hθN hNeq hlt ι _t₁ _t₂ _hι β γ Z hγ _hD
  -- A bounded list in the large base sits in the image of some small object, and every
  -- small object is structurally isomorphic to the second small base.
  have hγM : #γ < M₂.μ := hMeq ▸ hγ
  have hγN : #γ < N₂.μ := hNeq ▸ (hγ.trans hlt)
  have hlev : M₂.μ ≤ N₂.μ := le_of_lt (hNeq ▸ (hMeq ▸ hlt))
  let target : γ → Occurrence K S (W.asSystem N₂.hμ N₂.X) :=
    fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))
  obtain ⟨Y, f, hf, hy⟩ :=
    hpack.2.1.downward N₂.hμ M₂.hμ N₂.X γ target hlev (le_of_lt hγM)
  have hempty : #(PEmpty.{u + 1}) < M₂.μ := by
    rw [Cardinal.mk_eq_zero]
    exact Cardinal.aleph0_pos.trans_le (W.eligible_infinite _ M₂.hμ)
  obtain ⟨ψ, hψ, -⟩ :=
    (W.diagram_iso M₂.X Y (fun i : PEmpty.{u + 1} => i.elim)
      (fun i : PEmpty.{u + 1} => i.elim) hempty).1 (W.diagram_empty M₂.X Y)
  have hbij := W.isStructIso_bijective M₂.X Y ψ hψ
  choose y hy' using hy
  choose x hx using fun j => (hbij (y j).1).2 (y j).2
  let Wcopy : γ → Occurrence K S (W.asSystem M₂.hμ M₂.X) :=
    fun j => ⟨(y j).1, x j⟩
  have hψy (j : γ) : ψ.mapOcc (Wcopy j) = y j := by
    apply Sigma.ext
    · rfl
    · exact heq_of_eq (hx j)
  have hmap (j : γ) : (SystemArrow.comp ψ f).mapOcc (Wcopy j) = target j := by
    have hcomp : (SystemArrow.comp ψ f).mapOcc (Wcopy j) =
        f.mapOcc (ψ.mapOcc (Wcopy j)) := rfl
    rw [hcomp, hψy j]
    exact (hy' j).symm
  have hperm : W.permitted (X := M₂.X) (Y := N₂.X) (SystemArrow.comp ψ f) :=
    W.comp ψ f (W.structural_iso M₂.X Y ψ hψ) hf
  have hpres := W.diagram_preserved M₂.X N₂.X (SystemArrow.comp ψ f) hperm Wcopy hγM hγN
  have hpres' : W.DiagramEq M₂.X N₂.X Wcopy
      (fun j => (SystemArrow.comp ψ f).mapOcc (Wcopy j)) := by
    simpa [SystemArrow.mapOcc] using hpres
  rw [funext hmap] at hpres'
  exact ⟨Wcopy, hpres'⟩

end
end AEC
