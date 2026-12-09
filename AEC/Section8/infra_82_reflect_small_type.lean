module

public import AEC.Section8.infra_82_reflect_large_swap
public import AEC.Section8.ReflectGeneral

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: AEC/Section8/text.md:36
- step: To check that the small isomorphism transports the types, test a parameter tuple of the size required by the uniform testing bound. Match that test upstairs over both approximation lists.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A marked arrow commutes with the inclusions, on occurrences. -/
theorem infra_82_rst_incl {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {M N : MarkedPair K S W P}
    (f : MarkedArrow K S W P M N) (x : Occurrence K S (W.asSystem M.hμ M.X)) :
    f.onY.mapOcc (M.incl.mapOcc x) = N.incl.mapOcc (f.onX.mapOcc x) := by
  have h := DFunLike.congr_fun (congrArg (fun g => SystemArrow.onVertex g x.1) f.comm) x.2
  exact Sigma.ext rfl (heq_of_eq h)

/-- Lemma 8.2 proof, reflection (aec.tex 3333): "To check that the small isomorphism transports the
types, test a parameter tuple of the size required by the uniform testing bound. Match that test
upstairs over both approximation lists. Each list computes the free extension of its small type
there, and the large pair isomorphism identifies the answers. Transport back to the small bases.
The answers agree on all tests up to the bound, and Theorem 6.6 identifies the whole types."
The small isomorphism `e` carries the first small approximation list `Z` (isolating the joint
`(b₁, t₁)`, all-domination) to the copy `Wcopy`, realized in the second small base jointly with the
second small approximation list `Z₂` (3331 "realize a copy of this list over the second small
approximation list"). The test is `Z` itself: its diagram with `(b₁, t₁)` goes upstairs along the large
pair isomorphism `β ∘ f₁` to the diagram of `β f₁ Z` with the image joint `f₂(b₂, t₂)`; the
diagram of `Wcopy` with `(b₂, t₂)` goes upstairs along `f₂` to that of `f₂ Wcopy`; the second list
computes the image joint (`infra_82_reflect_large_swap`), and `f₂ Wcopy`, `β f₁ Z` have one diagram
over `f₂ Z₂`, so the answers agree. The mark marginal is `infra_82_mark_reflect_general`, and the
isolating list `Z` identifies the whole types (Lemma 7.2 / Definition 7.4, Theorem 6.6).
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): new stub carrying the small-level type match
that `infra_82_mixed_reflect_types` hands to the small pair isomorphism test; the second
approximation list `Z₂` and the joint copy are threaded from `infra_82_mixed_reflect_above`. -/
theorem infra_82_reflect_small_type {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W) (hpack : IsWorkingPackage W)
    (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ (σ : M₁.bIdx ≃ M₂.bIdx) (β : MarkedArrow K S W P N₁ N₂),
            β.markMap = f₁.markMap.symm.trans (σ.trans f₂.markMap) →
            (∀ i, β.onY.mapOcc (f₁.onY.mapOcc (t₁ i)) = f₂.onY.mapOcc (t₂ i)) →
          ∀ {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
            IsIsolatingFragment (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
              (Equiv.refl (M₁.bIdx ⊕ ι)) Z →
          ∀ {γ₂ : Type u} (Z₂ : γ₂ → Occurrence K S (W.asSystem M₂.hμ M₂.X)),
            IsIsolatingFragment (asTuple M₂.incl M₂.incl_arrow (seqJoint M₂.b t₂))
              (Equiv.refl (M₂.bIdx ⊕ ι)) Z₂ →
          ∀ (Wcopy : γ → Occurrence K S (W.asSystem M₂.hμ M₂.X)),
            W.DiagramEq (X := M₂.X) (Y := N₂.X) (Sum.elim Z₂ Wcopy)
              (Sum.elim (fun j => f₂.onX.mapOcc (Z₂ j))
                (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j)))) →
          ∀ (e : SystemArrow K S (W.asSystem M₁.hμ M₁.X) (W.asSystem M₂.hμ M₂.X))
            (he : W.permitted (X := M₁.X) (Y := M₂.X) e),
            (∀ v, Function.Bijective (e.onVertex v)) →
            (∀ j, e.mapOcc (Z j) = Wcopy j) →
            SameGaloisType (asTuple M₁.incl M₁.incl_arrow (Sum.elim t₁ M₁.b))
              (markedJointOver M₁ M₂ e he σ t₂)
              (Equiv.refl (ι ⊕ M₁.bIdx)) (Equiv.refl (ι ⊕ M₁.bIdx)) := by
  sorry

end
end AEC
