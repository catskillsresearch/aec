module

public import AEC.Section7.Infra75Match

/-!
The two pushforwards of one tuple from the base have the same Galois type, and a Galois match
along a pair of arrows from the base remains a match after those pushforwards are appended.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- `o` lies in the image of `incl`. -/
def InBaseImage {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (o : Occurrence K S (W.asSystem hμ Y)) : Prop :=
  ∃ x : ((W.asSystem hμ X).obj o.1).carrier, o.2 = incl.onVertex o.1 x

theorem append_base_match {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {ι : Type u}
    (xs : ι → Occurrence K S (W.asSystem hμ Y))
    (xs₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    (hmatch : SameGaloisType (asTuple incl hincl xs) (asTuple incl₂ hincl₂ xs₂)
      (Equiv.refl ι) (Equiv.refl ι))
    {κ : Type u} (p : κ → Occurrence K S (W.asSystem hμ X)) :
    SameGaloisType
      (asTuple incl hincl (seqJoint xs
        (fun i => ⟨(p i).1, incl.onVertex (p i).1 (p i).2⟩)))
      (asTuple incl₂ hincl₂ (seqJoint xs₂
        (fun i => ⟨(p i).1, incl₂.onVertex (p i).1 (p i).2⟩)))
      (Equiv.refl _) (Equiv.refl _) := by
  rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  intro j
  cases j with
  | inl i =>
    have hv := hval i
    simp only [seqJoint, Equiv.refl_symm] at hv ⊢
    exact hv
  | inr i =>
    have hface :
        f1.onVertex (p i).1 (incl.onVertex (p i).1 (p i).2) =
          f2.onVertex (p i).1 (incl₂.onVertex (p i).1 (p i).2) :=
      congrFun (congrArg DFunLike.coe (hcomm (p i).1)) (p i).2
    unfold asTuple
    simp only [seqJoint, Equiv.refl_symm, Equiv.refl_apply]
    exact congrArg
      (fun z : ((W.asSystem hρ top).obj (p i).1).carrier =>
        (⟨(p i).1, z⟩ : Occurrence K S (W.asSystem hρ top))) hface

/-- Appending base images inside the second summand, which is how a forth step extends
`b` and `c`. -/
theorem match_append_base {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx ι : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    (c : ι → Occurrence K S (W.asSystem hμ Y))
    (c₂ : ι → Occurrence K S (W.asSystem hμ Y₂))
    (hmatch : SameGaloisType (asTuple incl hincl (seqJoint b c))
      (asTuple incl₂ hincl₂ (seqJoint b₂ c₂)) (Equiv.refl _) (Equiv.refl _))
    {κ : Type u} (p : κ → Occurrence K S (W.asSystem hμ X)) :
    SameGaloisType
      (asTuple incl hincl (seqJoint b (seqJoint c
        (fun i => ⟨(p i).1, incl.onVertex (p i).1 (p i).2⟩))))
      (asTuple incl₂ hincl₂ (seqJoint b₂ (seqJoint c₂
        (fun i => ⟨(p i).1, incl₂.onVertex (p i).1 (p i).2⟩))))
      (Equiv.refl _) (Equiv.refl _) := by
  rcases hmatch with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  intro j
  cases j with
  | inl i =>
    have hv := hval (Sum.inl i)
    simp only [seqJoint, Equiv.refl_symm] at hv ⊢
    exact hv
  | inr k =>
    cases k with
    | inl i =>
      have hv := hval (Sum.inr i)
      simp only [seqJoint, Equiv.refl_symm] at hv ⊢
      exact hv
    | inr i =>
      have hface :
          f1.onVertex (p i).1 (incl.onVertex (p i).1 (p i).2) =
            f2.onVertex (p i).1 (incl₂.onVertex (p i).1 (p i).2) :=
        congrFun (congrArg DFunLike.coe (hcomm (p i).1)) (p i).2
      unfold asTuple
      simp only [seqJoint, Equiv.refl_symm, Equiv.refl_apply]
      exact congrArg
        (fun z : ((W.asSystem hρ top).obj (p i).1).carrier =>
          (⟨(p i).1, z⟩ : Occurrence K S (W.asSystem hρ top))) hface

end
end AEC
