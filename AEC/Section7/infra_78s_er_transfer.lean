module

public import AEC.Section7.infra_78s_eb_matrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the free-extension transfer: copies computing a list's type over a base A (tests below λ, exception estimate) still compute it over a larger base B, with the same estimate, when its type over B is free from A
- excerpt: aec.tex 2969 "Approximations placed in a later intervening successor base still compute it over X_i by the free-extension theorem. Their copies lie in R_i."
- note: piece of `infra_78s_eb_req2`. Planned proof: if `|κI| ≤ |Z| + ℵ₀` the bound is trivial; otherwise the copies form an approximation sequence over A at test size `|Z|` (the exception estimate, `|κI × J| < κ`), a query `Z` from B has a sequence-move `Z₀` in A (`infra_613s_common_move`), tied freeness answers `Z` as the type answers `Z₀`, and every copy good at `Z₀` is good at `Z` (the move, read in `Y_B` along `g`, `W.diagram_preserved`). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Free-extension transfer of copies.** -/
theorem infra_78s_er_transfer {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    {hκ : κ ∈ W.eligible} (hμκ : μ ≤ κ) {A B YA YB : W.Object κ hκ}
    (f : SystemArrow K S (W.asSystem hκ A) (W.asSystem hκ B)) (hf : W.permitted (X := A) (Y := B) f)
    (jA : SystemArrow K S (W.asSystem hκ A) (W.asSystem hκ YA))
    (hjA : W.permitted (X := A) (Y := YA) jA)
    (jB : SystemArrow K S (W.asSystem hκ B) (W.asSystem hκ YB))
    (hjB : W.permitted (X := B) (Y := YB) jB)
    (g : SystemArrow K S (W.asSystem hκ YA) (W.asSystem hκ YB))
    (hg : W.permitted (X := YA) (Y := YB) g)
    (hsq : SystemArrow.comp f jB = SystemArrow.comp jA g)
    {J : Type u} (v : J → Occurrence K S (W.asSystem hκ YA))
    (hfree : General.IsTiedFree f ((asTuple jB hjB (g.mapOcc ∘ v)).restrict f hf)
      (asTuple jB hjB (g.mapOcc ∘ v)) (Equiv.refl _))
    {κI : Type u} (fam : κI → J → Occurrence K S (W.asSystem hκ A)) (hcb : #(κI × J) < κ)
    (hexc : ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ A)), #ι < μ →
      #{l : κI // ¬ W.DiagramEq (X := YA) (Y := A)
        (typeJoint (p := asTuple jA hjA v) Z) (seqJoint (fam l) Z)} ≤ #ι + ℵ₀)
    {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ B)) (hι : #ι < μ) :
    #{l : κI // ¬ W.DiagramEq (X := YB) (Y := B)
      (typeJoint (p := asTuple jB hjB (g.mapOcc ∘ v)) Z) (seqJoint (f.mapOcc ∘ fam l) Z)} ≤
      #ι + ℵ₀ := by
  sorry

end
end AEC
