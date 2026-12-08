module

public import AEC.Section11.Claim1110Pos

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: AEC/Section11/text.md:168-170
- step: a same-level amalgam in the working scheme `G_L` identifying the fresh tuples is a common type in `G_L` (the converse reading of "different types" in the bounded-testing step).
- excerpt: aec.tex 4488 "suppose two finite jointly fresh tuples b^0, b^1 have different types over X. Bounded testing gives a bounded tuple f from X such that D(f, b^0) ≠ D(f, b^1)."; 4338 Definition 11.1 (arrows of `G_L`); 4426 Proposition 11.7 "with its actual system isomorphisms and its arrows from Definition 11.1".
- note: interpretation, not a repair (Dec 8): permitted arrows of the scheme are the arrows of Definition 11.1 (`GLSchemeBase.permitted_iff`); objects of the scheme at `μ` are uniform at `μ` (`GLSchemeBase.uniform`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- An amalgam at level `μ` in the working scheme `G_L` of two scheme arrows `X → Y0`, `X → Y1`
(read through their faces as the geometric arrows `g0`, `g1`) which identifies the two fresh
tuples is a common pointed geometric type at `μ` (`SamePointedGeometricType`). -/
theorem infra_11_10_sep_bridge {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} (X Y0 Y1 top : W.Object μ hμ)
    (sf0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y0))
    (sf1 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y1))
    (g0 : GeometricArrow K (Gb.G X) (Gb.G Y0)) (g1 : GeometricArrow K (Gb.G X) (Gb.G Y1))
    (hag0 : SchemeFacesAgree g0 sf0 (Gb.F X) (Gb.F Y0))
    (hag1 : SchemeFacesAgree g1 sf1 (Gb.F X) (Gb.F Y1))
    (t0 : SystemArrow K S (W.asSystem hμ Y0) (W.asSystem hμ top))
    (t1 : SystemArrow K S (W.asSystem hμ Y1) (W.asSystem hμ top))
    (ht0 : W.permitted (X := Y0) (Y := top) t0) (ht1 : W.permitted (X := Y1) (Y := top) t1)
    (hcomm : ∀ v, (t0.onVertex v).comp (sf0.onVertex v) = (t1.onVertex v).comp (sf1.onVertex v))
    {k : ℕ} (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (b0 : ∀ i, ((Gb.G Y0).vertex (labs i)).carrier)
    (b1 : ∀ i, ((Gb.G Y1).vertex (labs i)).carrier)
    (hid : ∀ i, t0.mapOcc (freshOcc Gb Y0 labs hlabs b0 i) =
      t1.mapOcc (freshOcc Gb Y1 labs hlabs b1 i)) :
    SamePointedGeometricType D μ (Gb.P Y0) (Gb.P Y1) g0 g1 labs b0 b1 := by
  sorry

end
end AEC
