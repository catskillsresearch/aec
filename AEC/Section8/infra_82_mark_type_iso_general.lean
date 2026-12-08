module

public import AEC.Section8.MarkedPair
public import AEC.Section7.GeneralIsolation

/-!
- result: Lemma 8.2 (The pair isomorphism test), reflection step, mark marginal
- source: aec.tex 3303
- step: Definition 8.1 "The assignment commutes with isomorphisms"
- excerpt: "A stationary finite prescription for C assigns to every object X a type p_X of a finite
  tuple, with specified component sorts. The assignment commutes with isomorphisms, ..."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Structural isomorphisms of bases carry the mark's type (any scheme).** General-`W` port of
`infra_82_mark_type_iso_single`: if the prescription commutes with isomorphisms (Definition 8.1,
3303 "The assignment commutes with isomorphisms"), a structural isomorphism `e : N₁.X ≅ N₂.X` of
the bases of two marked pairs at one level carries `tp(b₁/N₁.X)` to `tp(b₂/N₂.X)`, the marks matched
by list position through the realizations and `arity`. Interpretation (Dec 8, not a repair): the
Galois-type compositions are made at a level with amalgamation (`hap`; Theorem 6.6, 2643 "At
sufficiently closed levels, C has amalgamation"), as in `infra_82_mark_type_auto`. -/
theorem infra_82_mark_type_iso_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hpack : IsWorkingPackage W) (P : StationaryPrescription K S W)
    (hiso : P.CommutesWithIso) (N₁ N₂ : MarkedPair K S W P) (hN : N₁.μ = N₂.μ)
    (hap : General.AmalgamationAt W N₁.hμ)
    (e : SystemArrow K S (W.asSystem N₁.hμ N₁.X) (W.asSystem N₂.hμ N₂.X))
    (he : W.permitted (X := N₁.X) (Y := N₂.X) e)
    (hbij : ∀ v, Function.Bijective (e.onVertex v)) :
    SameGaloisType (asTuple N₁.incl N₁.incl_arrow N₁.b)
      ((asTuple N₂.incl N₂.incl_arrow N₂.b).restrict e he)
      (N₁.realEq.trans (((P.arity N₁.hμ N₁.X).trans (P.arity N₂.hμ N₂.X).symm).trans
        N₂.realEq.symm)) (Equiv.refl _) := by
  sorry

end
end AEC
