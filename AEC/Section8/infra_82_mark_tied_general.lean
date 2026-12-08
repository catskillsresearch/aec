module

public import AEC.Section7.AllDominated
public import AEC.Section7.infra_79s_tied_congr
public import AEC.Section7.infra_79s_tied_type
public import AEC.Section8.TiedAlongGeneral

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: aec.tex 3327 and 3329 (Lemma 8.2 proof)
- step: "The prescribed type of the mark in the second base is the free extension of its type in
  the first base." (same level, 3327) and "Their joint types with the marks lift freely by the
  mixed-level form of Lemma 7.2." (common larger level, 3329; mark marginal)
- excerpt: Definition 8.1 (aec.tex 3303): "for every arrow X → X', including an arrow between
  eligible levels, p_{X'} is the free extension of p_X, after identifying the base by that arrow."
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The mark is carried to a tied free extension (any levels `ν ≤ μ`).** If `b` in `HA ⊇ A`
realizes `p_A`, `bN` in `HB ⊇ B` realizes `p_B`, and a commuting pair of arrows carries `b` to
`bN` read through `σ` ("taking the mark to the mark", Definition 8.1), then the type of the carried
mark over `B` is a tied free extension of the type of `b` over `A`. English, aec.tex 3327: "The
prescribed type of the mark in the second base is the free extension of its type in the first
base", from Definition 8.1 (3303) "for every arrow X → X', including an arrow between eligible
levels, p_{X'} is the free extension of p_X" (tied reading `TiedAlongGeneral`). -/
theorem infra_82_mark_tied_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (P : StationaryPrescription K S W) (hTA : P.TiedAlongGeneral)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible} (hνμ : ν ≤ μ)
    {A HA : W.Object ν hν} {B HB : W.Object μ hμ}
    (inclA : SystemArrow K S (W.asSystem hν A) (W.asSystem hν HA))
    (hinclA : W.permitted (X := A) (Y := HA) inclA)
    (inclB : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ HB))
    (hinclB : W.permitted (X := B) (Y := HB) inclB)
    (fX : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hfX : W.permitted (X := A) (Y := B) fX)
    (fY : SystemArrow K S (W.asSystem hν HA) (W.asSystem hμ HB))
    (hfY : W.permitted (X := HA) (Y := HB) fY)
    (hcomm : SystemArrow.comp inclA fY = SystemArrow.comp fX inclB)
    {idx idxN : Type u} (b : idx → Occurrence K S (W.asSystem hν HA))
    (bN : idxN → Occurrence K S (W.asSystem hμ HB)) (σ : idx ≃ idxN)
    (eA : idx ≃ (P.assign hν A).idx)
    (hA : SameGaloisType (asTuple inclA hinclA b) (P.assign hν A) eA (Equiv.refl _))
    (eB : idxN ≃ (P.assign hμ B).idx)
    (hB : SameGaloisType (asTuple inclB hinclB bN) (P.assign hμ B) eB (Equiv.refl _))
    (hcarry : ∀ i, fY.mapOcc (b i) = bN (σ i)) :
    General.IsTiedFreeMixed fX (asTuple inclA hinclA b)
      (asTuple inclB hinclB (fun k => bN (σ k))) (Equiv.refl idx) := by
  sorry

end
end AEC
