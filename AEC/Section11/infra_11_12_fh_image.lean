module

public import AEC.Section11.Claim1112

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: aec.tex 4528
- step: "Call its image U." (aec.tex 4528)
- The embedded hull, re-pieced to extend the pieces of `X`, is an object of `G_L` (4332) and a
  subextension `X → U → Y`; domination over `X + d` transfers along the identification.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Geometric half of the hull step ("Call its image U") of Claim 11.12. -/
theorem infra_11_12_fh_image (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FiniteHullImage K S W Gd T' hT' := by
  /- Proof notes for a later attempt:
     * Easy parts: take `U` with underlying system that of `Z`, `sg = sz`, `sh = sk`. The
       permitted arrows `sz`, `sk` give `PointedSystemMap`s `X → Z → Y` with agreeing faces by
       `GLSchemeBase.permitted_iff`; `Lemma114Extend` extends the pieces of `X` along the first
       one to a witnessing partition `Q` of `G Z`, and `GeometricSystem.repiece` (`Repiece.lean`)
       gives the re-pieced system `G'` with `Q` as pieces (its piece ranks are `μ` by invariance
       of the size of a basis of a flat over its lower span). `IsPieceExtension g extra` then holds
       with `extra s = Q s \ g '' piece_X s`, and `dU` is read off `b` through the face of `Z`.
     * The obstruction is the object `U` itself. `Gd.G U` is fixed by the face of `U`, so `U`
       must come from `GLSchemeBase.realize` applied to `G'`; but `realize` only gives
       `(face U).G = G'` and `HEq` of the pointing, not the vertex bijection `(face U).F.vertex`.
       `SchemeFacesAgree g sg (Gd.F X) (Gd.F U)` forces `F_X.vertex = F_U.vertex`, and nothing in
       `GLSchemeBase` makes the realized object share the vertex bijection of `X` (or of `Z`).
       So for an arbitrary `Gd` the statement may be unprovable.
     * Possible repairs: strengthen `GLSchemeBase.realize` to realize a re-pieced face of an
       existing object with the same `SchemeFace` (vertex bijection and carriers), or restate
       `FiniteHullImage` without the new object (allow the pieces of `G Z` to be re-chosen), as in
       the paper ("Call its image U", aec.tex 4528). Transport of `AllDominated` from `Z` to `U`
       also needs an isomorphism-invariance lemma for `AllDominated` along structural
       isomorphisms.
  -/
  sorry

end
end AEC
