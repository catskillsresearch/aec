module

public import AEC.Section11.infra_11_12_fh_scheme
public import AEC.Section11.infra_11_12_fh_image

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: aec.tex 4528
- step: "For finite d, take an all-dominated object over X + d and embed it into Y by Proposition 7.5.
  Call its image U."
- The all-dominated object over `X + d` is the hull of Theorem 7.9 / Proposition 7.5 for the scheme
  `G_L` (4482 "All the one-dimensional calculus and dominated-hull results are then available for
  G_L"); its image is a subextension `X → U → Y` of `G_L` (glue of `infra_11_12_fh_scheme` and
  `infra_11_12_fh_image`).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The hull step of Claim 11.12: an all-dominated object over `X + d` embedded into `Y`. -/
theorem infra_11_12_finite_hull (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FiniteHullEmbeds K S W Gd T' hT' := by
  obtain ⟨T2, hE2, hT2, hsch⟩ := infra_11_12_fh_scheme K S W hpack Gd hD hls0 T hTe hT
  obtain ⟨T3, hE3, hT3, himg⟩ := infra_11_12_fh_image K S W hpack Gd hD hls0 T2
    (EligibleSubclass.trans hE2 hTe) hT2
  refine ⟨T3, EligibleSubclass.trans hE3 hE2, hT3, ?_⟩
  intro μ hμ X Y sf hsf f hfa ι d hd
  obtain ⟨Z, sz, hsz, sk, hsk, b, hcomp, hdom, hb⟩ := hsch μ (hE3.1 hμ) X Y sf hsf d hd
  exact himg μ hμ X Z Y sf hsf sz hsz sk hsk f hfa hcomp d b hdom hb

end
end AEC
