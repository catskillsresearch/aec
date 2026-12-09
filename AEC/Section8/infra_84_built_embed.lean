module

public import AEC.Section8.Lemma84Layout

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3407
- step: Embed V into A_{H'} over A, and A_{H'} into C over V.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3407): "The presentation-invariant universal-strip result embeds V over A
into A_{H'}. Corollary 6.7 then embeds A_{H'} into C over this copy of V." `emb` then the
Corollary 6.7 arrow recovers `V → C`, and `A → V` then `emb` is `A → A_{H'}`. This is not the
joint-type comparison.
REPAIR OF STUB DECOMPOSITION (not of the paper): the two arrows are claimed on a further
eligible subclass, because `Infra84Embed` and `Infra84Cor67` each supply their own tail
(aec.tex 3399 "sufficiently closed levels"). -/
theorem infra_84_built_embed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (_hembed : Infra84Embed W) (_h67 : Infra84Cor67 W) :
    ∃ T, ∃ _hT : Tail W.eligible T,
      ∀ (F : Infra84Frame W P), F.ν ∈ T → F.μ ∈ T →
        ∀ (hull : Infra84Hull F) (AH : W.Object F.M.μ F.M.hμ)
          (aAH : SystemArrow K S (W.asSystem F.M.hμ F.M.X) (W.asSystem F.M.hμ AH)),
          W.permitted (X := F.M.X) (Y := AH) aAH →
          ∃ (emb : SystemArrow K S (W.asSystem F.M.hμ hull.V) (W.asSystem F.M.hμ AH))
            (jAH : SystemArrow K S (W.asSystem F.M.hμ AH) (W.asSystem F.hμ F.C)),
            W.permitted (X := hull.V) (Y := AH) emb ∧
            W.permitted (X := AH) (Y := F.C) jAH ∧
            SystemArrow.comp hull.iAV emb = aAH ∧
            SystemArrow.comp emb jAH = hull.jVC := by
  sorry

end
end AEC
