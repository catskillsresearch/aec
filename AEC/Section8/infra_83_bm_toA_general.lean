module

public import AEC.Section8.BAMatch83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: AEC/Section8/text.md:42
- step: the host-order arrows X_H → X and L_H → L of the matched sample.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3382, 3368): "The host-order embedding identifies u with u_* and
embeds X_H into X"; "They also prove this for maps induced by order embeddings of H, including mixed
sizes ... Since arrows of C are componentwise, these are underlying arrows." The chart embeddings
`φJ`, `φW` induce, through the presentations `X_H = F(J_H)`, `L_H = F(J_H + W_H)` and the sample's
`X = F(J)`, `L = F(J + W)`, arrows of `C` `toA : X_H → X` and `G : L_H → L` commuting with
`X_H → Y_H → L_H` and `X → Y → L` (`genXL`, `Sample83G.overX`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_ba_match_general`
(as `infra_83_toA_arrow` for one vertex; strongness and specified maps as in `transport83`). -/
theorem infra_83_bm_toA_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hord : IsOrdinaryScheme W) {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (hLS : D.VertexLS) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    {M : Type u} [SL.L.Structure M] (E : ExpWit83 SL.toSampleLangData83G M)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α) :
    ∃ (toA : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI)) (W.asSystem E.Sm.M.hμ E.Sm.M.X))
      (htoA : W.permitted (X := D.X I hI) (Y := E.Sm.M.X) toA)
      (G : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.LH I hI)) (W.asSystem E.Sm.M.hμ E.Sm.L))
      (hG : W.permitted (X := D.LH I hI) (Y := E.Sm.L) G),
      (∀ v x, toA.onVertex v (D.genX I hI v x) =
        E.Sm.eJ v ((W.template.onOrder φJ).onVertex v x)) ∧
      (∀ v x, G.onVertex v (D.genL I hI v x) =
        E.Sm.eL v ((W.template.onOrder (Charts83G.lexSumEmb83 φJ φW)).onVertex v x)) ∧
      ∀ v x, G.onVertex v ((D.toLH I hI).onVertex v ((D.incl I hI).onVertex v x)) =
        E.Sm.toL.onVertex v (E.Sm.M.incl.onVertex v (toA.onVertex v x)) := by
  sorry

end
end AEC
