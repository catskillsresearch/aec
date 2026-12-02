module

public import AEC.Section8.Lemma83Stages12

@[expose] public section

/-!
# Lemma 8.3, stage 3, sub-stage (3b): the `X`-part `J₀, ψ, e₀`

Paper (proof of Lemma 8.3, "Bounded horizontal arity", p. 63): "The specified positions match those
representing an actual tuple `u_*` ... Extend the partial matches to embeddings of the entire orders
`J_H`, `W_H` into the respective sample orders. In a recursion of at most `λ` steps, each next
position specifies an order pattern over at most `λ` earlier positions, and sample order saturation
realizes it. The initial partial maps are order embeddings by the recorded comparisons."

This file does the `X`-part (`J_H`, the `X`-chart order of the template hull, `X_H = F(J_H)`). The
template's `X`-pieces are `F(H_k)` for the chart orders `H_k` (`XColimit83`), and `J_H = Col_I` is
their directed colimit over the supports `s ⊆ I`. The hull match of stage (2) sends the chart-`X`
points of the hull piece of every support `s` of at most `q = arity83 n` indices to chart-`X` points
of the sample, i.e. to skeleton points `skeleton (emb j)` of the base order `J ⊆ Jp`
(`SampleData83.chart_X`), preserving the chart order (`SampleData83.chart_lt`) and the `X`-labels
(`SampleData83.X_lab`). Two supports of at most `n + 2` indices have union of at most `q` indices,
so on the positions of supports `≤ n + 2` the matches glue to a strictly monotone partial map
`Col_I ⊇ D₀ → J` ("positions representing an element use a fixed finite number of indices"), which
saturation of `J` extends to `e₀ : Col_I ↪o J` (`OrderSat83.extend_strictMono_linear`; `#Col_I ≤ #I`).
-/

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}

section Stage3X

variable {P : SingleModelData K} {Pr : StationaryPrescription K oneVertexShape P.scheme}
  {X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    P.scheme.Object #I hI}
  {incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI)) (P.scheme.asSystem hI (Y I hI))}
  {mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))}

variable (T : Template83Data P Pr X Y incl mk)

/-- **The type-level `X`-colimit data of the template** (sub-plan 3a): the charts, chart facts and
colimit data of the `X`-pieces `T.FX`, chosen once. -/
noncomputable def Template83Data.xcol : XColimit83 P Pr T.hc T.hcoh T.hY T.FX T.η T.dX :=
  (infra_83_XH_colimit_dataT P Pr T.hc T.hcoh T.hY T.hθ T.hρ T.FX T.η T.hηr T.dX T.hvals).some

/-- **`J_H` at the level `I`**: the directed colimit of the `X`-chart orders `H_{|s|-1}` over the
finite supports `s ⊆ I`. -/
abbrev Template83Data.JH (I : Type u) [LinearOrder I] : Type u :=
  OCol83.Col (OCol83.phiH T.xcol.h I) (OCol83.phiH_comp T.xcol.h T.xcol.hcomp I)

noncomputable instance (I : Type u) [LinearOrder I] : LinearOrder (T.JH I) :=
  OCol83.instLinearOrderCol _ (OCol83.phiH_comp T.xcol.h T.xcol.hcomp I)

/-- **The colimit injection of a support** `ι_s : H_{|s|-1} ↪o J_H`. -/
noncomputable abbrev Template83Data.JHinj (T : Template83Data P Pr X Y incl mk) (I : Type u) [LinearOrder I] (s : OCol83.Idx I) :=
  OCol83.iota (OCol83.phiH T.xcol.h I) (OCol83.phiH_comp T.xcol.h T.xcol.hcomp I)
    (OCol83.phiH_id T.xcol.h T.xcol.hid I) s

/-- **Stage 3b: the `X`-part.** The order embedding `e₀ : J_H ↪o J` of the colimit of the
template's `X`-chart orders into the sample's base order, matching the hull match of stage (2) on
all positions of supports of at most `n + 2` indices: for every such support `s` and every element
`x` of the `X`-piece `X'_{|s|-1}`, the hull element of `x` (the unique `hh` of the `Y`-language hull
with the value of `x`) goes under the sample match `m_s` and `g` to `F(emb ∘ e₀ ∘ ι_s)(ε_s x)`. -/
structure Stage3bData83 (n : ℕ) {lam : Cardinal.{u}}
    (sd : SampleData83 P Pr T.c (arity83 n) lam) (I : Type u) [LinearOrder I] [Nonempty I]
    (s2 : Stage2Data83 T n sd I) where
  e0 : T.JH I ↪o sd.J
  hmatch : ∀ (s : Finset I) (hs : s.Nonempty) (hq : s.card ≤ n + 2)
      (x : (T.FX.obj s.card.pred).carrier),
    ∃ hh : Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc s.card.pred).v,
      Hull83.hullVal (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc s.card.pred).v hh =
        yPieceVal83 P Pr T.hc T.hcoh T.hY s.card.pred (T.η.app s.card.pred x) ∧
      sd.g (s2.m ⟨s, hs, hq.trans (by unfold arity83; omega)⟩ hh) =
        P.E.map (((T.JHinj I ⟨s, hs⟩).trans e0).trans sd.emb) ((T.xcol.ch s.card.pred).ε x)

/-- **Stage 3b (open).** Paper: "Extend the partial matches to embeddings of the entire orders ...
The initial partial maps are order embeddings by the recorded comparisons." -/
theorem infra_83_stage3b_X_part (n : ℕ) {lam : Cardinal.{u}}
    (sd : SampleData83 P Pr T.c (arity83 n) lam) (I : Type u) [LinearOrder I] [Nonempty I]
    (hI : #I ∈ P.eligible) (hlam : #I < lam) (s2 : Stage2Data83 T n sd I) :
    Nonempty (Stage3bData83 T n sd I s2) := by
  sorry

end Stage3X
end AEC
