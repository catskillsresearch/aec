module

public import AEC.Section8.Lemma83PieceMatch
public import AEC.Section8.Lemma83SampleData

@[expose] public section

/-!
# Lemma 8.3, bounded lists: stages (1) and (2) of `infra_83_bounded_list_match`

The first two stages of the proof of `infra_83_bounded_list_match` (see `Lemma83ListStages` for the
full description of the stages and their paper text): (1) the template piece `Stage1Data83`, (2) the
bounded hull match `Stage2Data83` of the sample. They are in their own file so that the sub-stages
of stage (3) (`Lemma83Stage3X`, ...) can use them.
-/

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}


/-- **The arity of the sample for the `n`-th nested list.** The entries of `nestedList83 D Piece n`
have horizontal width at most `n + 1` (`PieceSupport83`: `|J| ≤ n` plus the base point); the
positions of the retraction images `r_i(u)` need one more index `i`; comparing two such positions
needs twice that (paper: "The positions representing `r_i(u)` in `J_H` ... require only the
additional index `i`. Comparing two such positions requires at most twice a fixed finite arity"). -/
def arity83 (n : ℕ) : ℕ := 2 * (n + 2)

section Stages

variable {P : SingleModelData K} {Pr : StationaryPrescription K oneVertexShape P.scheme}
  {X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    P.scheme.Object #I hI}
  {incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI)) (P.scheme.asSystem hI (Y I hI))}
  {mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
    Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))}

/-- **Stage 1: the template piece.** A piece `X_I ≤ Y_u ≤ Y_I` (`inclu ; j = incl`) holding a
preimage `d` of the mark `mk_I` and the entries of the `n`-th nested list, the mark part of `d` at
the positions `m`. -/
structure Stage1Data83 (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      P.scheme.Object #I hI)
    (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
        (P.scheme.asSystem hI (Y I hI)))
    (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI)))
    (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) (D : ℕ → Set I)
    (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier) (n : ℕ) : Type (u + 1) where
  Yu : P.scheme.Object #I hI
  inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI)) (P.scheme.asSystem hI Yu)
  j : SystemArrow K oneVertexShape (P.scheme.asSystem hI Yu) (P.scheme.asSystem hI (Y I hI))
  m : Fin Pr.n → ((P.scheme.asSystem hI Yu).obj PUnit.unit).carrier
  d : ULift.{u} (Fin Pr.n) ⊕ nestedList83 D (fun J => (Piece J : Set (Y I hI).model.carrier)) n →
    Occurrence K oneVertexShape (P.scheme.asSystem hI Yu)
  hj : SystemArrow.comp inclu j = incl I hI
  hjd : ∀ s, j.mapOcc (d s) = seqJoint (fun a : ULift.{u} (Fin Pr.n) => mk I hI a.down)
    (fun k => (Y I hI).occ k.1) s
  hdm : ∀ a, d (Sum.inl a) = ⟨PUnit.unit, m a.down⟩

/-- **Stage 1 (proved from `infra_83_piece_for_list`).** Paper (proof of Lemma 8.3): the piece
`Y_u` is built to contain the tested list; it exists because the `n`-th nested list is bounded
(`infra_83_nested_lists`). -/
theorem infra_83_stage1_piece (I : Type u) [LinearOrder I] [Nonempty I]
    (hI : #I ∈ P.eligible) (D : ℕ → Set I)
    (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier)
    (hDm : Monotone D) (hDc : ∀ z, ∃ n, z ∈ D n) (hDk : ∀ n, #(D n) < #I)
    (hPk : ∀ J, #(Piece J) ≤ ls K) (n : ℕ) :
    Nonempty (Stage1Data83 P Pr X Y incl mk I hI D Piece n) := by
  obtain ⟨hcard, -, -⟩ := infra_83_nested_lists (P.aleph0_lt hI) (P.ls_lt hI) D hDm hDc hDk
    (fun J => (Piece J : Set (Y I hI).model.carrier)) hPk
  obtain ⟨Yu, inclu, j, m, d, hj, hjd, hdm⟩ := infra_83_piece_for_list P (incl I hI)
    (fun a : ULift.{u} (Fin Pr.n) => mk I hI a.down)
    (fun k : nestedList83 D (fun J => (Piece J : Set (Y I hI).model.carrier)) n =>
      (Y I hI).occ k.1) (hcard n)
  exact ⟨⟨Yu, inclu, j, m, d, hj, hjd, hdm⟩⟩

variable (T : Template83Data P Pr X Y incl mk)

/-- **Stage 2: the bounded hull match.** An order copy `e : I ↪o S.α` of the index order in the
sample's horizontal index set and, for every support `s ⊆ I` with `1 ≤ |s| ≤ q`, an `L`-embedding
of the template hull piece of `s` into the sample structure sending the generators to the moved
bundles `base ∘ e`, compatible along `s ⊆ t`. -/
structure Stage2Data83 (n : ℕ) {lam : Cardinal.{u}}
    (sd : SampleData83 P Pr T.c (arity83 n) lam) (I : Type u) [LinearOrder I] where
  e : I ↪o sd.S.α
  m : ∀ s : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n},
    Hull83.Hull (L := LS83.pairLangM3 P.E Pr.n) (Hull83.witB T.hc s.1.card.pred).v ↪[LS83.pairLangM3 P.E Pr.n]
      sd.N
  gen : ∀ s p, m s (Quotient.mk _ (FirstOrder.Language.Term.var p)) =
    Hull83.bundleOf (fun i => sd.base (e i)) s.1
      (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr s.2.1)).symm p
  compat : ∀ {s t : {s : Finset I // s.Nonempty ∧ s.card ≤ arity83 n}} (h : s.1 ⊆ t.1),
    (m t).comp (Hull83.hullMapEmb (Prod.map (placeSucc h s.2.1 t.2.1) id)
      (Hull83.tpPieceB_tp T.hc T.hcoh (placeSucc h s.2.1 t.2.1))) = m s

/-- **Stage 2 (proved from `infra_83_piece_matches_bounded_along` and `SampleData83.orderCopy`).**
The sample of stage 0 has a horizontal index set containing an order copy of the well-order `I`
(`#I ≤ lam`), and is homogeneous through arity `q`, so the template hull pieces of the supports
of at most `q` indices embed along it. -/
theorem infra_83_stage2_hull_match (n : ℕ) {lam : Cardinal.{u}}
    (sd : SampleData83 P Pr T.c (arity83 n) lam) (I : Type u) [LinearOrder I] [WellFoundedLT I]
    (hI : #I ≤ lam) : Nonempty (Stage2Data83 T n sd I) := by
  obtain ⟨e⟩ := sd.orderCopy I hI
  obtain ⟨m, hm1, hm2⟩ := infra_83_piece_matches_bounded_along
    (P := fun N _ => pairMAdmittedS2 P.E Pr.n N) T.hc T.hcoh sd.base sd.col_eq sd.hom e
  exact ⟨⟨e, m, hm1, hm2⟩⟩

end Stages
end AEC
