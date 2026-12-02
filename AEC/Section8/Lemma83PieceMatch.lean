module

public import AEC.Section8.Lemma83Isolation
public import AEC.Section8.Lemma83TupleDominated
public import AEC.Section8.Lemma83SampleLike
public import AEC.Section8.Lemma83MarkValues

@[expose] public section

/-!
# Lemma 8.3: matching bounded-width template pieces into a bounded-arity homogeneous sample

Paper (proof of Lemma 8.3, "Bounded horizontal arity"): the sample need only be homogeneous at the
bounded arities used; the positions of the tested list are matched by an order map into the
sample order. Here the order map `e : D ↪o S.α` is arbitrary (e.g. obtained by order saturation,
`OrderSat83.extend_orderEmbedding_linear`) and homogeneity is assumed only through arity `n`.
-/

universe u

open Cardinal FirstOrder

namespace AEC

/-- **Bundle types along an order map at bounded arity (proved).** For a sample homogeneous
through arity `n` and any order embedding `e : D ↪o S.α`, every enumeration of at most `n` moved
bundles `base ∘ e` has the template color. -/
theorem infra_83_sample_tp_orderMap_bounded {L : FirstOrder.Language.{u, u}} {r : ℕ}
    {c : (m : ℕ) → 0 < m → Hull83.TpColorB L r m}
    {S : Hull83.ColorSample (Hull83.TpColorB L r)} {M : Type u} [L.Structure M]
    (base : S.α → Fin r → M)
    (hcol : ∀ (m : ℕ) (s : Finset S.α) (h : s.card = m),
      S.col m s = Hull83.tpCode (Hull83.bundleOf base s h))
    {n : ℕ} (hhom : Hull83.Homog S n c) {D : Type u} [LinearOrder D] (e : D ↪o S.α) :
    ∀ (k : ℕ) (s : Finset D) (h : s.card = k + 1), k + 1 ≤ n →
      Hull83.tpCode (L := L) (Hull83.bundleOf (fun i => base (e i)) s h) =
        c (k + 1) (Nat.succ_pos k) := by
  intro k s h hkn
  have h' : (s.map e.toEmbedding).card = k + 1 := (Finset.card_map _).trans h
  have hb : Hull83.bundleOf (fun i => base (e i)) s h =
      Hull83.bundleOf base (s.map e.toEmbedding) h' :=
    funext fun p => infra_83_bundleOf_orderMap base e s h h' p
  rw [hb, ← hcol]
  exact hhom (k + 1) (Nat.succ_pos k) hkn _ h'

/-- **Compatible matches of bounded-width pieces along an order map (proved).** For a sample
homogeneous through arity `n` and any order embedding `e : D ↪o S.α`, the template pieces on the
supports `s ⊆ D` with `|s| ≤ n` embed into the sample structure, generators going to the moved
bundles, compatibly along `s ⊆ t`. -/
theorem infra_83_piece_matches_bounded_along {L : FirstOrder.Language.{u, u}}
    {P : ∀ (M : Type u) [L.Structure M], Prop} {r : ℕ}
    {c : (m : ℕ) → 0 < m → Hull83.TpColorB L r m}
    (hc : ∀ (n : ℕ) (κ : Cardinal.{u}), Hull83.Joint (Hull83.TpSampleB P r) n c κ)
    (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
      c m' hm' = Hull83.tpResB r f (c m hm))
    {S : Hull83.ColorSample (Hull83.TpColorB L r)} {M : Type u} [L.Structure M]
    (base : S.α → Fin r → M)
    (hcol : ∀ (m : ℕ) (s : Finset S.α) (h : s.card = m),
      S.col m s = Hull83.tpCode (Hull83.bundleOf base s h))
    {n : ℕ} (hhom : Hull83.Homog S n c) {D : Type u} [LinearOrder D] (e : D ↪o S.α) :
    ∃ m : ∀ s : {s : Finset D // s.Nonempty ∧ s.card ≤ n},
        Hull83.Hull (L := L) (Hull83.witB hc s.1.card.pred).v ↪[L] M,
      (∀ s p, m s (Quotient.mk _ (FirstOrder.Language.Term.var p)) =
        Hull83.bundleOf (fun i => base (e i)) s.1
          (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr s.2.1)).symm p) ∧
      ∀ {s t : {s : Finset D // s.Nonempty ∧ s.card ≤ n}} (h : s.1 ⊆ t.1),
        (m t).comp (Hull83.hullMapEmb (Prod.map (placeSucc h s.2.1 t.2.1) id)
          (Hull83.tpPieceB_tp hc hcoh (placeSucc h s.2.1 t.2.1))) = m s := by
  have htp := infra_83_sample_tp_orderMap_bounded base hcol hhom e
  have key : ∀ s : {s : Finset D // s.Nonempty ∧ s.card ≤ n}, ∃ f :
      Hull83.Hull (L := L) (Hull83.witB hc s.1.card.pred).v ↪[L] M, ∀ p,
        f (Quotient.mk _ (FirstOrder.Language.Term.var p)) =
          Hull83.bundleOf (fun i => base (e i)) s.1
            (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr s.2.1)).symm p := by
    intro s
    have hs := (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr s.2.1)).symm
    have h' : Hull83.tpCode (L := L) (Hull83.witB hc s.1.card.pred).v =
        Hull83.tpCode (Hull83.bundleOf (fun i => base (e i)) s.1 hs ∘ id) :=
      (Hull83.witB hc s.1.card.pred).tp.trans
        (htp _ s.1 hs ((Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr s.2.1)).le.trans s.2.2)).symm
    exact ⟨(Hull83.hullEmb (Hull83.bundleOf (fun i => base (e i)) s.1 hs)).comp
      (Hull83.hullMapEmb id h'), fun p => rfl⟩
  choose m hm using key
  refine ⟨m, hm, fun {s t} h => ?_⟩
  exact infra_83_hull_match_compat _ _ (m s) (m t) _ _ (hm s) (hm t)
    (fun p => infra_83_bundleOf_placeSucc (fun i => base (e i)) h s.2.1 t.2.1 _ _ p)


section
variable {K : AbstractElementaryClass.{u}}

/-- **Galois-type match from an arrow of a piece (proved).** Paper (Lemma 8.3 proof): "F of that
order map embeds `X_H` into `X`, identifying `u` with `u*`". If a sub-object `Y_u` of the value
`Y_I` over `X_I` (`inclu ; j = inclI`) contains the tested tuple `d` and maps by `h` into the
sample's `U` over `toA` (`inclu ; h = toA ; incl`), then `tp(j(d)/X_I)` in `Y_I` equals the
restriction along `toA` of `tp(h(d)/A)`: the `SameGaloisType` input of
`infra_83_marked_of_marked_matches` needs only an arrow of the piece `Y_u`, not of `Y_I`. -/
theorem infra_83_sgt_of_piece_arrow (P : SingleModelData K) {ν l : Cardinal.{u}}
    {hν : ν ∈ P.eligible} {hl : l ∈ P.eligible}
    {X Yu YI : P.scheme.Object ν hν} {A U : P.scheme.Object l hl}
    (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hν X) (P.scheme.asSystem hν Yu))
    (inclI : SystemArrow K oneVertexShape (P.scheme.asSystem hν X) (P.scheme.asSystem hν YI))
    (j : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu) (P.scheme.asSystem hν YI))
    (hj : SystemArrow.comp inclu j = inclI)
    (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hν X) (P.scheme.asSystem hl A))
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hl A) (P.scheme.asSystem hl U))
    (h : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu) (P.scheme.asSystem hl U))
    (hh : SystemArrow.comp inclu h = SystemArrow.comp toA incl)
    {idx : Type u} (d : idx → Occurrence K oneVertexShape (P.scheme.asSystem hν Yu))
    (hd : #idx < ν) :
    SameGaloisType (asTuple inclI trivial (fun k => j.mapOcc (d k)))
      ((asTuple incl trivial (fun k => h.mapOcc (d k))).restrict toA trivial)
      (Equiv.refl _) (Equiv.refl _) := by
  have h12 : SameGaloisType (asTuple inclu trivial d)
      ((asTuple incl trivial (fun k => h.mapOcc (d k))).restrict toA trivial)
      (Equiv.refl _) (Equiv.refl _) :=
    ⟨l, hl, U, h, SystemArrow.refl _, trivial, trivial,
      fun v => congrArg (fun φ : SystemArrow K oneVertexShape _ _ => φ.onVertex v) hh,
      fun k => rfl⟩
  have h23 : SameGaloisType (asTuple inclu trivial d) (asTuple inclI trivial (fun k => j.mapOcc (d k)))
      (Equiv.refl _) (Equiv.refl _) :=
    ⟨ν, hν, YI, j, SystemArrow.refl _, trivial, trivial,
      fun v => congrArg (fun φ : SystemArrow K oneVertexShape _ _ => φ.onVertex v) hj,
      fun k => rfl⟩
  have hσ : ℵ₀ ≤ max ℵ₀ #idx := le_max_left _ _
  have hσν : max ℵ₀ #idx < ν := max_lt (P.aleph0_lt hν) hd
  have T := infra_612_galois_trans_last_base h12.symm h23 (max ℵ₀ #idx) hσ hσν
    (le_max_right _ _) rfl
  exact T.symm
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 3200000 in
/-- **Marked from piece arrows into marked sample pairs (proved).** As
`infra_83_marked_of_marked_matches_card`, with the Galois-type match supplied by
`infra_83_sgt_of_piece_arrow`: for each bounded `c` it suffices to give a piece `Y_u` of `Y'` over
`X'` holding a preimage `d` of `(b, c)`, an arrow `h : Y_u → N.Y` over `toA : X' → N.X` sending the
mark part of `d` to the sample mark (along `τ`), and at least `ν` Cor 6.16 indices whose
retractions send `h(d)` into `toA[X']`. -/
theorem infra_83_marked_of_piece_arrows (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {ν : Cardinal.{u}}
    (hνC : ν ∈ infra_615_closed P) (hνT : ν ∈ infra_78_closedTail P)
    {X' Y' : P.scheme.Object ν hνC.1}
    (incl' : SystemArrow K oneVertexShape (P.scheme.asSystem hνC.1 X')
      (P.scheme.asSystem hνC.1 Y'))
    {bIdx : Type u} [Finite bIdx]
    (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hνC.1 Y'))
    (hmatch : ∀ (cIdx : Type u) (c : cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hνC.1 Y')),
      #cIdx < ν →
      ∃ (N : MarkedPair K oneVertexShape P.scheme Pr) (hlC : N.μ ∈ infra_615_closed P)
        (_ : N.μ ∈ infra_78_closedTail P) (_ : ν ≤ N.μ)
        (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hνC.1 X')
          (P.scheme.asSystem hlC.1 N.X))
        (R : ApproximateRetraction K oneVertexShape P.scheme N.hμ N.X N.Y N.incl)
        (τ : bIdx ≃ N.bIdx) (Yu : P.scheme.Object ν hνC.1)
        (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hνC.1 X')
          (P.scheme.asSystem hνC.1 Yu))
        (j : SystemArrow K oneVertexShape (P.scheme.asSystem hνC.1 Yu)
          (P.scheme.asSystem hνC.1 Y'))
        (h : SystemArrow K oneVertexShape (P.scheme.asSystem hνC.1 Yu)
          (P.scheme.asSystem hlC.1 N.Y))
        (d : bIdx ⊕ cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hνC.1 Yu)),
        SystemArrow.comp inclu j = incl' ∧
        SystemArrow.comp inclu h = SystemArrow.comp toA N.incl ∧
        (∀ s, j.mapOcc (d s) = seqJoint b c s) ∧
        (∀ a, h.mapOcc (d (Sum.inl a)) = N.b (τ a)) ∧
        ν ≤ #{i : R.index // ∀ s, ∃ y, toA.onVertex (d s).1 y =
          (R.retr i).onVertex (d s).1 (h.onVertex (d s).1 (d s).2)}) :
    (∃ realEq : bIdx ≃ (Pr.assign hνC.1 X').idx,
      SameGaloisType (asTuple incl' trivial b) (Pr.assign hνC.1 X') realEq (Equiv.refl _)) ∧
    AllDominated incl' trivial bIdx b := by
  refine infra_83_marked_of_marked_matches_card P Pr hνC hνT incl' trivial b
    (fun cIdx c hc => ?_)
  obtain ⟨N, hlC, hlT, hνl, toA, R, τ, Yu, inclu, j, h, d, hj, hh, hjd, hb, hcount⟩ :=
    hmatch cIdx c hc
  let cU : cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hlC.1 N.Y) :=
    fun k => h.mapOcc (d (Sum.inr k))
  have hx : seqJoint (fun a => N.b (τ a)) cU = fun s => h.mapOcc (d s) := by
    funext s
    rcases s with a | k
    · exact (hb a).symm
    · rfl
  have hy : seqJoint b c = fun s => j.mapOcc (d s) := by
    funext s
    exact (hjd s).symm
  have hd : #(bIdx ⊕ cIdx) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (P.aleph0_le hνC.1)
      ((Cardinal.lt_aleph0_of_finite bIdx).trans_le (P.aleph0_le hνC.1)) hc
  refine ⟨N, hlC, hlT, hνl, toA, trivial, R, τ, cU, ?_, ?_⟩
  · rw [hx]
    exact hcount
  · rw [hx, hy]
    exact infra_83_sgt_of_piece_arrow P inclu incl' j hj toA N.incl h hh d hd
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 3200000 in
/-- **Lemma 8.3 (P.scheme) reduced to piece arrows of the template values (proved reduction).**
For the constructed pair template, `Lemma83Conclusion` holds once, for every value on a well-order
`I` with `#I` in the closed tail and every bounded tuple `c` of `Y_I`, there are a marked sample
pair `N` at a closed level `≥ #I`, `toA : X_I → N.X`, a Cor 6.16 family `R`, a piece `Y_u` of
`Y_I` over `X_I` holding a preimage `d` of `(mk_I, c)`, and `h : Y_u → N.Y` over `toA` carrying the
mark part of `d` to `N.b ∘ τ`, with at least `#I` indices whose retractions send `h(d)` into
`toA[X_I]` (`infra_83_marked_of_piece_arrows`). -/
theorem infra_83_full_single_of_piece_arrows (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))),
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P)
          (cIdx : Type u)
          (c : cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hI.2.1 (Y I hI.2.1))),
          #cIdx < #I →
          ∃ (N : MarkedPair K oneVertexShape P.scheme Pr) (hlC : N.μ ∈ infra_615_closed P)
            (_ : N.μ ∈ infra_78_closedTail P) (_ : #I ≤ N.μ)
            (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 (X I hI.2.1))
              (P.scheme.asSystem hlC.1 N.X))
            (R : ApproximateRetraction K oneVertexShape P.scheme N.hμ N.X N.Y N.incl)
            (τ : ULift.{u} (Fin Pr.n) ≃ N.bIdx) (Yu : P.scheme.Object #I hI.2.1)
            (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 (X I hI.2.1))
              (P.scheme.asSystem hI.2.1 Yu))
            (j : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 Yu)
              (P.scheme.asSystem hI.2.1 (Y I hI.2.1)))
            (h : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 Yu)
              (P.scheme.asSystem hlC.1 N.Y))
            (d : ULift.{u} (Fin Pr.n) ⊕ cIdx →
              Occurrence K oneVertexShape (P.scheme.asSystem hI.2.1 Yu)),
            SystemArrow.comp inclu j = incl I hI.2.1 ∧
            SystemArrow.comp inclu h = SystemArrow.comp toA N.incl ∧
            (∀ s, j.mapOcc (d s) =
              seqJoint (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down) c s) ∧
            (∀ a, h.mapOcc (d (Sum.inl a)) = N.b (τ a)) ∧
            #I ≤ #{i : R.index // ∀ s, ∃ y, toA.onVertex (d s).1 y =
              (R.retr i).onVertex (d s).1 (h.onVertex (d s).1 (d s).2)}) →
      Lemma83Conclusion P.scheme Pr := by
  obtain ⟨F, X, Y, eX, eY, incl, mk, hincl, harr⟩ := infra_83_pair_template_clauses P Pr
  refine ⟨X, Y, incl, mk, fun hS => ?_⟩
  refine infra_83_conclusion_of_marked_values_idx P Pr F X Y eX eY incl mk hincl harr _
    (infra_83_closed_tail P) (fun I _ _ _ hI => ?_)
  obtain ⟨hR, hD⟩ := infra_83_marked_of_piece_arrows P Pr hI.2 hI.1 (incl I hI.2.1)
    (fun j : ULift.{u} (Fin Pr.n) => mk I hI.2.1 j.down) (hS I hI)
  obtain ⟨realEq, hr⟩ := hR
  exact ⟨ULift.{u} (Fin Pr.n), Equiv.refl _, realEq, hr, hD⟩
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Tuple count from a piece-level count (proved).** If at least `ν` retractions send the whole
piece `h[Y_u]` into `toA[X']` (the form produced by `infra_83_retained_of_match_ret` with
`onX = toA`, `onY = h`), then at least `ν` send `h(d)` into `toA[X']` for any tuple `d` of `Y_u`:
the count clause of `infra_83_marked_of_piece_arrows`. -/
theorem infra_83_tuple_count_of_piece_count (P : SingleModelData K) {ν l : Cardinal.{u}}
    {hν : ν ∈ P.eligible} {hl : l ∈ P.eligible}
    {X' Yu : P.scheme.Object ν hν} {A U : P.scheme.Object l hl}
    (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hl A))
    (h : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu) (P.scheme.asSystem hl U))
    {ι : Type u} (r : ι → SystemArrow K oneVertexShape (P.scheme.asSystem hl U)
      (P.scheme.asSystem hl A))
    {idx : Type u} (d : idx → Occurrence K oneVertexShape (P.scheme.asSystem hν Yu))
    (hcount : ν ≤ #{i : ι // ∀ x, ∃ y, toA.onVertex PUnit.unit y =
      (r i).onVertex PUnit.unit (h.onVertex PUnit.unit x)}) :
    ν ≤ #{i : ι // ∀ s, ∃ y, toA.onVertex (d s).1 y =
      (r i).onVertex (d s).1 (h.onVertex (d s).1 (d s).2)} := by
  refine hcount.trans (Cardinal.mk_subtype_mono fun i hi s => ?_)
  obtain ⟨v, x⟩ := d s
  cases v
  exact hi x
end


section
variable {K : AbstractElementaryClass.{u}}
open FirstOrder.Language

/-- **The sample identification is a `τ`-isomorphism (proved).** In a sample-like structure
(`XSampleLike`: `g : N ≃ F(Jp)` preserving the `τ`-functions and relations of the reduct), `g`
is an isomorphism of `τ`-structures from the `τ`-reduct of `N` onto `F(Jp)`. -/
def infra_83_sample_tauEquiv (E : OrderPresentation K) (n : ℕ) {N : Type u}
    [(LS83.pairLangM3 E n).Structure N] {Jp : Type u} [LinearOrder Jp] [Nonempty Jp]
    (g : N ≃ (E.obj Jp).carrier)
    (hfun : ∀ {k} (f : K.τ.Functions k) (x : Fin k → N),
      g (@Structure.funMap _ _ ((tauRed E n).reduct N) k f x) = Structure.funMap f (g ∘ x))
    (hrel : ∀ {k} (r : K.τ.Relations k) (x : Fin k → N),
      (@Structure.RelMap _ _ ((tauRed E n).reduct N) k r x ↔ Structure.RelMap r (g ∘ x))) :
    @Language.Equiv K.τ N (E.obj Jp).carrier ((tauRed E n).reduct N) _ :=
  letI := (tauRed E n).reduct N
  { toEquiv := g
    map_fun' := fun f x => hfun f x
    map_rel' := fun r x => (hrel r x).symm }

/-- **`X_H` into the sample's `X` along an order map (proved).** For a sample-like structure with
`g : N ≃ F(Jp)` and `X = g⁻¹[F(emb)[F(J)]]`, every order embedding `e : J₀ ↪o J` gives a
`τ`-embedding `F(J₀) → N` (into the `τ`-reduct) with image inside the sample's `X`: the paper's
"F of that order map embeds `X_H = F(J_H)` into `X = F(J)`". -/
theorem infra_83_sample_X_embedding (E : OrderPresentation K) (n : ℕ) {N : Type u}
    [(LS83.pairLangM3 E n).Structure N] {J Jp J0 : Type u} [LinearOrder J] [Nonempty J]
    [LinearOrder Jp] [Nonempty Jp] [LinearOrder J0] [Nonempty J0]
    (emb : J ↪o Jp) (g : N ≃ (E.obj Jp).carrier)
    (hfun : ∀ {k} (f : K.τ.Functions k) (x : Fin k → N),
      g (@Structure.funMap _ _ ((tauRed E n).reduct N) k f x) = Structure.funMap f (g ∘ x))
    (hrel : ∀ {k} (r : K.τ.Relations k) (x : Fin k → N),
      (@Structure.RelMap _ _ ((tauRed E n).reduct N) k r x ↔ Structure.RelMap r (g ∘ x)))
    (e : J0 ↪o J) :
    ∃ φ : @Language.Embedding K.τ (E.obj J0).carrier N _ ((tauRed E n).reduct N),
      ∀ x, g (φ x) = E.map emb (E.map e x) := by
  letI := (tauRed E n).reduct N
  let G := infra_83_sample_tauEquiv E n g hfun hrel
  refine ⟨G.symm.toEmbedding.comp ((E.map emb).comp (E.map e)), fun x => ?_⟩
  show G (G.symm _) = _
  rw [Language.Equiv.apply_symm_apply]
  rfl
end


section
variable {K : AbstractElementaryClass.{u}}
open FirstOrder.Language

/-- **Pair square into a sample along order maps (proved).** In a sample-like structure with
`g : N ≃ F(Jp)`, order embeddings `e₀ : J₀ ↪o J` (the `X`-part) and `e : Z₀ ↪o Jp` (the `Y`-part)
with an inclusion `i₀ : J₀ ↪o Z₀` such that `e₀ ; emb = i₀ ; e` give `τ`-embeddings
`φX : F(J₀) → N`, `φY : F(Z₀) → N` with `φY ∘ F(i₀) = φX`, `φX` landing in the sample's `X`:
the square `inclu ; h = toA ; incl` of `infra_83_sgt_of_piece_arrow` at the level of carriers. -/
theorem infra_83_sample_pair_square (E : OrderPresentation K) (n : ℕ) {N : Type u}
    [(LS83.pairLangM3 E n).Structure N] {J Jp J0 Z0 : Type u} [LinearOrder J] [Nonempty J]
    [LinearOrder Jp] [Nonempty Jp] [LinearOrder J0] [Nonempty J0] [LinearOrder Z0] [Nonempty Z0]
    (emb : J ↪o Jp) (g : N ≃ (E.obj Jp).carrier)
    (hfun : ∀ {k} (f : K.τ.Functions k) (x : Fin k → N),
      g (@Structure.funMap _ _ ((tauRed E n).reduct N) k f x) = Structure.funMap f (g ∘ x))
    (hrel : ∀ {k} (r : K.τ.Relations k) (x : Fin k → N),
      (@Structure.RelMap _ _ ((tauRed E n).reduct N) k r x ↔ Structure.RelMap r (g ∘ x)))
    (e0 : J0 ↪o J) (e : Z0 ↪o Jp) (i0 : J0 ↪o Z0) (hsq : e0.trans emb = i0.trans e) :
    ∃ (φX : @Language.Embedding K.τ (E.obj J0).carrier N _ ((tauRed E n).reduct N))
      (φY : @Language.Embedding K.τ (E.obj Z0).carrier N _ ((tauRed E n).reduct N)),
      (∀ x, g (φX x) = E.map emb (E.map e0 x)) ∧ (∀ y, g (φY y) = E.map e y) ∧
      ∀ x, φY (E.map i0 x) = φX x := by
  letI := (tauRed E n).reduct N
  let G := infra_83_sample_tauEquiv E n g hfun hrel
  refine ⟨G.symm.toEmbedding.comp ((E.map emb).comp (E.map e0)), G.symm.toEmbedding.comp (E.map e),
    fun x => ?_, fun y => ?_, fun x => ?_⟩
  · show G (G.symm _) = _
    rw [Language.Equiv.apply_symm_apply]
    rfl
  · show G (G.symm _) = _
    rw [Language.Equiv.apply_symm_apply]
  · apply G.injective
    show G (G.symm _) = G (G.symm _)
    rw [Language.Equiv.apply_symm_apply, Language.Equiv.apply_symm_apply]
    have h1 := congrArg (fun φ => φ x) (E.map_comp i0 e)
    have h2 := congrArg (fun φ => φ x) (E.map_comp e0 emb)
    simp only [Language.Embedding.comp_apply] at h1 h2
    show E.map e (E.map i0 x) = E.map emb (E.map e0 x)
    rw [← h1, ← h2, hsq]
end


/-- **Order maps for the pair square by saturation (proved).** Paper (Lemma 8.3 proof): "extend
these partial order maps to `J_H → J`, `W_H → W` by saturation". Given the `X`-part map
`e₀ : J₀ ↪o J`, an inclusion `i₀ : J₀ ↪o Z₀`, and a strictly increasing partial map `f` on
`D ⊆ Z₀` (the matched positions) that contains `i₀[J₀]` and agrees there with `emb ∘ e₀`, a
`κ`-order-saturated `Jp` with `|Z₀| < κ` admits `e : Z₀ ↪o Jp` extending `f` with
`e₀ ; emb = i₀ ; e` (the hypothesis `hsq` of `infra_83_sample_pair_square`). -/
theorem infra_83_square_extension {κ : Cardinal.{u}} {J Jp J0 Z0 : Type u} [LinearOrder J]
    [LinearOrder Jp] [LinearOrder J0] [LinearOrder Z0]
    (hsat : OrderSat83.OrderSaturated κ Jp) (hZ : #Z0 < κ)
    (emb : J ↪o Jp) (e0 : J0 ↪o J) (i0 : J0 ↪o Z0) (D : Set Z0) (f : D → Jp)
    (hf : StrictMono f) (hD : ∀ x, i0 x ∈ D) (hfa : ∀ x, f ⟨i0 x, hD x⟩ = emb (e0 x)) :
    ∃ e : Z0 ↪o Jp, (∀ d : D, e d = f d) ∧ e0.trans emb = i0.trans e := by
  obtain ⟨g, hg, hgf⟩ := OrderSat83.extend_strictMono_linear hsat hZ D f hf
  refine ⟨OrderEmbedding.ofStrictMono g hg, hgf, ?_⟩
  ext x
  show emb (e0 x) = g (i0 x)
  rw [← hfa x]
  exact (hgf ⟨i0 x, hD x⟩).symm


section
variable {K : AbstractElementaryClass.{u}}

/-- **The sample's `X`-identification is bijective (proved).** In ret-sample data (`RetSampleLike`:
`eX : F(J) → X` surjective with `F (incl (eX x)) = F(emb) x`), `eX` is also injective, since
`F(emb)` is. So `X ≃ F(J)` as sets; the order maps `F(e₀)` of `infra_83_sample_pair_square`
transport to maps into `X`. -/
theorem infra_83_eX_bijective (P : SingleModelData K)
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {M : MarkedPair K oneVertexShape P.scheme Pr}
    {J Jp : Type u} [LinearOrder J] [Nonempty J] [LinearOrder Jp] [Nonempty Jp] (emb : J ↪o Jp)
    (eX : (P.E.obj J).carrier → ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
    (F : ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier → (P.E.obj Jp).carrier)
    (hsurj : Function.Surjective eX)
    (hF : ∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x) :
    Function.Bijective eX := by
  refine ⟨fun x y hxy => (P.E.map emb).injective ?_, hsurj⟩
  rw [← hF x, ← hF y, hxy]
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Ret-sample data carry strong `τ`-identifications (proved).** The strengthened
`RetSampleLike` (cycle 183; verified on the real samples in `infra_83_pairMS3_coherent_colors`)
records `eX : F(J) → X` as a strong bijective `τ`-embedding and `F : Y → F(Jp)` as a strong
`τ`-embedding with `F ∘ incl ∘ eX = F(emb)`: the inputs for turning the order-map embeddings of
`infra_83_sample_pair_square` into scheme arrows into the sample pair. -/
theorem infra_83_ret_sample_tau (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {N : Type u}
    [(LS83.pairLangM3 P.E Pr.n).Structure N] (h : RetSampleLike P Pr N) :
    ∃ (M : MarkedPair K oneVertexShape P.scheme Pr) (J Jp : Type u) (_ : LinearOrder J)
      (_ : Nonempty J) (_ : LinearOrder Jp) (_ : Nonempty Jp) (emb : J ↪o Jp)
      (eX : Language.Embedding K.τ (P.E.obj J).carrier
        ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
      (F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
        (P.E.obj Jp).carrier),
      Function.Bijective eX ∧ K.Strong eX ∧ K.Strong F ∧
      ∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x := by
  obtain ⟨M, J, Jp, i1, i2, i3, i4, emb, -, eX, F, -, -, hsurj, -, hsX, hsF, hF, -⟩ := h
  exact ⟨M, J, Jp, i1, i2, i3, i4, emb, eX, F,
    infra_83_eX_bijective P emb eX F hsurj hF, hsX, hsF, hF⟩
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **`X_H = F(J₀)` into the sample's `X` as a strong embedding (proved).** In ret-sample data,
for an order embedding `e₀ : J₀ ↪o J` the composite `eX ∘ F(e₀) : F(J₀) → X` is a strong
`τ`-embedding whose image read in `F(Jp)` is `F(emb) ∘ F(e₀)`: the carrier map of `toA` in the
paper's "F of that order map embeds `X_H` into `X`". -/
theorem infra_83_sample_toA (P : SingleModelData K)
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {M : MarkedPair K oneVertexShape P.scheme Pr}
    {J Jp J0 : Type u} [LinearOrder J] [Nonempty J] [LinearOrder Jp] [Nonempty Jp]
    [LinearOrder J0] [Nonempty J0] (emb : J ↪o Jp)
    (eX : Language.Embedding K.τ (P.E.obj J).carrier
      ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
    (F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
      (P.E.obj Jp).carrier)
    (hsX : K.Strong eX) (hF : ∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x)
    (e0 : J0 ↪o J) :
    ∃ φ : Language.Embedding K.τ (P.E.obj J0).carrier
        ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier,
      K.Strong φ ∧ ∀ x, F (M.incl.onVertex PUnit.unit (φ x)) = P.E.map emb (P.E.map e0 x) :=
  ⟨eX.comp (P.E.map e0), K.strong_trans _ _ (P.E.map_strong e0) hsX, fun x => hF _⟩
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **`toA` as a scheme arrow (proved).** If the template-side base `X'` (a scheme object at a
level `ν`) is identified with `F(J₀)` by a strong `τ`-embedding `ψ` (as `X_I ≅ F(J_I)`,
`infra_83_X_hull_eq_FJ`), then for every order embedding `e₀ : J₀ ↪o J` into the `X`-order of a
ret-sample there is a scheme arrow `toA : X' → M.X` whose values read in `F(Jp)` are
`F(emb) (F(e₀) (ψ x))`. -/
theorem infra_83_toA_arrow (P : SingleModelData K)
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {M : MarkedPair K oneVertexShape P.scheme Pr}
    {ν : Cardinal.{u}} {hν : ν ∈ P.eligible} (X' : P.scheme.Object ν hν)
    {J Jp J0 : Type u} [LinearOrder J] [Nonempty J] [LinearOrder Jp] [Nonempty Jp]
    [LinearOrder J0] [Nonempty J0] (emb : J ↪o Jp)
    (eX : Language.Embedding K.τ (P.E.obj J).carrier
      ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
    (F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
      (P.E.obj Jp).carrier)
    (hsX : K.Strong eX) (hF : ∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x)
    (ψ : Language.Embedding K.τ ((P.scheme.asSystem hν X').obj PUnit.unit).carrier
      (P.E.obj J0).carrier) (hψ : K.Strong ψ) (e0 : J0 ↪o J) :
    ∃ toA : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem M.hμ M.X),
      ∀ x, F (M.incl.onVertex PUnit.unit (toA.onVertex PUnit.unit x)) =
        P.E.map emb (P.E.map e0 (ψ x)) := by
  obtain ⟨φ, hφ, hφF⟩ := infra_83_sample_toA P emb eX F hsX hF e0
  exact ⟨⟨fun _ => φ.comp ψ, fun _ => K.strong_trans _ _ hψ hφ, fun h => h.elim⟩,
    fun x => hφF (ψ x)⟩
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **The piece arrow `h` by factoring through the sample's `F` (proved).** If the piece `Y_u`
(a scheme object) maps by a strong `τ`-embedding `gY` into `F(Jp)` with image inside the copy
`F[M.Y]` of the sample's `Y` (e.g. `gY = F(e) ∘ ψ_Y` from the pair square), then there is a scheme
arrow `h : Y_u → M.Y` with `F ∘ h = gY`; strongness of `h` is AEC coherence. -/
theorem infra_83_piece_arrow_factor (P : SingleModelData K)
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {M : MarkedPair K oneVertexShape P.scheme Pr}
    {ν : Cardinal.{u}} {hν : ν ∈ P.eligible} (Yu : P.scheme.Object ν hν)
    {Jp : Type u} [LinearOrder Jp] [Nonempty Jp]
    (F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
      (P.E.obj Jp).carrier) (hsF : K.Strong F)
    (gY : Language.Embedding K.τ ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier
      (P.E.obj Jp).carrier) (hgY : K.Strong gY)
    (hr : ∀ x, gY x ∈ Set.range F) :
    ∃ h : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu) (P.scheme.asSystem M.hμ M.Y),
      ∀ x, F (h.onVertex PUnit.unit x) = gY x := by
  classical
  choose h0 hh0 using hr
  let hE : Language.Embedding K.τ ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier
      ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier :=
    { toFun := h0
      inj' := fun a b hab => gY.injective (by rw [← hh0 a, ← hh0 b, hab])
      map_fun' := fun {n} f x => F.injective (by
        rw [hh0, gY.map_fun, F.map_fun]
        congr 1
        funext i
        exact (hh0 (x i)).symm)
      map_rel' := fun {n} r x => by
        rw [← F.map_rel, ← gY.map_rel]
        have : (F ∘ (h0 ∘ x)) = gY ∘ x := funext fun i => hh0 (x i)
        rw [this] }
  have hcomp : F.comp hE = gY := by
    ext x
    exact hh0 x
  have hsh : K.Strong hE := K.coherence hE gY F hgY hsF hcomp
  exact ⟨⟨fun _ => hE, fun _ => hsh, fun h => h.elim⟩, fun x => hh0 x⟩
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **The pair square from the `F(Jp)` readings (proved).** If `toA : X' → M.X`,
`inclu : X' → Y_u` and `h : Y_u → M.Y` satisfy `F (h (inclu x)) = F (incl (toA x))` for every `x`
(as produced by `infra_83_toA_arrow`, `infra_83_piece_arrow_factor` and the order square
`infra_83_sample_pair_square`), then `inclu ; h = toA ; incl` as scheme arrows (`F` injective):
the hypothesis `hh` of `infra_83_sgt_of_piece_arrow`. -/
theorem infra_83_square_of_F (P : SingleModelData K)
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {M : MarkedPair K oneVertexShape P.scheme Pr}
    {ν : Cardinal.{u}} {hν : ν ∈ P.eligible} {X' Yu : P.scheme.Object ν hν}
    {Jp : Type u} [LinearOrder Jp] [Nonempty Jp]
    (F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
      (P.E.obj Jp).carrier)
    (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Yu))
    (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem M.hμ M.X))
    (h : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu) (P.scheme.asSystem M.hμ M.Y))
    (hpt : ∀ x, F (h.onVertex PUnit.unit (inclu.onVertex PUnit.unit x)) =
      F (M.incl.onVertex PUnit.unit (toA.onVertex PUnit.unit x))) :
    SystemArrow.comp inclu h = SystemArrow.comp toA M.incl := by
  apply SystemArrow.ext
  intro v
  cases v
  ext x
  exact F.injective (hpt x)
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **The arrow part of one bounded-list match from `F(Jp)` readings (proved).** In ret-sample
data (`infra_83_ret_sample_tau`), let the template-side base `X'` be identified with `F(J₀)` by a
strong `ψ`, let `e₀ : J₀ ↪o J`, and let the piece `Y_u ⊇ X'` (`inclu`) map by a strong `gY` into
`F(Jp)` inside `F[M.Y]`, agreeing on `X'` with `F(emb) ∘ F(e₀) ∘ ψ`. Then there are scheme arrows
`toA : X' → M.X` and `h : Y_u → M.Y` forming the pair square, with `F ∘ h = gY`: the arrow inputs
of `infra_83_marked_of_piece_arrows`. -/
theorem infra_83_piece_match_arrows (P : SingleModelData K)
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {M : MarkedPair K oneVertexShape P.scheme Pr}
    {ν : Cardinal.{u}} {hν : ν ∈ P.eligible} {X' Yu : P.scheme.Object ν hν}
    {J Jp J0 : Type u} [LinearOrder J] [Nonempty J] [LinearOrder Jp] [Nonempty Jp]
    [LinearOrder J0] [Nonempty J0] (emb : J ↪o Jp)
    (eX : Language.Embedding K.τ (P.E.obj J).carrier
      ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
    (F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
      (P.E.obj Jp).carrier)
    (hsX : K.Strong eX) (hsF : K.Strong F)
    (hF : ∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x)
    (ψ : Language.Embedding K.τ ((P.scheme.asSystem hν X').obj PUnit.unit).carrier
      (P.E.obj J0).carrier) (hψ : K.Strong ψ) (e0 : J0 ↪o J)
    (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Yu))
    (gY : Language.Embedding K.τ ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier
      (P.E.obj Jp).carrier) (hgY : K.Strong gY)
    (hr : ∀ x, gY x ∈ Set.range F)
    (hX : ∀ x, gY (inclu.onVertex PUnit.unit x) = P.E.map emb (P.E.map e0 (ψ x))) :
    ∃ (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hν X')
        (P.scheme.asSystem M.hμ M.X))
      (h : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu)
        (P.scheme.asSystem M.hμ M.Y)),
      SystemArrow.comp inclu h = SystemArrow.comp toA M.incl ∧
      ∀ x, F (h.onVertex PUnit.unit x) = gY x := by
  obtain ⟨toA, htoA⟩ := infra_83_toA_arrow P X' emb eX F hsX hF ψ hψ e0
  obtain ⟨h, hh⟩ := infra_83_piece_arrow_factor P Yu F hsF gY hgY hr
  refine ⟨toA, h, infra_83_square_of_F P F inclu toA h fun x => ?_, hh⟩
  rw [hh, hX, htoA]
end


section
variable {K : AbstractElementaryClass.{u}}
open FirstOrder.Language

set_option maxHeartbeats 1600000 in
/-- **The count clause of one bounded-list match (proved).** For a piece `X' ≤ Y_u` with scheme
arrows `toA`, `h` into a ret-sample forming the pair square, an `L₀`-embedding `mY` of `Y_u`
reading `F ∘ h` with `ret` interpreted by the evaluation `G`, and the sort intersection `hmeet`
on the piece: at least `ν = |X'|` Cor 6.16 indices send `h(d)` into `toA[X']` for every tuple `d`
of `Y_u` (`infra_83_retained_of_match_ret` + `infra_83_tuple_count_of_piece_count`). -/
theorem infra_83_piece_count (P : SingleModelData K)
    {Pr : StationaryPrescription K oneVertexShape P.scheme}
    {J Jplus : Type u} [LinearOrder J] [Nonempty J] [LinearOrder Jplus] [Nonempty Jplus]
    {M : MarkedPair K oneVertexShape P.scheme Pr}
    (eX : (P.E.obj J).carrier → ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
    (hsurj : Function.Surjective eX) (emb : J ↪o Jplus)
    (F : ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier → (P.E.obj Jplus).carrier)
    (hF : ∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x)
    (hFi : Function.Injective (fun z => F (M.incl.onVertex PUnit.unit z)))
    (R : ApproximateRetraction K oneVertexShape P.scheme M.hμ M.X M.Y M.incl)
    (code : R.index → (P.E.obj J).carrier) (hcode : Function.Bijective code)
    (G : (P.E.obj Jplus).carrier → (P.E.obj Jplus).carrier → (P.E.obj Jplus).carrier)
    (heval : ∀ i y, G (P.E.map emb (code i)) (F y) =
      F (M.incl.onVertex PUnit.unit ((R.retr i).onVertex PUnit.unit y)))
    {ν : Cardinal.{u}} {hν : ν ∈ P.eligible} {X' Yu : P.scheme.Object ν hν}
    (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Yu))
    (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem M.hμ M.X))
    (h : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu) (P.scheme.asSystem M.hμ M.Y))
    (hsq : SystemArrow.comp inclu h = SystemArrow.comp toA M.incl)
    {L₀ : FirstOrder.Language.{u, u}} [L₀.Structure ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier]
    [L₀.Structure (P.E.obj Jplus).carrier]
    (mY : ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier ↪[L₀] (P.E.obj Jplus).carrier)
    (hmY : ∀ y, mY y = F (h.onVertex PUnit.unit y))
    (ret : L₀.Functions 2) (hret : ∀ a b, Structure.funMap ret ![a, b] = G a b)
    (hmeet : ∀ (x' : ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier)
      (z : ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier),
      F (h.onVertex PUnit.unit x') = F (M.incl.onVertex PUnit.unit z) →
        ∃ y, x' = inclu.onVertex PUnit.unit y)
    {idx : Type u} (d : idx → Occurrence K oneVertexShape (P.scheme.asSystem hν Yu)) :
    ν ≤ #{i : R.index // ∀ s, ∃ y, toA.onVertex (d s).1 y =
      (R.retr i).onVertex (d s).1 (h.onVertex (d s).1 (d s).2)} := by
  have hcomm : ∀ x, h.onVertex PUnit.unit (inclu.onVertex PUnit.unit x) =
      M.incl.onVertex PUnit.unit (toA.onVertex PUnit.unit x) := fun x =>
    congrArg (fun φ : SystemArrow K oneVertexShape _ _ => φ.onVertex PUnit.unit x) hsq
  have hFX : Function.Injective
      (fun x => F (M.incl.onVertex PUnit.unit (toA.onVertex PUnit.unit x))) :=
    hFi.comp (toA.onVertex PUnit.unit).injective
  have H := infra_83_retained_of_match_ret P eX hsurj emb F hF R code hcode G heval
    (toA.onVertex PUnit.unit) (h.onVertex PUnit.unit) (inclu.onVertex PUnit.unit) hcomm
    mY hmY ret hret hmeet hFX hFi
  have hcard : #((P.scheme.asSystem hν X').obj PUnit.unit).carrier = ν := X'.card
  rw [hcard] at H
  exact infra_83_tuple_count_of_piece_count P toA h R.retr d H
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **The mark clause of one bounded-list match (proved).** If the piece arrow `h` reads the
template mark positions `m k` as the sample's mark values (`F (h (m k)) = F (markY M k)`, as
matches carry the mark constants, `infra_83_hull_emb_const`), then with the position
identification `τ` of the sample mark, `h` carries the mark part to `M.b ∘ τ`: the clause
`h.mapOcc (d (inl a)) = N.b (τ a)` of `infra_83_marked_of_piece_arrows`. -/
theorem infra_83_mark_clause (P : SingleModelData K)
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {M : MarkedPair K oneVertexShape P.scheme Pr}
    {ν : Cardinal.{u}} {hν : ν ∈ P.eligible} {Yu : P.scheme.Object ν hν} {Jp : Type u}
    [LinearOrder Jp] [Nonempty Jp]
    (F : ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier → (P.E.obj Jp).carrier)
    (hFi : Function.Injective F)
    (h : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu) (P.scheme.asSystem M.hμ M.Y))
    (m : Fin Pr.n → ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier)
    (hm : ∀ k, F (h.onVertex PUnit.unit (m k)) = F (markY M k)) :
    ∃ τ : ULift.{u} (Fin Pr.n) ≃ M.bIdx, ∀ a : ULift.{u} (Fin Pr.n),
      h.mapOcc ⟨PUnit.unit, m a.down⟩ = M.b (τ a) := by
  refine ⟨Equiv.ulift.trans ((Pr.arity M.hμ M.X).symm.trans M.realEq.symm), fun a => ?_⟩
  apply Sigma.ext
  · exact Subsingleton.elim _ _
  · exact heq_of_eq (hFi (hm a.down))
end


section
variable {K : AbstractElementaryClass.{u}}
open FirstOrder.Language

set_option maxHeartbeats 3200000 in
/-- **One bounded-list match from template-side piece data (proved assembly).** In ret-sample data
(strong bijective `eX : F(J) → X`, strong `F : Y → F(Jp)` with `F ∘ incl ∘ eX = F(emb)`, a Cor 6.16
family `R` with bijective codes and evaluation `G`), suppose the template piece `X' ≤ Y_u` comes
with: a strong `ψ : X' → F(J₀)` and `e₀ : J₀ ↪o J`; a strong `gY : Y_u → F(Jp)` inside `F[M.Y]`
agreeing on `X'` with `F(emb) ∘ F(e₀) ∘ ψ`; an `L₀`-embedding reading `gY` with `ret` read as `G`;
the sort intersection on the piece (`gY x' = F(incl z) → x' ∈ X'`); and mark positions `m` read as
the sample marks. Then there are `toA`, `h` and `τ` with the square, the mark clause and the count
clause of `infra_83_marked_of_piece_arrows` for every tuple `d` whose mark part is `m`. -/
theorem infra_83_one_match_of_piece (P : SingleModelData K)
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {M : MarkedPair K oneVertexShape P.scheme Pr}
    {J Jp J0 : Type u} [LinearOrder J] [Nonempty J] [LinearOrder Jp] [Nonempty Jp]
    [LinearOrder J0] [Nonempty J0] (emb : J ↪o Jp)
    (eX : Language.Embedding K.τ (P.E.obj J).carrier
      ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
    (F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
      (P.E.obj Jp).carrier)
    (hsurj : Function.Surjective eX) (hsX : K.Strong eX) (hsF : K.Strong F)
    (hF : ∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x)
    (R : ApproximateRetraction K oneVertexShape P.scheme M.hμ M.X M.Y M.incl)
    (code : R.index → (P.E.obj J).carrier) (hcode : Function.Bijective code)
    (G : (P.E.obj Jp).carrier → (P.E.obj Jp).carrier → (P.E.obj Jp).carrier)
    (heval : ∀ i y, G (P.E.map emb (code i)) (F y) =
      F (M.incl.onVertex PUnit.unit ((R.retr i).onVertex PUnit.unit y)))
    {ν : Cardinal.{u}} {hν : ν ∈ P.eligible} {X' Yu : P.scheme.Object ν hν}
    (ψ : Language.Embedding K.τ ((P.scheme.asSystem hν X').obj PUnit.unit).carrier
      (P.E.obj J0).carrier) (hψ : K.Strong ψ) (e0 : J0 ↪o J)
    (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Yu))
    (gY : Language.Embedding K.τ ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier
      (P.E.obj Jp).carrier) (hgY : K.Strong gY)
    (hr : ∀ x, gY x ∈ Set.range F)
    (hX : ∀ x, gY (inclu.onVertex PUnit.unit x) = P.E.map emb (P.E.map e0 (ψ x)))
    {L₀ : FirstOrder.Language.{u, u}} [L₀.Structure ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier]
    [L₀.Structure (P.E.obj Jp).carrier]
    (mY : ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier ↪[L₀] (P.E.obj Jp).carrier)
    (hmY : ∀ y, mY y = gY y)
    (ret : L₀.Functions 2) (hret : ∀ a b, Structure.funMap ret ![a, b] = G a b)
    (hmeet : ∀ (x' : ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier)
      (z : ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier),
      gY x' = F (M.incl.onVertex PUnit.unit z) → ∃ y, x' = inclu.onVertex PUnit.unit y)
    (m : Fin Pr.n → ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier)
    (hm : ∀ k, gY (m k) = F (markY M k)) :
    ∃ (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hν X')
        (P.scheme.asSystem M.hμ M.X))
      (h : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu)
        (P.scheme.asSystem M.hμ M.Y))
      (τ : ULift.{u} (Fin Pr.n) ≃ M.bIdx),
      SystemArrow.comp inclu h = SystemArrow.comp toA M.incl ∧
      (∀ a : ULift.{u} (Fin Pr.n), h.mapOcc ⟨PUnit.unit, m a.down⟩ = M.b (τ a)) ∧
      ∀ {idx : Type u} (d : idx → Occurrence K oneVertexShape (P.scheme.asSystem hν Yu)),
        ν ≤ #{i : R.index // ∀ s, ∃ y, toA.onVertex (d s).1 y =
          (R.retr i).onVertex (d s).1 (h.onVertex (d s).1 (d s).2)} := by
  obtain ⟨toA, h, hsq, hh⟩ :=
    infra_83_piece_match_arrows P emb eX F hsX hsF hF ψ hψ e0 inclu gY hgY hr hX
  obtain ⟨τ, hτ⟩ := infra_83_mark_clause P F F.injective h m (fun k => by rw [hh, hm])
  have hFi : Function.Injective (fun z => F (M.incl.onVertex PUnit.unit z)) :=
    F.injective.comp (M.incl.onVertex PUnit.unit).injective
  refine ⟨toA, h, τ, hsq, hτ, fun d => ?_⟩
  exact infra_83_piece_count P eX hsurj emb F hF hFi R code hcode G heval inclu toA h hsq mY
    (fun y => by rw [hmY, hh]) ret hret (fun x' z hxz => hmeet x' z (by rw [← hh]; exact hxz)) d
end


section
variable {K : AbstractElementaryClass.{u}}
open FirstOrder.Language

set_option maxHeartbeats 3200000 in
/-- **One bounded-list match into an admitted ret-sample (proved assembly).** Every ret-admitted
sample `N` (`RetSampleLike`, verified on the real samples) supplies a marked pair `M` with
`ℵ₀ ≤ M.μ`, orders `J ↪o Jp`, the strong identifications `eX`, `F`, a Cor 6.16 family `R`, and the
`ret` evaluation `G a b = g (ret (g⁻¹ a) (g⁻¹ b))` read in `F(Jp)`, such that any template-side
piece data over it (as in `infra_83_one_match_of_piece`, with `ret` of the template read as `G`)
yield `toA`, `h`, `τ` with the square, mark and count clauses. -/
theorem infra_83_one_match_of_retSample (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {N : Type u}
    [(LS83.pairLangM3 P.E Pr.n).Structure N] (hN : RetSampleLike P Pr N) :
    ∃ (M : MarkedPair K oneVertexShape P.scheme Pr) (J Jp : Type u) (_ : LinearOrder J)
      (_ : Nonempty J) (_ : LinearOrder Jp) (_ : Nonempty Jp) (emb : J ↪o Jp)
      (F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
        (P.E.obj Jp).carrier)
      (R : ApproximateRetraction K oneVertexShape P.scheme M.hμ M.X M.Y M.incl)
      (G : (P.E.obj Jp).carrier → (P.E.obj Jp).carrier → (P.E.obj Jp).carrier),
      ℵ₀ ≤ M.μ ∧
      ∀ {J0 : Type u} [LinearOrder J0] [Nonempty J0]
        {ν : Cardinal.{u}} {hν : ν ∈ P.eligible} {X' Yu : P.scheme.Object ν hν}
        (ψ : Language.Embedding K.τ ((P.scheme.asSystem hν X').obj PUnit.unit).carrier
          (P.E.obj J0).carrier) (_ : K.Strong ψ) (e0 : J0 ↪o J)
        (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Yu))
        (gY : Language.Embedding K.τ ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier
          (P.E.obj Jp).carrier) (_ : K.Strong gY)
        (_ : ∀ x, gY x ∈ Set.range F)
        (_ : ∀ x, gY (inclu.onVertex PUnit.unit x) = P.E.map emb (P.E.map e0 (ψ x)))
        {L₀ : FirstOrder.Language.{u, u}}
        [L₀.Structure ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier]
        [L₀.Structure (P.E.obj Jp).carrier]
        (mY : ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier ↪[L₀] (P.E.obj Jp).carrier)
        (_ : ∀ y, mY y = gY y)
        (ret : L₀.Functions 2) (_ : ∀ a b, Structure.funMap ret ![a, b] = G a b)
        (_ : ∀ (x' : ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier)
          (z : ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier),
          gY x' = F (M.incl.onVertex PUnit.unit z) → ∃ y, x' = inclu.onVertex PUnit.unit y)
        (m : Fin Pr.n → ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier)
        (_ : ∀ k, gY (m k) = F (markY M k)),
        ∃ (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hν X')
            (P.scheme.asSystem M.hμ M.X))
          (h : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu)
            (P.scheme.asSystem M.hμ M.Y))
          (τ : ULift.{u} (Fin Pr.n) ≃ M.bIdx),
          SystemArrow.comp inclu h = SystemArrow.comp toA M.incl ∧
          (∀ a : ULift.{u} (Fin Pr.n), h.mapOcc ⟨PUnit.unit, m a.down⟩ = M.b (τ a)) ∧
          ∀ {idx : Type u} (d : idx → Occurrence K oneVertexShape (P.scheme.asSystem hν Yu)),
            ν ≤ #{i : R.index // ∀ s, ∃ y, toA.onVertex (d s).1 y =
              (R.retr i).onVertex (d s).1 (h.onVertex (d s).1 (d s).2)} := by
  obtain ⟨M, J, Jp, i1, i2, i3, i4, emb, g, eX, F, R, code, hsurj, -, hsX, hsF, hF, hcode, hμ,
    -, -, -, hev, -⟩ := hN
  refine ⟨M, J, Jp, i1, i2, i3, i4, emb, F, R,
    fun a b => g (Structure.funMap (retM3 P.E Pr.n) ![g.symm a, g.symm b]), hμ, ?_⟩
  intro J0 _ _ ν hν X' Yu ψ hψ e0 inclu gY hgY hr hX L₀ _ _ mY hmY ret hret hmeet m hm
  exact infra_83_one_match_of_piece P emb eX F hsurj hsX hsF hF R code hcode _ hev ψ hψ e0
    inclu gY hgY hr hX mY hmY ret hret hmeet m hm
end


section
variable {K : AbstractElementaryClass.{u}}
open FirstOrder.Language

set_option maxHeartbeats 6400000 in
/-- **Marked from template-side piece data (proved reduction).** As
`infra_83_marked_of_piece_arrows` (with `bIdx = Fin n`), the per-`c` input now being template-side
piece data into ret-sample data (`infra_83_one_match_of_piece`): a marked pair `N` at a closed level
`≥ ν` with strong `eX`, `F`, a Cor 6.16 family with bijective codes and evaluation `G`; a piece
`X' ≤ Y_u ≤ Y'` holding a preimage `d` of `(b, c)` whose mark part is at positions `m`; a strong
`ψ : X' → F(J₀)`, `e₀ : J₀ ↪o J`; a strong `gY : Y_u → F(Jp)` inside `F[N.Y]` agreeing on `X'`; an
`L₀`-reading of `gY` with `ret` read as `G`; the sort intersection; and `gY ∘ m = F ∘ markY`. -/
theorem infra_83_marked_of_piece_data (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {ν : Cardinal.{u}}
    (hνC : ν ∈ infra_615_closed P) (hνT : ν ∈ infra_78_closedTail P)
    {X' Y' : P.scheme.Object ν hνC.1}
    (incl' : SystemArrow K oneVertexShape (P.scheme.asSystem hνC.1 X')
      (P.scheme.asSystem hνC.1 Y'))
    (b : ULift.{u} (Fin Pr.n) → Occurrence K oneVertexShape (P.scheme.asSystem hνC.1 Y'))
    (hmatch : ∀ (cIdx : Type u) (c : cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hνC.1 Y')),
      #cIdx < ν →
      ∃ (N : MarkedPair K oneVertexShape P.scheme Pr) (hlC : N.μ ∈ infra_615_closed P)
        (_ : N.μ ∈ infra_78_closedTail P) (_ : ν ≤ N.μ)
        (J Jp J0 : Type u) (_ : LinearOrder J) (_ : Nonempty J) (_ : LinearOrder Jp)
        (_ : Nonempty Jp) (_ : LinearOrder J0) (_ : Nonempty J0) (emb : J ↪o Jp)
        (eX : Language.Embedding K.τ (P.E.obj J).carrier
          ((P.scheme.asSystem N.hμ N.X).obj PUnit.unit).carrier)
        (F : Language.Embedding K.τ ((P.scheme.asSystem N.hμ N.Y).obj PUnit.unit).carrier
          (P.E.obj Jp).carrier)
        (R : ApproximateRetraction K oneVertexShape P.scheme N.hμ N.X N.Y N.incl)
        (code : R.index → (P.E.obj J).carrier)
        (G : (P.E.obj Jp).carrier → (P.E.obj Jp).carrier → (P.E.obj Jp).carrier)
        (Yu : P.scheme.Object ν hνC.1)
        (ψ : Language.Embedding K.τ ((P.scheme.asSystem hνC.1 X').obj PUnit.unit).carrier
          (P.E.obj J0).carrier) (e0 : J0 ↪o J)
        (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hνC.1 X')
          (P.scheme.asSystem hνC.1 Yu))
        (j : SystemArrow K oneVertexShape (P.scheme.asSystem hνC.1 Yu)
          (P.scheme.asSystem hνC.1 Y'))
        (gY : Language.Embedding K.τ ((P.scheme.asSystem hνC.1 Yu).obj PUnit.unit).carrier
          (P.E.obj Jp).carrier)
        (L₀ : FirstOrder.Language.{u, u})
        (_ : L₀.Structure ((P.scheme.asSystem hνC.1 Yu).obj PUnit.unit).carrier)
        (_ : L₀.Structure (P.E.obj Jp).carrier)
        (mY : ((P.scheme.asSystem hνC.1 Yu).obj PUnit.unit).carrier ↪[L₀] (P.E.obj Jp).carrier)
        (ret : L₀.Functions 2)
        (m : Fin Pr.n → ((P.scheme.asSystem hνC.1 Yu).obj PUnit.unit).carrier)
        (d : ULift.{u} (Fin Pr.n) ⊕ cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hνC.1 Yu)),
        Function.Surjective eX ∧ K.Strong eX ∧ K.Strong F ∧
        (∀ x, F (N.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x) ∧
        Function.Bijective code ∧
        (∀ i y, G (P.E.map emb (code i)) (F y) =
          F (N.incl.onVertex PUnit.unit ((R.retr i).onVertex PUnit.unit y))) ∧
        K.Strong ψ ∧ K.Strong gY ∧ (∀ x, gY x ∈ Set.range F) ∧
        (∀ x, gY (inclu.onVertex PUnit.unit x) = P.E.map emb (P.E.map e0 (ψ x))) ∧
        (∀ y, mY y = gY y) ∧ (∀ a b, Structure.funMap ret ![a, b] = G a b) ∧
        (∀ (x' : ((P.scheme.asSystem hνC.1 Yu).obj PUnit.unit).carrier)
          (z : ((P.scheme.asSystem N.hμ N.X).obj PUnit.unit).carrier),
          gY x' = F (N.incl.onVertex PUnit.unit z) → ∃ y, x' = inclu.onVertex PUnit.unit y) ∧
        (∀ k, gY (m k) = F (markY N k)) ∧
        SystemArrow.comp inclu j = incl' ∧
        (∀ s, j.mapOcc (d s) = seqJoint b c s) ∧
        (∀ a, d (Sum.inl a) = ⟨PUnit.unit, m a.down⟩)) :
    (∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hνC.1 X').idx,
      SameGaloisType (asTuple incl' trivial b) (Pr.assign hνC.1 X') realEq (Equiv.refl _)) ∧
    AllDominated incl' trivial (ULift.{u} (Fin Pr.n)) b := by
  refine infra_83_marked_of_piece_arrows P Pr hνC hνT incl' b (fun cIdx c hc => ?_)
  obtain ⟨N, hlC, hlT, hνl, J, Jp, J0, i1, i2, i3, i4, i5, i6, emb, eX, F, R, code, G, Yu, ψ, e0,
    inclu, j, gY, L₀, s1, s2, mY, ret, m, d, hsurj, hsX, hsF, hF, hcode, hev, hψ, hgY, hr, hX,
    hmY, hret, hmeet, hm, hj, hjd, hdm⟩ := hmatch cIdx c hc
  obtain ⟨toA, h, τ, hsq, hτ, hcount⟩ := infra_83_one_match_of_piece P emb eX F hsurj hsX hsF hF
    R code hcode G hev ψ hψ e0 inclu gY hgY hr hX mY hmY ret hret hmeet m hm
  refine ⟨N, hlC, hlT, hνl, toA, R, τ, Yu, inclu, j, h, d, hj, hsq, hjd, fun a => ?_, hcount d⟩
  rw [hdm]
  exact hτ a
end


section
variable {K : AbstractElementaryClass.{u}}
open FirstOrder.Language

set_option maxHeartbeats 6400000 in
/-- **Lemma 8.3 (P.scheme) reduced to template-side piece data (proved reduction).** As
`infra_83_full_single_of_piece_arrows`, with the per-`(I, c)` input being the template-side piece
data of `infra_83_marked_of_piece_data` (piece `X_I ≤ Y_u ≤ Y_I` holding a preimage of
`(mk_I, c)`, strong `ψ : X_I → F(J₀)` and `gY : Y_u → F(Jp)` into ret-sample data, the `L₀`-reading
with `ret`, the sort intersection, and the mark reading). -/
theorem infra_83_full_single_of_piece_data (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))),
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P)
          (cIdx : Type u)
          (c : cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hI.2.1 (Y I hI.2.1))),
          #cIdx < #I →
      ∃ (N : MarkedPair K oneVertexShape P.scheme Pr) (hlC : N.μ ∈ infra_615_closed P)
        (_ : N.μ ∈ infra_78_closedTail P) (_ : #I ≤ N.μ)
        (J Jp J0 : Type u) (_ : LinearOrder J) (_ : Nonempty J) (_ : LinearOrder Jp)
        (_ : Nonempty Jp) (_ : LinearOrder J0) (_ : Nonempty J0) (emb : J ↪o Jp)
        (eX : Language.Embedding K.τ (P.E.obj J).carrier
          ((P.scheme.asSystem N.hμ N.X).obj PUnit.unit).carrier)
        (F : Language.Embedding K.τ ((P.scheme.asSystem N.hμ N.Y).obj PUnit.unit).carrier
          (P.E.obj Jp).carrier)
        (R : ApproximateRetraction K oneVertexShape P.scheme N.hμ N.X N.Y N.incl)
        (code : R.index → (P.E.obj J).carrier)
        (G : (P.E.obj Jp).carrier → (P.E.obj Jp).carrier → (P.E.obj Jp).carrier)
        (Yu : P.scheme.Object #I hI.2.1)
        (ψ : Language.Embedding K.τ ((P.scheme.asSystem hI.2.1 (X I hI.2.1)).obj PUnit.unit).carrier
          (P.E.obj J0).carrier) (e0 : J0 ↪o J)
        (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 (X I hI.2.1))
          (P.scheme.asSystem hI.2.1 Yu))
        (j : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 Yu)
          (P.scheme.asSystem hI.2.1 (Y I hI.2.1)))
        (gY : Language.Embedding K.τ ((P.scheme.asSystem hI.2.1 Yu).obj PUnit.unit).carrier
          (P.E.obj Jp).carrier)
        (L₀ : FirstOrder.Language.{u, u})
        (_ : L₀.Structure ((P.scheme.asSystem hI.2.1 Yu).obj PUnit.unit).carrier)
        (_ : L₀.Structure (P.E.obj Jp).carrier)
        (mY : ((P.scheme.asSystem hI.2.1 Yu).obj PUnit.unit).carrier ↪[L₀] (P.E.obj Jp).carrier)
        (ret : L₀.Functions 2)
        (m : Fin Pr.n → ((P.scheme.asSystem hI.2.1 Yu).obj PUnit.unit).carrier)
        (d : ULift.{u} (Fin Pr.n) ⊕ cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hI.2.1 Yu)),
        Function.Surjective eX ∧ K.Strong eX ∧ K.Strong F ∧
        (∀ x, F (N.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x) ∧
        Function.Bijective code ∧
        (∀ i y, G (P.E.map emb (code i)) (F y) =
          F (N.incl.onVertex PUnit.unit ((R.retr i).onVertex PUnit.unit y))) ∧
        K.Strong ψ ∧ K.Strong gY ∧ (∀ x, gY x ∈ Set.range F) ∧
        (∀ x, gY (inclu.onVertex PUnit.unit x) = P.E.map emb (P.E.map e0 (ψ x))) ∧
        (∀ y, mY y = gY y) ∧ (∀ a b, Structure.funMap ret ![a, b] = G a b) ∧
        (∀ (x' : ((P.scheme.asSystem hI.2.1 Yu).obj PUnit.unit).carrier)
          (z : ((P.scheme.asSystem N.hμ N.X).obj PUnit.unit).carrier),
          gY x' = F (N.incl.onVertex PUnit.unit z) → ∃ y, x' = inclu.onVertex PUnit.unit y) ∧
        (∀ k, gY (m k) = F (markY N k)) ∧
        SystemArrow.comp inclu j = incl I hI.2.1 ∧
        (∀ s, j.mapOcc (d s) = seqJoint (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down) c s) ∧
        (∀ a, d (Sum.inl a) = ⟨PUnit.unit, m a.down⟩)) →
      Lemma83Conclusion P.scheme Pr := by
  obtain ⟨X, Y, incl, mk, H⟩ := infra_83_full_single_of_piece_arrows P Pr
  refine ⟨X, Y, incl, mk, fun hS => H fun I _ _ _ hI cIdx c hc => ?_⟩
  obtain ⟨N, hlC, hlT, hνl, J, Jp, J0, i1, i2, i3, i4, i5, i6, emb, eX, F, R, code, G, Yu, ψ, e0,
    inclu, j, gY, L₀, s1, s2, mY, ret, m, d, hsurj, hsX, hsF, hF, hcode, hev, hψ, hgY, hr, hX,
    hmY, hret, hmeet, hm, hj, hjd, hdm⟩ := hS I hI cIdx c hc
  obtain ⟨toA, h, τ, hsq, hτ, hcount⟩ := infra_83_one_match_of_piece P emb eX F hsurj hsX hsF hF
    R code hcode G hev ψ hψ e0 inclu gY hgY hr hX mY hmY ret hret hmeet m hm
  refine ⟨N, hlC, hlT, hνl, toA, R, τ, Yu, inclu, j, h, d, hj, hsq, hjd, fun a => ?_, ?_⟩
  · rw [hdm]
    exact hτ a
  · exact hcount d
end


section
variable {K : AbstractElementaryClass.{u}}
open FirstOrder.Language

/-- **Sort intersection on the piece from the `X`-sort reading (proved).** Paper (Lemma 8.3:
"`X_H` is the `X`-sort part of the hull"): if the image of the piece `gY[Y_u]` meets the `X`-copy
`F(emb)[F(J)]` only inside `gY[X']`, then the sort intersection clause of
`infra_83_marked_of_piece_data` holds: `gY x' = F(incl z)` forces `x' ∈ X'` (`gY` injective; every
`F(incl z)` lies in the `X`-copy since `eX` is onto). -/
theorem infra_83_piece_meet (P : SingleModelData K)
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {M : MarkedPair K oneVertexShape P.scheme Pr}
    {J Jp : Type u} [LinearOrder J] [Nonempty J] [LinearOrder Jp] [Nonempty Jp] (emb : J ↪o Jp)
    (eX : (P.E.obj J).carrier → ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
    (hsurj : Function.Surjective eX)
    (F : ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier → (P.E.obj Jp).carrier)
    (hF : ∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x)
    {ν : Cardinal.{u}} {hν : ν ∈ P.eligible} {X' Yu : P.scheme.Object ν hν}
    (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Yu))
    (gY : ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier → (P.E.obj Jp).carrier)
    (hgi : Function.Injective gY)
    (hXH : ∀ x', gY x' ∈ Set.range (P.E.map emb) → ∃ y, gY x' = gY (inclu.onVertex PUnit.unit y)) :
    ∀ (x' : ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier)
      (z : ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier),
      gY x' = F (M.incl.onVertex PUnit.unit z) → ∃ y, x' = inclu.onVertex PUnit.unit y := by
  intro x' z hxz
  obtain ⟨v, rfl⟩ := hsurj z
  obtain ⟨y, hy⟩ := hXH x' ⟨v, by rw [hxz, hF]⟩
  exact ⟨y, hgi hy⟩
end


section
open FirstOrder.Language

/-- **The `L₀`-reading of a piece by transport along the sample identification (proved).** If a
piece `A` embeds into a sample `N` in the pair language (`mN : A ↪[L] N`, e.g. from the hull
matches `infra_83_piece_matches_bounded_along`) and `g : N ≃ F(Jp)` is the sample's identification,
then `F(Jp)` carries the induced `L`-structure, `g ∘ mN` is an `L`-embedding into it, and a binary
symbol `r` is read there as `g (r (g⁻¹ a) (g⁻¹ b))`: the `mY`/`ret` clauses of
`infra_83_marked_of_piece_data`, with `G` the evaluation of `infra_83_one_match_of_retSample`. -/
theorem infra_83_L0_reading_transport {L : FirstOrder.Language.{u, u}} {A N B : Type u}
    [L.Structure A] [L.Structure N] (g : N ≃ B) (mN : A ↪[L] N) (r : L.Functions 2) :
    ∃ (_ : L.Structure B) (mY : A ↪[L] B), (∀ y, mY y = g (mN y)) ∧
      ∀ a b, Structure.funMap r ![a, b] = g (Structure.funMap r ![g.symm a, g.symm b]) := by
  letI : L.Structure B := g.inducedStructure
  refine ⟨g.inducedStructure, (g.inducedStructureEquiv.toEmbedding).comp mN, fun y => rfl,
    fun a b => ?_⟩
  show g (Structure.funMap r (g.symm ∘ ![a, b])) = _
  congr 2
  funext i
  fin_cases i <;> rfl
end


section
open FirstOrder.Language

/-- **The mark reading of a piece from mark constants (proved).** Paper ("matches carry the mark
constants", `infra_83_hull_emb_const`): if the template mark positions are the interpretations of
constants `cst k` in the piece `A`, the piece embeds into the sample `N` by an `L`-embedding `mN`,
the sample reads `cst k` (through `g`) as `F(markY M k)`, and `gY = g ∘ mN`, then
`gY (m k) = F(markY M k)`: the mark clause of `infra_83_marked_of_piece_data`. -/
theorem infra_83_piece_mark_reading {L : FirstOrder.Language.{u, u}} {A N B : Type u}
    [L.Structure A] [L.Structure N] {n : ℕ} (cst : Fin n → L.Constants) (g : N ≃ B)
    (mN : A ↪[L] N) (gY : A → B) (hgY : ∀ y, gY y = g (mN y))
    (m : Fin n → A) (hm : ∀ k, m k = (cst k : A)) (FmarkY : Fin n → B)
    (hN : ∀ k, g (cst k : N) = FmarkY k) :
    ∀ k, gY (m k) = FmarkY k := by
  intro k
  rw [hgY, hm, HomClass.map_constants, hN]
end


section
open FirstOrder.Language

/-- **The `τ`-embedding `gY` of a piece from its pair-language match (proved).** If the piece `A`
carries an `L`-structure whose reduct along `φ : L' →ᴸ L` is its own `L'`-structure, the sample
identification `g : N ≃ B` carries the `φ`-reduct of `N` to the `L'`-structure of `B` (as
`YSampleLike` records for `τ`), and `mN : A ↪[L] N`, then `g ∘ mN` is an `L'`-embedding: the
`τ`-embedding `gY` of the piece data, read from the hull match. -/
theorem infra_83_tau_embedding_of_reading {L L' : FirstOrder.Language.{u, u}} {A N B : Type u}
    [L.Structure A] [L.Structure N] [L'.Structure A] [L'.Structure B] (φ : L' →ᴸ L)
    (hAf : ∀ {k} (f : L'.Functions k) (x : Fin k → A),
      Structure.funMap f x = Structure.funMap (φ.onFunction f) x)
    (hAr : ∀ {k} (r : L'.Relations k) (x : Fin k → A),
      Structure.RelMap r x ↔ Structure.RelMap (φ.onRelation r) x)
    (g : N ≃ B)
    (hgf : ∀ {k} (f : L'.Functions k) (x : Fin k → N),
      g (Structure.funMap (φ.onFunction f) x) = Structure.funMap f (g ∘ x))
    (hgr : ∀ {k} (r : L'.Relations k) (x : Fin k → N),
      Structure.RelMap (φ.onRelation r) x ↔ Structure.RelMap r (g ∘ x))
    (mN : A ↪[L] N) :
    ∃ gY : A ↪[L'] B, ∀ y, gY y = g (mN y) := by
  let gY : A ↪[L'] B :=
    { toFun := fun y => g (mN y)
      inj' := fun a b hab => mN.injective (g.injective hab)
      map_fun' := fun {k} f x => by
        show g (mN (Structure.funMap f x)) = Structure.funMap f (fun i => g (mN (x i)))
        rw [hAf, mN.map_fun, hgf]
        rfl
      map_rel' := fun {k} r x => by
        show Structure.RelMap r (fun i => g (mN (x i))) ↔ Structure.RelMap r x
        rw [hAr, ← mN.map_rel (φ.onRelation r) x, hgr]
        rfl }
  exact ⟨gY, fun y => rfl⟩
end


section
open FirstOrder.Language

/-- **The image of a hull piece stays in a closed set (proved).** If every element of the piece
`A` is a term in generators `v`, `mN : A ↪[L] N`, and `T ⊆ N` is closed under the `L`-functions and
contains the images of the generators, then `mN[A] ⊆ T`. With `T` the `Y`-copy (closed under the
`Y`-language, `YSampleLike`) this gives the range clause `gY x ∈ F[M.Y]` of the piece data. -/
theorem infra_83_hull_image_closed {L : FirstOrder.Language.{u, u}} {A N : Type u}
    [L.Structure A] [L.Structure N] (mN : A ↪[L] N) {ι : Type*} (v : ι → A)
    (hgen : ∀ a, ∃ t : L.Term ι, t.realize v = a) (T : Set N) (hv : ∀ i, mN (v i) ∈ T)
    (hT : ∀ {k} (f : L.Functions k) (x : Fin k → N), (∀ i, x i ∈ T) →
      Structure.funMap f x ∈ T) :
    ∀ a, mN a ∈ T := by
  intro a
  obtain ⟨t, rfl⟩ := hgen a
  induction t with
  | var i => exact hv i
  | func f ts ih =>
    simp only [Term.realize]
    rw [mN.map_fun]
    exact hT f _ fun i => ih i
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Strongness of `gY` from a `Y_H = F(Z_H)` identification (proved).** Paper (Lemma 8.3:
`Y_H ≅ F(Z_H)`, matched by `F` of an order map): if the piece carrier is identified with `F(Z₀)`
by a strong `ψY` and `gY = F(e_Z) ∘ ψY` for an order embedding `e_Z : Z₀ ↪o Jp`, then `gY` is
strong (`map_strong` and `strong_trans`): the clause `K.Strong gY` of the piece data. -/
theorem infra_83_gY_strong_of_FZ (E : OrderPresentation K) {A : Model K.τ}
    {Z0 Jp : Type u} [LinearOrder Z0] [Nonempty Z0] [LinearOrder Jp] [Nonempty Jp]
    (ψY : Language.Embedding K.τ A.carrier (E.obj Z0).carrier) (hψY : K.Strong ψY) (eZ : Z0 ↪o Jp)
    (gY : Language.Embedding K.τ A.carrier (E.obj Jp).carrier)
    (hgY : ∀ y, gY y = E.map eZ (ψY y)) :
    K.Strong gY := by
  have : gY = (E.map eZ).comp ψY := by
    ext y
    exact hgY y
  rw [this]
  exact K.strong_trans ψY (E.map eZ) hψY (E.map_strong eZ)
end


section

/-- **The `X`-sort reading of a piece from its chart (proved).** Paper (Lemma 8.3: "`X_H = F(J_H)`",
`infra_83_XH_sort_sample`): if the image `gY[Y_u]` meets the `X`-copy `W` exactly in `F` of its own
`X`-chart (`gY[Y_u] ∩ W = C`) and that chart copy `C` lies in `gY[X']`, then every point of
`gY[Y_u]` in `W` is the image of a point of `X'`: the hypothesis `hXH` of `infra_83_piece_meet`. -/
theorem infra_83_piece_XH_of_chart {Yc Xc B : Type u} (gY : Yc → B) (inclu : Xc → Yc)
    (W C : Set B) (hS : Set.range gY ∩ W = C) (hsub : C ⊆ Set.range (gY ∘ inclu)) :
    ∀ x', gY x' ∈ W → ∃ y, gY x' = gY (inclu y) := by
  intro x' hx
  have : gY x' ∈ C := hS ▸ ⟨⟨x', rfl⟩, hx⟩
  obtain ⟨y, hy⟩ := hsub this
  exact ⟨y, hy.symm⟩
end


section
variable {K : AbstractElementaryClass.{u}}
open FirstOrder.Language

set_option maxHeartbeats 3200000 in
/-- **Piece clauses from one pair-language match of the piece (proved assembly).** Let the
template piece `X' ≤ Y_u` carry an `L`-structure whose `φ`-reduct is its `τ`-structure, and let
`mN : Y_u ↪[L] N` match it into a sample with identification `g : N ≃ F(Jp)` respecting the
`τ`-reduct. If `g ∘ mN = F(e_Z) ∘ ψY` for a strong `ψY : Y_u → F(Z₀)`, the piece is a term hull in
generators whose images lie in the `g`-preimage of `F[M.Y]` (closed under `L`), and `g ∘ mN` meets
the `X`-copy exactly in a chart copy lying in `g(mN[X'])`, then the piece data clauses hold: a strong
`τ`-embedding `gY = g ∘ mN` inside `F[M.Y]` with the sort intersection, and an `L`-reading of `gY`
with `r` read as `g (r (g⁻¹ a) (g⁻¹ b))`. -/
theorem infra_83_piece_clauses_of_match (P : SingleModelData K)
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {M : MarkedPair K oneVertexShape P.scheme Pr}
    {J Jp Z0 : Type u} [LinearOrder J] [Nonempty J] [LinearOrder Jp] [Nonempty Jp]
    [LinearOrder Z0] [Nonempty Z0] (emb : J ↪o Jp)
    (eX : (P.E.obj J).carrier → ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
    (hsurj : Function.Surjective eX)
    (F : ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier → (P.E.obj Jp).carrier)
    (hF : ∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x)
    {ν : Cardinal.{u}} {hν : ν ∈ P.eligible} {X' Yu : P.scheme.Object ν hν}
    (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Yu))
    {L : FirstOrder.Language.{u, u}} {N : Type u}
    [L.Structure ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier] [L.Structure N]
    (φ : K.τ →ᴸ L)
    (hAf : ∀ {k} (f : K.τ.Functions k) (x : Fin k → ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier),
      Structure.funMap f x = Structure.funMap (φ.onFunction f) x)
    (hAr : ∀ {k} (r : K.τ.Relations k) (x : Fin k → ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier),
      Structure.RelMap r x ↔ Structure.RelMap (φ.onRelation r) x)
    (g : N ≃ (P.E.obj Jp).carrier)
    (hgf : ∀ {k} (f : K.τ.Functions k) (x : Fin k → N),
      g (Structure.funMap (φ.onFunction f) x) = Structure.funMap f (g ∘ x))
    (hgr : ∀ {k} (r : K.τ.Relations k) (x : Fin k → N),
      Structure.RelMap (φ.onRelation r) x ↔ Structure.RelMap r (g ∘ x))
    (mN : ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier ↪[L] N)
    (ψY : Language.Embedding K.τ ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier
      (P.E.obj Z0).carrier) (hψY : K.Strong ψY) (eZ : Z0 ↪o Jp)
    (hZ : ∀ y, g (mN y) = P.E.map eZ (ψY y))
    {ι : Type*} (v : ι → ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier)
    (hgen : ∀ a, ∃ t : L.Term ι, t.realize v = a)
    (hv : ∀ i, g (mN (v i)) ∈ Set.range F)
    (hT : ∀ {k} (f : L.Functions k) (x : Fin k → N), (∀ i, g (x i) ∈ Set.range F) →
      g (Structure.funMap f x) ∈ Set.range F)
    (C : Set (P.E.obj Jp).carrier)
    (hS : Set.range (fun y => g (mN y)) ∩ Set.range (P.E.map emb) = C)
    (hsub : C ⊆ Set.range (fun x => g (mN (inclu.onVertex PUnit.unit x))))
    (r : L.Functions 2) :
    ∃ gY : Language.Embedding K.τ ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier
        (P.E.obj Jp).carrier,
      (∀ y, gY y = g (mN y)) ∧ K.Strong gY ∧ (∀ x, gY x ∈ Set.range F) ∧
      (∀ (x' : ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier)
        (z : ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier),
        gY x' = F (M.incl.onVertex PUnit.unit z) → ∃ y, x' = inclu.onVertex PUnit.unit y) ∧
      ∃ (_ : L.Structure (P.E.obj Jp).carrier)
        (mY : ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier ↪[L] (P.E.obj Jp).carrier),
        (∀ y, mY y = gY y) ∧
        ∀ a b, Structure.funMap r ![a, b] = g (Structure.funMap r ![g.symm a, g.symm b]) := by
  obtain ⟨gY, hgY⟩ := infra_83_tau_embedding_of_reading φ hAf hAr g hgf hgr mN
  have hs : K.Strong gY := infra_83_gY_strong_of_FZ P.E ψY hψY eZ gY (fun y => by rw [hgY, hZ])
  have hr : ∀ x, gY x ∈ Set.range F := by
    intro x
    rw [hgY]
    exact infra_83_hull_image_closed mN v hgen {w | g w ∈ Set.range F} hv
      (fun f x hx => hT f x hx) x
  have hXH := infra_83_piece_XH_of_chart gY (inclu.onVertex PUnit.unit) (Set.range (P.E.map emb)) C
    (by
      have : (gY : _ → _) = fun y => g (mN y) := funext hgY
      rw [this]; exact hS)
    (by
      intro w hw
      obtain ⟨x, hx⟩ := hsub hw
      exact ⟨x, by simp only [Function.comp_apply, hgY]; exact hx⟩)
  have hmeet := infra_83_piece_meet P emb eX hsurj F hF inclu gY gY.injective hXH
  obtain ⟨sB, mY, hmY, hret⟩ := infra_83_L0_reading_transport g mN r
  exact ⟨gY, hgY, hs, hr, hmeet, sB, mY, fun y => by rw [hmY, hgY], hret⟩
end


section
open FirstOrder.Language

/-- **Transport of a pair-language expansion along a `τ`-isomorphism (proved).** If `A₀` carries an
`L`-structure whose reduct along `φ : L' →ᴸ L` is its `L'`-structure (as the template's limit
values do: their `τ`-structure is the reduct of the pair language), and `e : A₀ ≃[L'] A`, then the
`L`-structure induced on `A` by `e` has `φ`-reduct equal to the `L'`-structure of `A`: the
hypotheses `hAf`, `hAr` of `infra_83_piece_clauses_of_match` for the scheme value `A`. -/
theorem infra_83_expansion_transport {L L' : FirstOrder.Language.{u, u}} {A₀ A : Type u}
    [L.Structure A₀] [L'.Structure A₀] [L'.Structure A] (φ : L' →ᴸ L)
    (hAf : ∀ {k} (f : L'.Functions k) (x : Fin k → A₀),
      Structure.funMap f x = Structure.funMap (φ.onFunction f) x)
    (hAr : ∀ {k} (r : L'.Relations k) (x : Fin k → A₀),
      Structure.RelMap r x ↔ Structure.RelMap (φ.onRelation r) x)
    (e : A₀ ≃[L'] A) :
    letI : L.Structure A := e.toEquiv.inducedStructure
    (∀ {k} (f : L'.Functions k) (x : Fin k → A),
      Structure.funMap f x = Structure.funMap (φ.onFunction f) x) ∧
    (∀ {k} (r : L'.Relations k) (x : Fin k → A),
      Structure.RelMap r x ↔ Structure.RelMap (φ.onRelation r) x) := by
  letI : L.Structure A := e.toEquiv.inducedStructure
  refine ⟨fun {k} f x => ?_, fun {k} r x => ?_⟩
  · show Structure.funMap f x = e.toEquiv (Structure.funMap (φ.onFunction f) (e.toEquiv.symm ∘ x))
    rw [← hAf, show e.toEquiv (Structure.funMap f (e.toEquiv.symm ∘ x)) =
      e (Structure.funMap f (e.symm ∘ x)) from rfl, e.map_fun]
    congr 1
    funext i
    exact (e.apply_symm_apply (x i)).symm
  · show Structure.RelMap r x ↔ Structure.RelMap (φ.onRelation r) (e.toEquiv.symm ∘ x)
    rw [← hAr, show (e.toEquiv.symm ∘ x) = (e.symm ∘ x) from rfl, ← e.map_rel]
    have : (e ∘ (e.symm ∘ x)) = x := funext fun i => e.apply_symm_apply (x i)
    rw [this]
end


section
variable {K : AbstractElementaryClass.{u}}
open FirstOrder.Language

set_option maxHeartbeats 1600000 in
/-- **A template piece between `X'` and `Y'` holding a small set (proved).** Paper (Lemma 8.3: the
hull `Y_H` of `X_H` and the list): for a scheme arrow `incl' : X' → Y'` at level `ν` and at most `ν`
points `s` of `Y'`, there is a scheme object `Y_u` at level `ν` with arrows `inclu : X' → Y_u`,
`j : Y_u → Y'`, `inclu ; j = incl'`, whose image under `j` contains every `s i` (Löwenheim–Skolem at
the exact cardinality `ν`, `exists_downward`; strongness of `inclu` by coherence). -/
theorem infra_83_piece_object (P : SingleModelData K) {ν : Cardinal.{u}} {hν : ν ∈ P.eligible}
    {X' Y' : P.scheme.Object ν hν}
    (incl' : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Y'))
    {ι : Type u} (s : ι → ((P.scheme.asSystem hν Y').obj PUnit.unit).carrier) (hι : #ι ≤ ν) :
    ∃ (Yu : P.scheme.Object ν hν)
      (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Yu))
      (j : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu) (P.scheme.asSystem hν Y')),
      SystemArrow.comp inclu j = incl' ∧ ∀ i, ∃ y, j.onVertex PUnit.unit y = s i := by
  classical
  let occ : ((P.scheme.asSystem hν X').obj PUnit.unit).carrier ⊕ ι →
      ((P.scheme.asSystem hν Y').obj PUnit.unit).carrier :=
    Sum.elim (incl'.onVertex PUnit.unit) s
  have hcX : #((P.scheme.asSystem hν X').obj PUnit.unit).carrier = ν := X'.card
  have hcard : #(((P.scheme.asSystem hν X').obj PUnit.unit).carrier ⊕ ι) ≤ ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, hcX]
    exact Cardinal.add_le_of_le (P.aleph0_le hν) le_rfl hι
  obtain ⟨Yu, f, hf, hcov⟩ := SingleModelData.exists_downward hν hν Y' occ le_rfl hcard
  choose h0 hh0' using fun x => hcov (Sum.inl x)
  let gY := incl'.onVertex PUnit.unit
  have hh0 : ∀ x, f (h0 x) = gY x := hh0'
  have hgY : K.Strong gY := incl'.onVertex_strong PUnit.unit
  let hE : Language.Embedding K.τ ((P.scheme.asSystem hν X').obj PUnit.unit).carrier
      Yu.model.carrier :=
    { toFun := h0
      inj' := fun a b hab => gY.injective (by
        rw [← hh0 a, ← hh0 b, hab])
      map_fun' := fun {n} g x => f.injective (by
        rw [hh0, f.map_fun]
        show gY (Structure.funMap g x) = _
        rw [gY.map_fun]
        congr 1
        funext i
        exact (hh0 (x i)).symm)
      map_rel' := fun {n} r x => by
        rw [← f.map_rel]
        have : (f ∘ (h0 ∘ x)) = gY ∘ x := funext fun i => hh0 (x i)
        rw [this]
        exact gY.map_rel r x }
  have hcomp : f.comp hE = gY := by
    ext x
    exact hh0 x
  have hsh : K.Strong hE := K.coherence hE gY f hgY hf hcomp
  refine ⟨Yu, ⟨fun _ => hE, fun _ => hsh, fun h => h.elim⟩,
    ⟨fun _ => f, fun _ => hf, fun h => h.elim⟩, ?_, fun i => hcov (Sum.inr i)⟩
  apply SystemArrow.ext
  intro v
  cases v
  ext x
  exact hh0 x
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **A template piece holding a preimage of a small tuple (proved).** For `incl' : X' → Y'` at
level `ν` and a tuple `w` of at most `ν` occurrences of `Y'` (e.g. `seqJoint b c` for the mark `b`
and a bounded `c`), there are a piece `X' ≤ Y_u ≤ Y'` (`inclu ; j = incl'`) and a tuple `d` of
`Y_u` with `j(d) = w`: the piece and preimage clauses of `infra_83_marked_of_piece_data`
(`infra_83_piece_object`). -/
theorem infra_83_piece_with_tuple (P : SingleModelData K) {ν : Cardinal.{u}} {hν : ν ∈ P.eligible}
    {X' Y' : P.scheme.Object ν hν}
    (incl' : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Y'))
    {idx : Type u} (w : idx → Occurrence K oneVertexShape (P.scheme.asSystem hν Y'))
    (hidx : #idx ≤ ν) :
    ∃ (Yu : P.scheme.Object ν hν)
      (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Yu))
      (j : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu) (P.scheme.asSystem hν Y'))
      (d : idx → Occurrence K oneVertexShape (P.scheme.asSystem hν Yu)),
      SystemArrow.comp inclu j = incl' ∧ ∀ i, j.mapOcc (d i) = w i := by
  obtain ⟨Yu, inclu, j, hj, hcov⟩ :=
    infra_83_piece_object P incl' (fun i => (w i).2) hidx
  choose y hy using hcov
  refine ⟨Yu, inclu, j, fun i => ⟨PUnit.unit, y i⟩, hj, fun i => ?_⟩
  apply Sigma.ext
  · exact Subsingleton.elim _ _
  · exact heq_of_eq (hy i)
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Mark positions of a piece tuple (proved).** Every tuple `d` of a one-vertex piece indexed by
`Fin n ⊕ cIdx` has its mark part at positions `m k := (d (inl k)).2`, i.e.
`d (inl a) = ⟨*, m a⟩`: the clause `hdm` of `infra_83_marked_of_piece_data`. -/
theorem infra_83_mark_positions (P : SingleModelData K) {ν : Cardinal.{u}} {hν : ν ∈ P.eligible}
    {Yu : P.scheme.Object ν hν} {n : ℕ} {cIdx : Type u}
    (d : ULift.{u} (Fin n) ⊕ cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hν Yu)) :
    ∃ m : Fin n → ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier,
      ∀ a : ULift.{u} (Fin n), d (Sum.inl a) = ⟨PUnit.unit, m a.down⟩ := by
  refine ⟨fun k => (d (Sum.inl ⟨k⟩)).2, fun a => ?_⟩
  apply Sigma.ext
  · exact Subsingleton.elim _ _
  · rfl
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **All-domination from per-list arrows into isolating pairs (proved).** Local form of
`infra_83_dominated_pull` for `infra_83_arity_removal`: if for every bounded `c` there is an arrow
`h_c : Y → Y'_c` (depending on `c`) such that `tp(h_c(b), h_c(c) / X)` is isolated relative to
`h_c(b)` in `Y'_c` over the pushed inclusion, then `Y` is all-dominated over `X + b`. -/
theorem infra_83_dominated_of_local_arrows (P : SingleModelData K) {μ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible} {X Y : P.scheme.Object μ hμ}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
    (hincl : P.scheme.permitted (X := X) (Y := Y) incl)
    {bIdx : Type u} (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y))
    (hb : #bIdx < μ)
    (hloc : ∀ (cIdx : Type u) (c : cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y)),
      #cIdx < μ →
      ∃ (Y' : P.scheme.Object μ hμ)
        (h : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y) (P.scheme.asSystem hμ Y')),
        IsRelativelyIsolated (uIdx := bIdx) (cIdx := cIdx)
          (asTuple (SystemArrow.comp incl h) trivial (fun s => h.mapOcc (seqJoint b c s)))
          (Equiv.refl _)) :
    AllDominated incl hincl bIdx b := by
  intro cIdx c hc
  have hcard : #(bIdx ⊕ cIdx) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (P.aleph0_lt hμ).le hb hc
  obtain ⟨Y', h, H⟩ := hloc cIdx c hc
  exact infra_83_relIso_pull P incl hincl h (seqJoint b c) (Equiv.refl _) hcard H
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **All-domination from isolation on pieces (proved).** Localizes Definition 7.4 to pieces: if for
every bounded `c` there is a piece `X ≤ Y_u ≤ Y` (`inclu ; j = incl`) holding a preimage `d` of
`(b, c)` such that `tp(d/X)` in `Y_u` is isolated relative to its `b`-part, then `Y` is
all-dominated over `X + b` (`infra_83_relIso_push` along `j`). With `infra_83_piece_with_tuple`
the pieces exist; the isolation on the piece is the remaining content of
`infra_83_arity_removal`. -/
theorem infra_83_dominated_of_piece_isolation (P : SingleModelData K) {μ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible} {X Y : P.scheme.Object μ hμ}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
    {bIdx : Type u} (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y))
    (hb : #bIdx < μ)
    (hloc : ∀ (cIdx : Type u) (c : cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y)),
      #cIdx < μ →
      ∃ (Yu : P.scheme.Object μ hμ)
        (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Yu))
        (j : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Yu) (P.scheme.asSystem hμ Y))
        (d : bIdx ⊕ cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Yu)),
        SystemArrow.comp inclu j = incl ∧ (∀ s, j.mapOcc (d s) = seqJoint b c s) ∧
        IsRelativelyIsolated (uIdx := bIdx) (cIdx := cIdx) (asTuple inclu trivial d)
          (Equiv.refl _)) :
    AllDominated incl trivial bIdx b := by
  intro cIdx c hc
  have hcard : #(bIdx ⊕ cIdx) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (P.aleph0_lt hμ).le hb hc
  obtain ⟨Yu, inclu, j, d, hj, hjd, H⟩ := hloc cIdx c hc
  have H' := infra_83_relIso_push P inclu trivial j d (Equiv.refl _) hcard H
  have hx : (fun s => j.mapOcc (d s)) = seqJoint b c := funext hjd
  rw [hx, hj] at H'
  exact H'
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Marked from pieces (proved).** `X ≤ Y` with mark `b` is marked (the mark realizes the
prescribed type and `Y` is all-dominated over `X + b`) once some piece `X ≤ Y₀ ≤ Y` holding a
preimage of `b` realizes the type there (`infra_83_realizes_push`), and every bounded `c` has a
piece holding a preimage of `(b, c)` with the relatively isolated type
(`infra_83_dominated_of_piece_isolation`). -/
theorem infra_83_marked_of_pieces (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {μ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible} {X Y : P.scheme.Object μ hμ}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
    {bIdx : Type u} (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y))
    (hb : #bIdx < μ) (realEq : bIdx ≃ (Pr.assign hμ X).idx)
    (Y0 : P.scheme.Object μ hμ)
    (incl0 : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y0))
    (j0 : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y0) (P.scheme.asSystem hμ Y))
    (b0 : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y0))
    (hj0 : SystemArrow.comp incl0 j0 = incl) (hb0 : ∀ i, j0.mapOcc (b0 i) = b i)
    (hr0 : SameGaloisType (asTuple incl0 trivial b0) (Pr.assign hμ X) realEq (Equiv.refl _))
    (hloc : ∀ (cIdx : Type u) (c : cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y)),
      #cIdx < μ →
      ∃ (Yu : P.scheme.Object μ hμ)
        (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Yu))
        (j : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Yu) (P.scheme.asSystem hμ Y))
        (d : bIdx ⊕ cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Yu)),
        SystemArrow.comp inclu j = incl ∧ (∀ s, j.mapOcc (d s) = seqJoint b c s) ∧
        IsRelativelyIsolated (uIdx := bIdx) (cIdx := cIdx) (asTuple inclu trivial d)
          (Equiv.refl _)) :
    SameGaloisType (asTuple incl trivial b) (Pr.assign hμ X) realEq (Equiv.refl _) ∧
      AllDominated incl trivial bIdx b := by
  refine ⟨?_, infra_83_dominated_of_piece_isolation P incl b hb hloc⟩
  have H := infra_83_realizes_push P Pr incl0 trivial j0 b0 realEq hr0
  have hx : (fun i => j0.mapOcc (b0 i)) = b := funext hb0
  rw [hx, hj0] at H
  exact H
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Piece, preimage and mark positions for one bounded list (proved).** For `incl' : X' → Y'` at
level `ν`, a mark `b` indexed by `Fin n` and a bounded `c` (`#cIdx < ν`), there are a piece
`X' ≤ Y_u ≤ Y'`, a preimage `d` of `(b, c)` in `Y_u` and mark positions `m` with
`d (inl a) = ⟨*, m a⟩`: the clauses `hj`, `hjd`, `hdm` of `infra_83_marked_of_piece_data`
(`infra_83_piece_with_tuple`, `infra_83_mark_positions`). -/
theorem infra_83_piece_for_list (P : SingleModelData K) {ν : Cardinal.{u}} {hν : ν ∈ P.eligible}
    {X' Y' : P.scheme.Object ν hν}
    (incl' : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Y'))
    {n : ℕ} (b : ULift.{u} (Fin n) → Occurrence K oneVertexShape (P.scheme.asSystem hν Y'))
    {cIdx : Type u} (c : cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hν Y'))
    (hc : #cIdx < ν) :
    ∃ (Yu : P.scheme.Object ν hν)
      (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Yu))
      (j : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu) (P.scheme.asSystem hν Y'))
      (m : Fin n → ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier)
      (d : ULift.{u} (Fin n) ⊕ cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hν Yu)),
      SystemArrow.comp inclu j = incl' ∧ (∀ s, j.mapOcc (d s) = seqJoint b c s) ∧
      ∀ a, d (Sum.inl a) = ⟨PUnit.unit, m a.down⟩ := by
  have hcard : #(ULift.{u} (Fin n) ⊕ cIdx) ≤ ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_le_of_le (P.aleph0_le hν)
      ((Cardinal.lt_aleph0_of_finite _).le.trans (P.aleph0_le hν)) hc.le
  obtain ⟨Yu, inclu, j, d, hj, hjd⟩ := infra_83_piece_with_tuple P incl' (seqJoint b c) hcard
  obtain ⟨m, hm⟩ := infra_83_mark_positions P d
  exact ⟨Yu, inclu, j, m, d, hj, hjd, hm⟩
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **The prescribed-type clause is local to pieces (proved).** For a piece `X ≤ Y₀ ≤ Y`
(`incl0 ; j0 = incl`) holding a preimage `b₀` of the mark `b`, the mark realizes the prescribed
type over `X` in `Y` iff `b₀` does in `Y₀` (`infra_83_realizes_push`, `infra_83_realizes_pull`). -/
theorem infra_83_realizes_piece_iff (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {μ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible} {X Y Y0 : P.scheme.Object μ hμ}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
    (incl0 : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y0))
    (j0 : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y0) (P.scheme.asSystem hμ Y))
    {bIdx : Type u} (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y))
    (b0 : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y0))
    (hj0 : SystemArrow.comp incl0 j0 = incl) (hb0 : ∀ i, j0.mapOcc (b0 i) = b i)
    (realEq : bIdx ≃ (Pr.assign hμ X).idx) :
    SameGaloisType (asTuple incl trivial b) (Pr.assign hμ X) realEq (Equiv.refl _) ↔
      SameGaloisType (asTuple incl0 trivial b0) (Pr.assign hμ X) realEq (Equiv.refl _) := by
  have hx : (fun i => j0.mapOcc (b0 i)) = b := funext hb0
  constructor
  · intro H
    have H' : SameGaloisType (asTuple (SystemArrow.comp incl0 j0) trivial
        (fun i => j0.mapOcc (b0 i))) (Pr.assign hμ X) realEq (Equiv.refl _) := by
      rw [hx, hj0]; exact H
    exact infra_83_realizes_pull P Pr incl0 trivial j0 b0 realEq H'
  · intro H
    have H' := infra_83_realizes_push P Pr incl0 trivial j0 b0 realEq H
    rw [hx, hj0] at H'
    exact H'
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Relative isolation is local to pieces (proved).** For a piece `X ≤ Y_u ≤ Y`
(`inclu ; j = incl`) holding a preimage `d` of `(b, c)`, `tp(b, c / X)` in `Y` is isolated relative
to `b` iff `tp(d / X)` in `Y_u` is (`infra_83_relIso_push`, `infra_83_relIso_pull`): the clause of
Definition 7.4 for one bounded `c` can be checked on any piece holding `(b, c)`. -/
theorem infra_83_relIso_piece_iff (P : SingleModelData K) {μ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible} {X Y Yu : P.scheme.Object μ hμ}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
    (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Yu))
    (j : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Yu) (P.scheme.asSystem hμ Y))
    {bIdx cIdx : Type u} (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y))
    (c : cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y))
    (d : bIdx ⊕ cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Yu))
    (hj : SystemArrow.comp inclu j = incl) (hjd : ∀ s, j.mapOcc (d s) = seqJoint b c s)
    (hcard : #(bIdx ⊕ cIdx) < μ) :
    IsRelativelyIsolated (uIdx := bIdx) (cIdx := cIdx) (asTuple incl trivial (seqJoint b c))
        (Equiv.refl _) ↔
      IsRelativelyIsolated (uIdx := bIdx) (cIdx := cIdx) (asTuple inclu trivial d)
        (Equiv.refl _) := by
  have hx : (fun s => j.mapOcc (d s)) = seqJoint b c := funext hjd
  constructor
  · intro H
    have H' : IsRelativelyIsolated (uIdx := bIdx) (cIdx := cIdx)
        (asTuple (SystemArrow.comp inclu j) trivial (fun s => j.mapOcc (d s))) (Equiv.refl _) := by
      rw [hx, hj]; exact H
    exact infra_83_relIso_pull P inclu trivial j d (Equiv.refl _) hcard H'
  · intro H
    have H' := infra_83_relIso_push P inclu trivial j d (Equiv.refl _) hcard H
    rw [hx, hj] at H'
    exact H'
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **All-domination checked on pieces (proved characterization).** `Y` is all-dominated over
`X + b` iff for every bounded `c` and every piece `X ≤ Y_u ≤ Y` holding a preimage `d` of `(b, c)`,
`tp(d/X)` in `Y_u` is isolated relative to its `b`-part (`infra_83_relIso_piece_iff`; such pieces
exist by `infra_83_piece_with_tuple`, so the condition is not vacuous). -/
theorem infra_83_dominated_iff_pieces (P : SingleModelData K) {μ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible} {X Y : P.scheme.Object μ hμ}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
    {bIdx : Type u} (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y))
    (hb : #bIdx < μ) :
    AllDominated incl trivial bIdx b ↔
      ∀ (cIdx : Type u) (c : cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y)),
        #cIdx < μ →
        ∀ (Yu : P.scheme.Object μ hμ)
          (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Yu))
          (j : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Yu) (P.scheme.asSystem hμ Y))
          (d : bIdx ⊕ cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Yu)),
          SystemArrow.comp inclu j = incl → (∀ s, j.mapOcc (d s) = seqJoint b c s) →
          IsRelativelyIsolated (uIdx := bIdx) (cIdx := cIdx) (asTuple inclu trivial d)
            (Equiv.refl _) := by
  constructor
  · intro hD cIdx c hc Yu inclu j d hj hjd
    have hcard : #(bIdx ⊕ cIdx) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (P.aleph0_lt hμ).le hb hc
    exact (infra_83_relIso_piece_iff P incl inclu j b c d hj hjd hcard).1 (hD cIdx c hc)
  · intro H
    refine infra_83_dominated_of_piece_isolation P incl b hb fun cIdx c hc => ?_
    have hcard : #(bIdx ⊕ cIdx) ≤ μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_le_of_le (P.aleph0_le hμ) (hb.le) hc.le
    obtain ⟨Yu, inclu, j, d, hj, hjd⟩ := infra_83_piece_with_tuple P incl (seqJoint b c) hcard
    exact ⟨Yu, inclu, j, d, hj, hjd, H cIdx c hc Yu inclu j d hj hjd⟩
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Marked pairs checked on one piece holding the mark (proved).** For any piece
`X ≤ Y₀ ≤ Y` holding a preimage `b₀` of the mark `b`, `(X ≤ Y, b)` is marked (realizes the
prescribed type, all-dominated over `X + b`) iff `b₀` realizes the type in `Y₀` and every bounded
`c` of `Y` has its `(b, c)` type isolated on every piece holding a preimage
(`infra_83_realizes_piece_iff`, `infra_83_dominated_iff_pieces`). -/
theorem infra_83_marked_iff_pieces (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {μ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible} {X Y Y0 : P.scheme.Object μ hμ}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
    (incl0 : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y0))
    (j0 : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y0) (P.scheme.asSystem hμ Y))
    {bIdx : Type u} (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y))
    (b0 : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y0))
    (hj0 : SystemArrow.comp incl0 j0 = incl) (hb0 : ∀ i, j0.mapOcc (b0 i) = b i)
    (hb : #bIdx < μ) (realEq : bIdx ≃ (Pr.assign hμ X).idx) :
    (SameGaloisType (asTuple incl trivial b) (Pr.assign hμ X) realEq (Equiv.refl _) ∧
      AllDominated incl trivial bIdx b) ↔
    (SameGaloisType (asTuple incl0 trivial b0) (Pr.assign hμ X) realEq (Equiv.refl _) ∧
      ∀ (cIdx : Type u) (c : cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y)),
        #cIdx < μ →
        ∀ (Yu : P.scheme.Object μ hμ)
          (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Yu))
          (j : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Yu) (P.scheme.asSystem hμ Y))
          (d : bIdx ⊕ cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Yu)),
          SystemArrow.comp inclu j = incl → (∀ s, j.mapOcc (d s) = seqJoint b c s) →
          IsRelativelyIsolated (uIdx := bIdx) (cIdx := cIdx) (asTuple inclu trivial d)
            (Equiv.refl _)) := by
  rw [infra_83_realizes_piece_iff P Pr incl incl0 j0 b b0 hj0 hb0 realEq,
    infra_83_dominated_iff_pieces P incl b hb]
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 3200000 in
/-- **Lemma 8.3 (P.scheme) reduced to realization plus isolation on pieces (proved reduction).**
For the constructed pair template, `Lemma83Conclusion` holds once, for every value on a well-order
`I` with `#I` in the closed tail, the mark realizes the prescribed type and every bounded `(mk_I, c)`
type is isolated on some piece `X_I ≤ Y_u ≤ Y_I` holding a preimage
(`infra_83_dominated_of_piece_isolation`). -/
theorem infra_83_full_single_of_pieces (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))),
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P),
          (∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hI.2.1 (X I hI.2.1)).idx,
            SameGaloisType (asTuple (incl I hI.2.1) trivial
              (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down))
              (Pr.assign hI.2.1 (X I hI.2.1)) realEq (Equiv.refl _)) ∧
          ∀ (cIdx : Type u)
            (c : cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hI.2.1 (Y I hI.2.1))),
            #cIdx < #I →
            ∃ (Yu : P.scheme.Object #I hI.2.1)
              (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 (X I hI.2.1))
                (P.scheme.asSystem hI.2.1 Yu))
              (j : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 Yu)
                (P.scheme.asSystem hI.2.1 (Y I hI.2.1)))
              (d : ULift.{u} (Fin Pr.n) ⊕ cIdx →
                Occurrence K oneVertexShape (P.scheme.asSystem hI.2.1 Yu)),
              SystemArrow.comp inclu j = incl I hI.2.1 ∧
              (∀ s, j.mapOcc (d s) =
                seqJoint (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down) c s) ∧
              IsRelativelyIsolated (uIdx := ULift.{u} (Fin Pr.n)) (cIdx := cIdx)
                (asTuple inclu trivial d) (Equiv.refl _)) →
      Lemma83Conclusion P.scheme Pr := by
  obtain ⟨F, X, Y, eX, eY, incl, mk, hincl, harr⟩ := infra_83_pair_template_clauses P Pr
  refine ⟨X, Y, incl, mk, fun hS => ?_⟩
  refine infra_83_conclusion_of_marked_values_idx P Pr F X Y eX eY incl mk hincl harr _
    (infra_83_closed_tail P) (fun I _ _ _ hI => ?_)
  obtain ⟨⟨realEq, hr⟩, hloc⟩ := hS I hI
  have hb : #(ULift.{u} (Fin Pr.n)) < #I :=
    (Cardinal.lt_aleph0_of_finite _).trans (P.aleph0_lt hI.2.1)
  exact ⟨ULift.{u} (Fin Pr.n), Equiv.refl _, realEq, hr,
    infra_83_dominated_of_piece_isolation P (incl I hI.2.1) _ hb hloc⟩
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **The sample's `F` is linked to its `Y`-copy (proved; class strengthened in cycle 216).** In a
ret-admitted sample, the copy `F[M.Y]` of the sample's `Y` (read through `g : N ≃ F(Jp)`) is closed
under the `Y`-language: the closure clause `hT` of `infra_83_piece_clauses_of_match` for the
`Y`-language reading. Verified on the real samples in `infra_83_pairMS3_coherent_colors`, where the
`Y`-copy `e₀ = F ∘ ι` has the same range as `F`. -/
theorem infra_83_retSample_Y_link (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {N : Type u}
    [(LS83.pairLangM3 P.E Pr.n).Structure N] (hN : RetSampleLike P Pr N) :
    ∃ (M : MarkedPair K oneVertexShape P.scheme Pr) (Jp : Type u) (_ : LinearOrder Jp)
      (_ : Nonempty Jp) (g : N ≃ (P.E.obj Jp).carrier)
      (F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
        (P.E.obj Jp).carrier),
      ∀ {k} (f : (LS83.pairLangM2 P.E Pr.n).Functions k) (x : Fin k → N),
        (∀ i, g (x i) ∈ Set.range F) → g (yFun P.E Pr.n f x) ∈ Set.range F := by
  obtain ⟨M, J, Jp, i1, i2, i3, i4, emb, g, eX, F, R, code, -, -, -, -, -, -, -, -, -, -, -,
    hY⟩ := hN
  exact ⟨M, Jp, i3, i4, g, F, fun f x hx => hY f x hx⟩
end


section
variable {K : AbstractElementaryClass.{u}}
open FirstOrder.Language

set_option maxHeartbeats 1600000 in
/-- **A piece `Y_u ≅ F(Z_u)` from a sub-order (proved).** Paper (Lemma 8.3: `Y_H ≅ F(Z_H)`): let
`Y'` be identified with `F(Z)` by a `τ`-isomorphism `φ` (as the template values are,
`infra_83_Y_hull_eq_FZ`), let `s_Z : Z₀ ↪o Z` with `|F(Z₀)| = ν`, and suppose `φ ∘ incl'` lands in
`F(s_Z)[F(Z₀)]`. Then there is a scheme piece `X' ≤ Y_u ≤ Y'` (`inclu ; j = incl'`) with a strong
identification `ψY : Y_u → F(Z₀)` (onto) such that `φ ∘ j = F(s_Z) ∘ ψY`: input (ii) of the
piece clauses. -/
theorem infra_83_piece_of_suborder (P : SingleModelData K) {ν : Cardinal.{u}}
    {hν : ν ∈ P.eligible} {X' Y' : P.scheme.Object ν hν}
    (incl' : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Y'))
    {Z Z0 : Type u} [LinearOrder Z] [Nonempty Z] [LinearOrder Z0] [Nonempty Z0]
    (φ : ((P.scheme.asSystem hν Y').obj PUnit.unit).carrier ≃[K.τ] (P.E.obj Z).carrier)
    (sZ : Z0 ↪o Z) (hc : Model.card (P.E.obj Z0) = ν)
    (hsub : ∀ x, φ (incl'.onVertex PUnit.unit x) ∈ Set.range (P.E.map sZ)) :
    ∃ (Yu : P.scheme.Object ν hν)
      (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Yu))
      (j : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu) (P.scheme.asSystem hν Y'))
      (ψY : Language.Embedding K.τ ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier
        (P.E.obj Z0).carrier),
      K.Strong ψY ∧ Function.Surjective ψY ∧ SystemArrow.comp inclu j = incl' ∧
      ∀ y, φ (j.onVertex PUnit.unit y) = P.E.map sZ (ψY y) := by
  classical
  let Yu : SMObject K ν := SMObject.ofModel (P.E.obj Z0) (P.hE Z0) hc
  let e := SMObject.ofModelEquiv (P.E.obj Z0) (P.hE Z0) hc
  let ψY : Language.Embedding K.τ Yu.model.carrier (P.E.obj Z0).carrier := e.symm.toEmbedding
  have hψ : K.Strong ψY := strong_of_equiv K e.symm Yu.mem
  let f : Language.Embedding K.τ Yu.model.carrier
      ((P.scheme.asSystem hν Y').obj PUnit.unit).carrier :=
    φ.symm.toEmbedding.comp ((P.E.map sZ).comp ψY)
  have hf : K.Strong f :=
    K.strong_trans _ _ (K.strong_trans _ _ hψ (P.E.map_strong sZ)) (strong_of_equiv K φ.symm (P.hE Z))
  have hfφ : ∀ y, φ (f y) = P.E.map sZ (ψY y) := fun y => φ.apply_symm_apply _
  have hcov : ∀ x, ∃ y, f y = incl'.onVertex PUnit.unit x := by
    intro x
    obtain ⟨z, hz⟩ := hsub x
    refine ⟨e z, φ.injective ?_⟩
    rw [hfφ]
    show P.E.map sZ (e.symm (e z)) = _
    rw [e.symm_apply_apply, hz]
  choose h0 hh0' using hcov
  let gY := incl'.onVertex PUnit.unit
  have hh0 : ∀ x, f (h0 x) = gY x := hh0'
  have hgY : K.Strong gY := incl'.onVertex_strong PUnit.unit
  let hE : Language.Embedding K.τ ((P.scheme.asSystem hν X').obj PUnit.unit).carrier
      Yu.model.carrier :=
    { toFun := h0
      inj' := fun a b hab => gY.injective (by rw [← hh0 a, ← hh0 b, hab])
      map_fun' := fun {n} g x => f.injective (by
        rw [hh0, f.map_fun]
        show gY (Structure.funMap g x) = _
        rw [gY.map_fun]
        congr 1
        funext i
        exact (hh0 (x i)).symm)
      map_rel' := fun {n} r x => by
        rw [← f.map_rel]
        have : (f ∘ (h0 ∘ x)) = gY ∘ x := funext fun i => hh0 (x i)
        rw [this]
        exact gY.map_rel r x }
  have hcomp : f.comp hE = gY := by
    ext x
    exact hh0 x
  have hsh : K.Strong hE := K.coherence hE gY f hgY hf hcomp
  refine ⟨Yu, ⟨fun _ => hE, fun _ => hsh, fun h => h.elim⟩,
    ⟨fun _ => f, fun _ => hf, fun h => h.elim⟩, ψY, hψ,
    fun z => ⟨e z, e.symm_apply_apply z⟩, ?_, hfφ⟩
  apply SystemArrow.ext
  intro v
  cases v
  ext x
  exact hh0 x
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **Arity removal reduced to constructive primeness (proved reduction).** Paper (Lemma 8.3,
via Prop 7.5 / Theorem 7.9): on the Theorem 7.9 tail, `Y` is all-dominated over `X + b` (finite
`b`) as soon as `Y` maps over `X` onto `b'` into every all-dominated `V` over `X + b'` with
`tp(b'/X) = tp(b/X)`: Theorem 7.9 supplies such a `V`, and all-domination pulls back along the
arrow (`infra_83_dominated_pull`). No arity bound on the tuples `c` is involved. -/
theorem infra_83_dominated_of_primeness (P : SingleModelData K) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (X Y : P.scheme.Object μ (Tail.mem hT hμ))
        (incl : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y))
        {bIdx : Type u} [Finite bIdx]
        (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y)),
        (∀ (V : P.scheme.Object μ (Tail.mem hT hμ))
          (inclV : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ V))
          (b' : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ V)),
          AllDominated inclV trivial bIdx b' →
          SameGaloisType (asTuple incl trivial b) (asTuple inclV trivial b')
            (Equiv.refl bIdx) (Equiv.refl bIdx) →
          ∃ h : SystemArrow K oneVertexShape (P.scheme.asSystem _ Y) (P.scheme.asSystem _ V),
            SystemArrow.comp incl h = inclV ∧ ∀ i, h.mapOcc (b i) = b' i) →
        AllDominated incl trivial bIdx b := by
  obtain ⟨T, hT, H79⟩ := theorem_7_9 P
  refine ⟨T, hT, fun μ hμ X Y incl bIdx _ b H => ?_⟩
  obtain ⟨⟨V, f, hf, b', hD, hS⟩, -⟩ :=
    (H79 μ hμ X (asTuple incl trivial b)).1 (inferInstanceAs (Finite bIdx))
  obtain ⟨h, hh, hb⟩ := H V f b' hD hS
  have hb' : b' = fun i => h.mapOcc (b i) := (funext hb).symm
  subst hb' hh
  exact infra_83_dominated_pull P incl trivial h b
    ((Cardinal.lt_aleph0_of_finite _).trans (P.aleph0_lt (Tail.mem hT hμ))) hD
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **Arity removal via constructive primeness at a closed level (proved reduction).** Level-wise
form of `infra_83_dominated_of_primeness` on the Lemma 8.3 tail
(`infra_78_closedTail P ∩ infra_615_closed P`), using the Theorem 7.9 existence clause at that
level (`infra_79_existence_at`). -/
theorem infra_83_dominated_of_primeness_at (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ infra_78_closedTail P ∩ infra_615_closed P) {X Y : P.scheme.Object μ hμ.1.1}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y))
    {bIdx : Type u} [Finite bIdx]
    (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y))
    (H : ∀ (V : P.scheme.Object μ hμ.1.1)
      (inclV : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ V))
      (b' : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ V)),
      AllDominated inclV trivial bIdx b' →
      SameGaloisType (asTuple incl trivial b) (asTuple inclV trivial b')
        (Equiv.refl bIdx) (Equiv.refl bIdx) →
      ∃ h : SystemArrow K oneVertexShape (P.scheme.asSystem _ Y) (P.scheme.asSystem _ V),
        SystemArrow.comp incl h = inclV ∧ ∀ i, h.mapOcc (b i) = b' i) :
    AllDominated incl trivial bIdx b := by
  obtain ⟨V, f, hf, b', hD, hS⟩ := infra_79_existence_at P
    ⟨infra_79_tail P, infra_79_retraction_pair P⟩ hμ X (asTuple incl trivial b)
    (inferInstanceAs (Finite bIdx))
  obtain ⟨h, hh, hb⟩ := H V f b' hD hS
  have hb' : b' = fun i => h.mapOcc (b i) := (funext hb).symm
  subst hb' hh
  exact infra_83_dominated_pull P incl trivial h b
    ((Cardinal.lt_aleph0_of_finite _).trans (P.aleph0_lt hμ.1.1)) hD
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 3200000 in
/-- **Lemma 8.3 (P.scheme) reduced to realization plus constructive primeness (proved
reduction).** `Lemma83Conclusion` holds for the constructed pair template once, at every
closed-tail well-order `I`, the template mark realizes the prescribed type and `Y_I` maps over
`X_I` (carrying the mark) into every all-dominated realization of the mark's type at level `#I`
(`infra_83_dominated_of_primeness_at`): no bound on the width of the dominated tuples. -/
theorem infra_83_full_single_of_primeness (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))),
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P),
          (∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hI.2.1 (X I hI.2.1)).idx,
            SameGaloisType (asTuple (incl I hI.2.1) trivial
              (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down))
              (Pr.assign hI.2.1 (X I hI.2.1)) realEq (Equiv.refl _)) ∧
          ∀ (V : P.scheme.Object #I hI.2.1)
            (inclV : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 (X I hI.2.1))
              (P.scheme.asSystem hI.2.1 V))
            (b' : ULift.{u} (Fin Pr.n) → Occurrence K oneVertexShape (P.scheme.asSystem hI.2.1 V)),
            AllDominated inclV trivial (ULift.{u} (Fin Pr.n)) b' →
            SameGaloisType (asTuple (incl I hI.2.1) trivial
                (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down))
              (asTuple inclV trivial b') (Equiv.refl _) (Equiv.refl _) →
            ∃ h : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 (Y I hI.2.1))
                (P.scheme.asSystem hI.2.1 V),
              SystemArrow.comp (incl I hI.2.1) h = inclV ∧
              ∀ a, h.mapOcc (mk I hI.2.1 a.down) = b' a) →
      Lemma83Conclusion P.scheme Pr := by
  obtain ⟨F, X, Y, eX, eY, incl, mk, hincl, harr⟩ := infra_83_pair_template_clauses P Pr
  refine ⟨X, Y, incl, mk, fun hS => ?_⟩
  refine infra_83_conclusion_of_marked_values_idx P Pr F X Y eX eY incl mk hincl harr _
    (infra_83_closed_tail P) (fun I _ _ _ hI => ?_)
  obtain ⟨⟨realEq, hr⟩, hprime⟩ := hS I hI
  exact ⟨ULift.{u} (Fin Pr.n), Equiv.refl _, realEq, hr,
    infra_83_dominated_of_primeness_at P hI (incl I hI.2.1) _ hprime⟩
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **A piece `Y_u ≅ F(Z_u)` on a support set holding given points (proved).** For `Y'`
identified with `F(Z)` by `φ`, a support set `S ⊆ Z` with `#S = ν` (a level), `φ ∘ incl'` landing in
`F(S)`, and points `w` of `Y'` whose `φ`-images lie in `F(S)` (their supports are in `S`), there is a
piece `X' ≤ Y_u ≤ Y'` with a strong onto `ψY : Y_u → F(S)`, `φ ∘ j = F(S ↪ Z) ∘ ψY`, holding every
`w i` (`infra_83_piece_of_suborder`, `card_obj_eq`). -/
theorem infra_83_piece_of_support (P : SingleModelData K) {ν : Cardinal.{u}}
    {hν : ν ∈ P.eligible} {X' Y' : P.scheme.Object ν hν}
    (incl' : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Y'))
    {Z : Type u} [LinearOrder Z] [Nonempty Z]
    (φ : ((P.scheme.asSystem hν Y').obj PUnit.unit).carrier ≃[K.τ] (P.E.obj Z).carrier)
    (S : Set Z) [Nonempty S] (hS : #S = ν)
    (hsub : ∀ x, φ (incl'.onVertex PUnit.unit x) ∈
      Set.range (P.E.map (OrderEmbedding.subtype (fun z => z ∈ S))))
    {ι : Type u} (w : ι → ((P.scheme.asSystem hν Y').obj PUnit.unit).carrier)
    (hw : ∀ i, φ (w i) ∈ Set.range (P.E.map (OrderEmbedding.subtype (fun z => z ∈ S)))) :
    ∃ (Yu : P.scheme.Object ν hν)
      (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Yu))
      (j : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu) (P.scheme.asSystem hν Y'))
      (ψY : Language.Embedding K.τ ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier
        (P.E.obj S).carrier),
      K.Strong ψY ∧ SystemArrow.comp inclu j = incl' ∧
      (∀ y, φ (j.onVertex PUnit.unit y) =
        P.E.map (OrderEmbedding.subtype (fun z => z ∈ S)) (ψY y)) ∧
      ∀ i, ∃ y, j.onVertex PUnit.unit y = w i := by
  obtain ⟨Yu, inclu, j, ψY, hψ, hsurj, hj, hφ⟩ := infra_83_piece_of_suborder P incl' φ
    (OrderEmbedding.subtype (fun z => z ∈ S)) (SingleModelData.card_obj_eq hν S hS) hsub
  refine ⟨Yu, inclu, j, ψY, hψ, hj, hφ, fun i => ?_⟩
  obtain ⟨z, hz⟩ := hw i
  obtain ⟨y, rfl⟩ := hsurj z
  exact ⟨y, φ.injective (by rw [hφ, hz])⟩
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Finite supports in `F(Z)` (proved).** Every element of an order presentation value `F(Z)`
has a finite support `s ⊆ Z`: it lies in `F(S)` (image under `F(S ↪ Z)`) for every nonempty
`S ⊇ s` (`realize_surjective`, `realize_map`). This supplies the support sets of
`infra_83_piece_of_support` for a bounded list (union of the supports of its entries and of
`J_I`'s image). -/
theorem infra_83_finite_support (E : OrderPresentation K) {Z : Type u} [LinearOrder Z]
    [Nonempty Z] (x : (E.obj Z).carrier) :
    ∃ s : Finset Z, ∀ (S : Set Z) [Nonempty S], (↑s : Set Z) ⊆ S →
      x ∈ Set.range (E.map (OrderEmbedding.subtype (fun z => z ∈ S))) := by
  classical
  obtain ⟨t, rfl⟩ := E.realize_surjective x
  refine ⟨Finset.univ.image t.pos, fun S _ hS => ?_⟩
  have hmem : ∀ a, t.pos a ∈ S := fun a =>
    hS (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  let t' : SupportTerm E.lab E.arity S :=
    ⟨t.label, fun a => ⟨t.pos a, hmem a⟩, fun a b hab => t.increasing hab⟩
  refine ⟨E.realize t', ?_⟩
  rw [E.realize_map]
  rfl
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **A support set of size `ν` for a base set and at most `ν` points (proved).** For `T ⊆ Z` with
`#T = ν ≥ ℵ₀` and at most `ν` elements `x i` of `F(Z)`, there is `S ⊇ T` with `#S = ν` and every
`x i ∈ F(S)`: the support set of `infra_83_piece_of_support` for `T` the support of `X_I` and `x`
the entries of `(mk_I, c)` (`infra_83_finite_support`). -/
theorem infra_83_support_set (E : OrderPresentation K) {Z : Type u} [LinearOrder Z]
    [Nonempty Z] {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (T : Set Z) (hT : #T = ν)
    {ι : Type u} (hι : #ι ≤ ν) (x : ι → (E.obj Z).carrier) :
    ∃ (S : Set Z) (_ : Nonempty S), T ⊆ S ∧ #S = ν ∧
      ∀ i, x i ∈ Set.range (E.map (OrderEmbedding.subtype (fun z => z ∈ S))) := by
  classical
  choose s hs using fun i => infra_83_finite_support E (x i)
  let S : Set Z := T ∪ ⋃ i, (↑(s i) : Set Z)
  have hTne : Nonempty T := by
    rw [← Cardinal.mk_ne_zero_iff, hT]
    exact (Cardinal.aleph0_pos.trans_le hν).ne'
  have hne : Nonempty S := ⟨⟨hTne.some.1, Or.inl hTne.some.2⟩⟩
  have hcard : #S = ν := by
    apply le_antisymm
    · have hU : #(⋃ i, (↑(s i) : Set Z)) ≤ ν :=
        calc #(⋃ i, (↑(s i) : Set Z)) ≤ #ι * ⨆ i, #(↑(s i) : Set Z) := Cardinal.mk_iUnion_le _
          _ ≤ ν * ν := mul_le_mul' hι
            (ciSup_le' fun i => (Cardinal.lt_aleph0_of_finite _).le.trans hν)
          _ = ν := Cardinal.mul_eq_self hν
      calc #S ≤ #T + #(⋃ i, (↑(s i) : Set Z)) := Cardinal.mk_union_le _ _
        _ ≤ ν + ν := add_le_add hT.le hU
        _ = ν := Cardinal.add_eq_self hν
    · rw [← hT]
      exact Cardinal.mk_le_mk_of_subset Set.subset_union_left
  refine ⟨S, hne, Set.subset_union_left, hcard, fun i => ?_⟩
  exact hs i S fun z hz => Or.inr (Set.mem_iUnion.mpr ⟨i, hz⟩)
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **An `F(Z_u)` piece for one bounded list (proved).** For `Y'` identified with `F(Z)` by `φ`,
a set `T ⊆ Z` with `#T = ν` such that `φ ∘ incl'` lands in `F(T)`, and a tuple `w` of at most `ν`
occurrences of `Y'` (e.g. `seqJoint b c`), there are `S ⊇ T` with `#S = ν`, a piece
`X' ≤ Y_u ≤ Y'` with a strong `ψY : Y_u → F(S)`, `φ ∘ j = F(S ↪ Z) ∘ ψY`, and a preimage `d` of
`w` in `Y_u`: inputs (ii) and the piece clauses for the paper's `Y_H ≅ F(Z_H)`. -/
theorem infra_83_FZ_piece_for_list (P : SingleModelData K) {ν : Cardinal.{u}}
    {hν : ν ∈ P.eligible} {X' Y' : P.scheme.Object ν hν}
    (incl' : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Y'))
    {Z : Type u} [LinearOrder Z] [Nonempty Z]
    (φ : ((P.scheme.asSystem hν Y').obj PUnit.unit).carrier ≃[K.τ] (P.E.obj Z).carrier)
    (T : Set Z) [Nonempty T] (hT : #T = ν)
    (hsub : ∀ x, φ (incl'.onVertex PUnit.unit x) ∈
      Set.range (P.E.map (OrderEmbedding.subtype (fun z => z ∈ T))))
    {idx : Type u} (w : idx → Occurrence K oneVertexShape (P.scheme.asSystem hν Y'))
    (hidx : #idx ≤ ν) :
    ∃ (S : Set Z) (_ : Nonempty S) (Yu : P.scheme.Object ν hν)
      (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Yu))
      (j : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu) (P.scheme.asSystem hν Y'))
      (ψY : Language.Embedding K.τ ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier
        (P.E.obj S).carrier)
      (d : idx → Occurrence K oneVertexShape (P.scheme.asSystem hν Yu)),
      T ⊆ S ∧ K.Strong ψY ∧ SystemArrow.comp inclu j = incl' ∧
      (∀ y, φ (j.onVertex PUnit.unit y) =
        P.E.map (OrderEmbedding.subtype (fun z => z ∈ S)) (ψY y)) ∧
      ∀ i, j.mapOcc (d i) = w i := by
  obtain ⟨S, hne, hTS, hS, hx⟩ := infra_83_support_set P.E (P.aleph0_le hν) T hT hidx
    (fun i => φ (w i).2)
  have hsubS : ∀ x, φ (incl'.onVertex PUnit.unit x) ∈
      Set.range (P.E.map (OrderEmbedding.subtype (fun z => z ∈ S))) := by
    intro x
    obtain ⟨y, hy⟩ := hsub x
    let ι : T ↪o S := ⟨⟨fun t => ⟨t.1, hTS t.2⟩, by
      intro a b h; apply Subtype.ext; exact congrArg (fun p : S => (p : Z)) h⟩,
      Iff.rfl⟩
    refine ⟨P.E.map ι y, ?_⟩
    rw [← hy]
    have : ι.trans (OrderEmbedding.subtype (fun z => z ∈ S)) =
        OrderEmbedding.subtype (fun z => z ∈ T) := by
      ext t; rfl
    rw [← this, P.E.map_comp]
    rfl
  obtain ⟨Yu, inclu, j, ψY, hψ, hj, hφ, hcov⟩ :=
    infra_83_piece_of_support P incl' φ S hS hsubS (fun i => (w i).2) hx
  choose y hy using hcov
  refine ⟨S, hne, Yu, inclu, j, ψY, fun i => ⟨PUnit.unit, y i⟩, hTS, hψ, hj, hφ, fun i => ?_⟩
  apply Sigma.ext
  · exact Subsingleton.elim _ _
  · exact heq_of_eq (hy i)
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **The `X`-chart of a matched piece lies in the image of `X'` (proved, from its points).**
If `gY ∘ inclu = F(emb) ∘ F(e₀) ∘ ψ` with `ψ : X' → F(J₀)` onto, and every `X`-chart point of a set
`T` (a `j ∈ J` with `skeleton(emb j) ∈ T`) lies in `e₀[J₀]`, then `F` of the chart of `T` lies in
`gY[X']`: input (iii), the hypothesis `hsub` of `infra_83_piece_XH_of_chart`, reduced to chart
points. -/
theorem infra_83_chart_sub_of_points (E : OrderPresentation K) {J Jp J0 : Type u}
    [LinearOrder J] [Nonempty J] [LinearOrder Jp] [Nonempty Jp] [LinearOrder J0] [Nonempty J0]
    (emb : J ↪o Jp) (e0 : J0 ↪o J) {Xc Yc : Type u} (inclu : Xc → Yc)
    (gY : Yc → (E.obj Jp).carrier) (ψ : Xc → (E.obj J0).carrier) (hψ : Function.Surjective ψ)
    (hX : ∀ x, gY (inclu x) = E.map emb (E.map e0 (ψ x)))
    (T : Set (E.obj Jp).carrier) [Nonempty (Lab83.chart emb T)]
    (hpts : ∀ j ∈ Lab83.chart emb T, j ∈ Set.range e0) :
    Set.range (E.map (Lab83.chartEmb emb T)) ⊆ Set.range (gY ∘ inclu) := by
  classical
  choose pre hpre using fun j : Lab83.chart emb T => hpts j.1 j.2
  let ι : Lab83.chart emb T ↪o J0 :=
    OrderEmbedding.ofStrictMono pre fun a b hab => by
      have : e0 (pre a) < e0 (pre b) := by rw [hpre, hpre]; exact hab
      exact e0.lt_iff_lt.mp this
  have hfac : Lab83.chartEmb emb T = (ι.trans e0).trans emb := by
    ext j
    show emb j.1 = emb (e0 (pre j))
    rw [hpre]
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := hψ (E.map ι y)
  refine ⟨x, ?_⟩
  show gY (inclu x) = _
  rw [hX, hx, hfac, E.map_comp, E.map_comp]
  rfl
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Sort intersection on a piece from the sample chart and its chart points (proved).** In
ret-sample data, if the piece image `T = gY[Y_u]` meets the `X`-copy exactly in `F` of its
`X`-chart (the sample's chart clause, `infra_83_XH_sort_sample`, applied to the closed set `T`),
`gY ∘ inclu = F(emb) ∘ F(e₀) ∘ ψ` with `ψ` onto, and every chart point of `T` lies in `e₀[J₀]`,
then the sort intersection clause of the piece data holds (`infra_83_chart_sub_of_points`,
`infra_83_piece_XH_of_chart`, `infra_83_piece_meet`). -/
theorem infra_83_piece_meet_of_chart (P : SingleModelData K)
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {M : MarkedPair K oneVertexShape P.scheme Pr}
    {J Jp J0 : Type u} [LinearOrder J] [Nonempty J] [LinearOrder Jp] [Nonempty Jp]
    [LinearOrder J0] [Nonempty J0] (emb : J ↪o Jp) (e0 : J0 ↪o J)
    (eX : (P.E.obj J).carrier → ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
    (hsurj : Function.Surjective eX)
    (F : ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier → (P.E.obj Jp).carrier)
    (hF : ∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x)
    {ν : Cardinal.{u}} {hν : ν ∈ P.eligible} {X' Yu : P.scheme.Object ν hν}
    (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Yu))
    (gY : ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier → (P.E.obj Jp).carrier)
    (hgi : Function.Injective gY)
    (ψ : ((P.scheme.asSystem hν X').obj PUnit.unit).carrier → (P.E.obj J0).carrier)
    (hψ : Function.Surjective ψ)
    (hX : ∀ x, gY (inclu.onVertex PUnit.unit x) = P.E.map emb (P.E.map e0 (ψ x)))
    [Nonempty (Lab83.chart emb (Set.range gY))]
    (hchart : Set.range gY ∩ Set.range (P.E.map emb) =
      Set.range (P.E.map (Lab83.chartEmb emb (Set.range gY))))
    (hpts : ∀ j ∈ Lab83.chart emb (Set.range gY), j ∈ Set.range e0) :
    ∀ (x' : ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier)
      (z : ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier),
      gY x' = F (M.incl.onVertex PUnit.unit z) → ∃ y, x' = inclu.onVertex PUnit.unit y :=
  infra_83_piece_meet P emb eX hsurj F hF inclu gY hgi
    (infra_83_piece_XH_of_chart gY (inclu.onVertex PUnit.unit) _ _ hchart
      (infra_83_chart_sub_of_points P.E emb e0 (inclu.onVertex PUnit.unit) gY ψ hψ hX _ hpts))
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **All-domination is constructive primeness (proved characterization).** On the Theorem 7.9
tail, for a finite mark `b`, `Y` is all-dominated over `X + b` iff `Y` maps over `X`, carrying `b`
to `b'`, into every all-dominated `V` over `X + b'` with `tp(b'/X) = tp(b/X)` (Theorem 7.9
primeness for `→`, existence + `infra_83_dominated_pull` for `←`). So
`infra_83_full_single_of_primeness` loses nothing: the remaining content of arity removal is
exactly this primeness of the template values. -/
theorem infra_83_dominated_iff_primeness (P : SingleModelData K) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (X Y : P.scheme.Object μ (Tail.mem hT hμ))
        (incl : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y))
        {bIdx : Type u} [Finite bIdx]
        (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y)),
        AllDominated incl trivial bIdx b ↔
        (∀ (V : P.scheme.Object μ (Tail.mem hT hμ))
          (inclV : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ V))
          (b' : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ V)),
          AllDominated inclV trivial bIdx b' →
          SameGaloisType (asTuple incl trivial b) (asTuple inclV trivial b')
            (Equiv.refl bIdx) (Equiv.refl bIdx) →
          ∃ h : SystemArrow K oneVertexShape (P.scheme.asSystem _ Y) (P.scheme.asSystem _ V),
            SystemArrow.comp incl h = inclV ∧ ∀ i, h.mapOcc (b i) = b' i) := by
  obtain ⟨T, hT, H79⟩ := theorem_7_9 P
  refine ⟨T, hT, fun μ hμ X Y incl bIdx _ b => ⟨fun hD V inclV b' _ hS => ?_, fun H => ?_⟩⟩
  · obtain ⟨-, hprime⟩ := (H79 μ hμ X (asTuple incl trivial b)).1 (inferInstanceAs (Finite bIdx))
    obtain ⟨h, -, hh, hb⟩ := hprime Y incl trivial b hD (SameGaloisType.refl _) μ
      (Tail.mem hT hμ) V inclV trivial b' le_rfl hS
    refine ⟨h, hh, fun i => ?_⟩
    apply Sigma.ext
    · exact Subsingleton.elim _ _
    · exact heq_of_eq (hb i)
  · obtain ⟨⟨V, f, hf, b', hD, hS⟩, -⟩ :=
      (H79 μ hμ X (asTuple incl trivial b)).1 (inferInstanceAs (Finite bIdx))
    obtain ⟨h, hh, hb⟩ := H V f b' hD hS
    have hb' : b' = fun i => h.mapOcc (b i) := (funext hb).symm
    subst hb' hh
    exact infra_83_dominated_pull P incl trivial h b
      ((Cardinal.lt_aleph0_of_finite _).trans (P.aleph0_lt (Tail.mem hT hμ))) hD
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **`full_single` reduced to realization + all-domination of the template mark.** Over the
pair-language templates `X, Y, incl, mk` of `infra_83_pair_template_clauses`, Lemma 8.3 follows
once, at every closed well-ordered level, the template mark realizes the prescription and is
all-dominated over `X_I`. (Equivalent to `infra_83_full_single_of_primeness` by
`infra_83_dominated_iff_primeness`.) -/
theorem infra_83_full_single_of_dominated (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))),
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P),
          (∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hI.2.1 (X I hI.2.1)).idx,
            SameGaloisType (asTuple (incl I hI.2.1) trivial
              (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down))
              (Pr.assign hI.2.1 (X I hI.2.1)) realEq (Equiv.refl _)) ∧
          AllDominated (incl I hI.2.1) trivial (ULift.{u} (Fin Pr.n))
            (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down)) →
      Lemma83Conclusion P.scheme Pr := by
  obtain ⟨F, X, Y, eX, eY, incl, mk, hincl, harr⟩ := infra_83_pair_template_clauses P Pr
  refine ⟨X, Y, incl, mk, fun hS => ?_⟩
  refine infra_83_conclusion_of_marked_values_idx P Pr F X Y eX eY incl mk hincl harr _
    (infra_83_closed_tail P) (fun I _ _ _ hI => ?_)
  obtain ⟨⟨realEq, hr⟩, hD⟩ := hS I hI
  exact ⟨ULift.{u} (Fin Pr.n), Equiv.refl _, realEq, hr, hD⟩
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **All-domination iff constructive primeness, at every closed level (proved).** Pointwise form
of `infra_83_dominated_iff_primeness` at the levels used by `infra_83_closed_tail`:
`→` by `infra_79_primeness_same_level`, `←` by `infra_83_dominated_of_primeness_at`. -/
theorem infra_83_dominated_iff_primeness_at (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ infra_78_closedTail P ∩ infra_615_closed P) {X Y : P.scheme.Object μ hμ.1.1}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y))
    {bIdx : Type u} [Finite bIdx]
    (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y)) :
    AllDominated incl trivial bIdx b ↔
    (∀ (V : P.scheme.Object μ hμ.1.1)
      (inclV : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ V))
      (b' : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ V)),
      AllDominated inclV trivial bIdx b' →
      SameGaloisType (asTuple incl trivial b) (asTuple inclV trivial b')
        (Equiv.refl bIdx) (Equiv.refl bIdx) →
      ∃ h : SystemArrow K oneVertexShape (P.scheme.asSystem _ Y) (P.scheme.asSystem _ V),
        SystemArrow.comp incl h = inclV ∧ ∀ i, h.mapOcc (b i) = b' i) := by
  refine ⟨fun hD V inclV b' _ hS => ?_, infra_83_dominated_of_primeness_at P hμ incl b⟩
  obtain ⟨h, -, hh, hb⟩ := infra_79_primeness_same_level hμ.1.1 X (asTuple incl trivial b)
    (inferInstanceAs (Finite bIdx)) Y incl trivial b hD (SameGaloisType.refl _) V inclV trivial b' hS
  refine ⟨h, hh, fun i => ?_⟩
  apply Sigma.ext
  · exact Subsingleton.elim _ _
  · exact heq_of_eq (hb i)
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **`full_single` from one arrow into an all-dominated target.** Weakening of the hypothesis of
`infra_83_full_single_of_dominated`: at each closed well-ordered level it suffices that the
template mark realizes the prescription and that `Y_I` maps over `X_I` into *some* object `V`
whose image of the mark is all-dominated over `X_I` (all-domination is pulled back by
`infra_83_dominated_pull`). This is the shape produced by Theorem 7.9 existence once a template
arrow into the realization is built. -/
theorem infra_83_full_single_of_dominated_target (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))),
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P),
          (∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hI.2.1 (X I hI.2.1)).idx,
            SameGaloisType (asTuple (incl I hI.2.1) trivial
              (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down))
              (Pr.assign hI.2.1 (X I hI.2.1)) realEq (Equiv.refl _)) ∧
          ∃ (V : P.scheme.Object #I hI.2.1)
            (h : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 (Y I hI.2.1))
              (P.scheme.asSystem hI.2.1 V)),
            AllDominated (SystemArrow.comp (incl I hI.2.1) h) trivial (ULift.{u} (Fin Pr.n))
              (fun a : ULift.{u} (Fin Pr.n) => h.mapOcc (mk I hI.2.1 a.down))) →
      Lemma83Conclusion P.scheme Pr := by
  obtain ⟨F, X, Y, eX, eY, incl, mk, hincl, harr⟩ := infra_83_pair_template_clauses P Pr
  refine ⟨X, Y, incl, mk, fun hS => ?_⟩
  refine infra_83_conclusion_of_marked_values_idx P Pr F X Y eX eY incl mk hincl harr _
    (infra_83_closed_tail P) (fun I _ _ _ hI => ?_)
  obtain ⟨⟨realEq, hr⟩, V, h, hD⟩ := hS I hI
  refine ⟨ULift.{u} (Fin Pr.n), Equiv.refl _, realEq, hr, ?_⟩
  exact infra_83_dominated_pull P (incl I hI.2.1) trivial h _
    ((Cardinal.lt_aleph0_of_finite _).trans (P.aleph0_lt hI.2.1)) hD
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **`full_single` from one arrow into an all-dominated realization.** Lemma 8.3 follows once, at
each closed well-ordered level, the template `Y_I` maps over `X_I` into some `V` in which the image
of the template mark both realizes the prescribed type and is all-dominated over `X_I`. Both
clauses are pulled back to the template (`infra_83_realizes_pull`, `infra_83_dominated_pull`).
Theorem 7.9 existence supplies such `V`; what remains is the template arrow `h`. -/
theorem infra_83_full_single_of_realization_target (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))),
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P),
          ∃ (V : P.scheme.Object #I hI.2.1)
            (h : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 (Y I hI.2.1))
              (P.scheme.asSystem hI.2.1 V))
            (realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hI.2.1 (X I hI.2.1)).idx),
            SameGaloisType (asTuple (SystemArrow.comp (incl I hI.2.1) h) trivial
                (fun a : ULift.{u} (Fin Pr.n) => h.mapOcc (mk I hI.2.1 a.down)))
              (Pr.assign hI.2.1 (X I hI.2.1)) realEq (Equiv.refl _) ∧
            AllDominated (SystemArrow.comp (incl I hI.2.1) h) trivial (ULift.{u} (Fin Pr.n))
              (fun a : ULift.{u} (Fin Pr.n) => h.mapOcc (mk I hI.2.1 a.down))) →
      Lemma83Conclusion P.scheme Pr := by
  obtain ⟨F, X, Y, eX, eY, incl, mk, hincl, harr⟩ := infra_83_pair_template_clauses P Pr
  refine ⟨X, Y, incl, mk, fun hS => ?_⟩
  refine infra_83_conclusion_of_marked_values_idx P Pr F X Y eX eY incl mk hincl harr _
    (infra_83_closed_tail P) (fun I _ _ _ hI => ?_)
  obtain ⟨V, h, realEq, hr, hD⟩ := hS I hI
  refine ⟨ULift.{u} (Fin Pr.n), Equiv.refl _, realEq,
    infra_83_realizes_pull P Pr (incl I hI.2.1) trivial h _ realEq hr, ?_⟩
  exact infra_83_dominated_pull P (incl I hI.2.1) trivial h _
    ((Cardinal.lt_aleph0_of_finite _).trans (P.aleph0_lt hI.2.1)) hD
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **All-domination is invariant under relabelling the mark (proved).** If `b` is all-dominated
over `X`, so is `b ∘ τ` for any bijection `τ` of index types (via
`infra_82_isolated_reindex_mark`). Needed to pass between the prescription's index type and the
template's `ULift (Fin n)` when feeding Theorem 7.9 existence into
`infra_83_full_single_of_realization_target`. -/
theorem infra_83_dominated_reindex {P : SingleModelData K} {μ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible} {X Y : P.scheme.Object μ hμ}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
    {α β : Type u} (τ : α ≃ β) (b : β → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y))
    (hD : AllDominated incl trivial β b) :
    AllDominated incl trivial α (fun a => b (τ a)) :=
  fun cIdx c hc => infra_82_isolated_reindex_mark incl τ b c (hD cIdx c hc)
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Realization under relabelling the mark (proved).** If `b'` realizes `p` with identity
index maps, then `b' ∘ e` realizes `p` through the bijection `e` itself. Companion of
`infra_83_dominated_reindex` for feeding Theorem 7.9 existence into
`infra_83_full_single_of_realization_target`. -/
theorem infra_83_realizes_reindex {P : SingleModelData K} {μ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible} {X V : P.scheme.Object μ hμ}
    (p : TupleOver K oneVertexShape P.scheme hμ X)
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ V))
    (b' : p.idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ V))
    (hS : SameGaloisType p (asTuple f trivial b') (Equiv.refl _) (Equiv.refl _))
    {α : Type u} (e : α ≃ p.idx) :
    SameGaloisType (asTuple f trivial (fun a => b' (e a))) p e (Equiv.refl _) := by
  rcases hS.symm with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, fun j => ?_⟩
  have h := hval j
  show (⟨(b' (e (e.symm j))).1, f1.onVertex _ (b' (e (e.symm j))).2⟩ :
      Occurrence K oneVertexShape _) = _
  rw [Equiv.apply_symm_apply]
  exact h
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **`full_single` from template arrows into all-dominated realizations.** Lemma 8.3 follows
once, at each closed well-ordered level, `Y_I` maps over `X_I` into every all-dominated
realization `(V, b')` of the prescribed type, carrying the template mark to `b'` up to a fixed
relabelling `ULift (Fin n) ≃ idx`. (Theorem 7.9 existence at closed levels supplies one such
`(V, b')`; realization and all-domination are then pulled back to the template.) This isolates
the remaining content of arity removal: the template arrow = constructive primeness of `Y_I`. -/
theorem infra_83_full_single_of_template_arrows (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))),
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P)
          (V : P.scheme.Object #I hI.2.1)
          (f : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 (X I hI.2.1))
            (P.scheme.asSystem hI.2.1 V))
          (b' : (Pr.assign hI.2.1 (X I hI.2.1)).idx →
            Occurrence K oneVertexShape (P.scheme.asSystem hI.2.1 V)),
          AllDominated f trivial _ b' →
          SameGaloisType (Pr.assign hI.2.1 (X I hI.2.1)) (asTuple f trivial b')
            (Equiv.refl _) (Equiv.refl _) →
          ∃ (realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hI.2.1 (X I hI.2.1)).idx)
            (h : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 (Y I hI.2.1))
              (P.scheme.asSystem hI.2.1 V)),
            SystemArrow.comp (incl I hI.2.1) h = f ∧
            ∀ a : ULift.{u} (Fin Pr.n), h.mapOcc (mk I hI.2.1 a.down) = b' (realEq a)) →
      Lemma83Conclusion P.scheme Pr := by
  obtain ⟨F, X, Y, eX, eY, incl, mk, hincl, harr⟩ := infra_83_pair_template_clauses P Pr
  refine ⟨X, Y, incl, mk, fun hS => ?_⟩
  refine infra_83_conclusion_of_marked_values_idx P Pr F X Y eX eY incl mk hincl harr _
    (infra_83_closed_tail P) (fun I _ _ _ hI => ?_)
  have hfin : Finite (Pr.assign hI.2.1 (X I hI.2.1)).idx :=
    Finite.of_equiv _ (Pr.arity hI.2.1 (X I hI.2.1)).symm
  obtain ⟨V, f, hf, b', hD, hT⟩ := infra_79_existence_at P
    ⟨infra_79_tail P, infra_79_retraction_pair P⟩ hI (X I hI.2.1) (Pr.assign hI.2.1 (X I hI.2.1))
    hfin
  obtain ⟨realEq, h, hh, hb⟩ := hS I hI V f b' hD hT
  have hb' : (fun a : ULift.{u} (Fin Pr.n) => h.mapOcc (mk I hI.2.1 a.down)) =
      fun a => b' (realEq a) := funext hb
  have hr : SameGaloisType (asTuple (SystemArrow.comp (incl I hI.2.1) h) trivial
      (fun a : ULift.{u} (Fin Pr.n) => h.mapOcc (mk I hI.2.1 a.down)))
      (Pr.assign hI.2.1 (X I hI.2.1)) realEq (Equiv.refl _) := by
    rw [hb', hh]
    exact infra_83_realizes_reindex _ f b' hT realEq
  have hd : AllDominated (SystemArrow.comp (incl I hI.2.1) h) trivial (ULift.{u} (Fin Pr.n))
      (fun a : ULift.{u} (Fin Pr.n) => h.mapOcc (mk I hI.2.1 a.down)) := by
    rw [hb', hh]
    exact infra_83_dominated_reindex f realEq b' hD
  refine ⟨ULift.{u} (Fin Pr.n), Equiv.refl _, realEq,
    infra_83_realizes_pull P Pr (incl I hI.2.1) trivial h _ realEq hr, ?_⟩
  exact infra_83_dominated_pull P (incl I hI.2.1) trivial h _
    ((Cardinal.lt_aleph0_of_finite _).trans (P.aleph0_lt hI.2.1)) hd
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **Template arrows from an all-dominated realizing mark (proved).** Converse direction for
`infra_83_full_single_of_template_arrows`: if a mark `b` (indexed by `p.idx`) of `X ≤ Y` is
all-dominated and realizes `p`, then `Y` maps over `X`, carrying `b` to `b'`, into every
extension `(V, b')` of `X` realizing `p` (Theorem 7.9 same-level primeness). -/
theorem infra_83_template_arrow_of_dominated {P : SingleModelData K} {μ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) {X Y V : P.scheme.Object μ hμ}
    (p : TupleOver K oneVertexShape P.scheme hμ X) [Finite p.idx]
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
    (b : p.idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y))
    (hD : AllDominated incl trivial p.idx b)
    (hp : SameGaloisType p (asTuple incl trivial b) (Equiv.refl _) (Equiv.refl _))
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ V))
    (b' : p.idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ V))
    (hT : SameGaloisType p (asTuple f trivial b') (Equiv.refl _) (Equiv.refl _)) :
    ∃ h : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y) (P.scheme.asSystem hμ V),
      SystemArrow.comp incl h = f ∧ ∀ i, h.mapOcc (b i) = b' i := by
  obtain ⟨h, -, hh, hb⟩ := infra_79_primeness_same_level hμ X p (inferInstanceAs (Finite p.idx))
    Y incl trivial b hD hp V f trivial b' hT
  refine ⟨h, hh, fun i => ?_⟩
  apply Sigma.ext
  · exact Subsingleton.elim _ _
  · exact heq_of_eq (hb i)
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Arrow out of a model from compatible arrows on a strong directed cover (proved).** If `M`
is covered by the images of a directed system of strong substructures `e i : S_i → M`, then
compatible strong embeddings `g i : S_i → N` glue to one strong `f : M → N` with
`f ∘ e i = g i`. This is the "union of the nested-list arrows is an arrow `Y_H → V`" step of the
paper's arity removal (Lemma 8.3 / Prop 7.5): it uses Lemma 2.1's limit in `K`
(`directLimit_in_class`) and identifies `M` with that limit. -/
theorem infra_83_arrow_of_cover (S : DirectedSystem K.τ)
    (hmem : ∀ i, K.Mem (S.obj i))
    (hstrong : ∀ {i j} (hij : S.rel i j), K.Strong (S.map hij))
    {M N : Model K.τ} (hM : K.Mem M) (hN : K.Mem N)
    (e : ∀ i, Language.Embedding K.τ (S.obj i).carrier M.carrier)
    (he : ∀ i, K.Strong (e i))
    (hecomp : ∀ {i j} (hij : S.rel i j), (e j).comp (S.map hij) = e i)
    (hcover : ∀ x : M.carrier, ∃ i, ∃ y, e i y = x)
    (g : ∀ i, Language.Embedding K.τ (S.obj i).carrier N.carrier)
    (hg : ∀ i, K.Strong (g i))
    (hgcomp : ∀ {i j} (hij : S.rel i j), (g j).comp (S.map hij) = g i) :
    ∃ f : Language.Embedding K.τ M.carrier N.carrier, K.Strong f ∧ ∀ i, f.comp (e i) = g i := by
  obtain ⟨L, -, -, huniv⟩ := directLimit_in_class K S hmem hstrong
  obtain ⟨φ, -, hφc⟩ := huniv M e hM he hecomp
  obtain ⟨ψ, hψ, hψc⟩ := huniv N g hN hg hgcomp
  have hφi : ∀ i y, φ (L.canon i y) = e i y := fun i y =>
    congrFun (congrArg DFunLike.coe (hφc i)) y
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨i, y, rfl⟩ := hcover x
    exact ⟨L.canon i y, hφi i y⟩
  let eq := embeddingEquivOfSurjective φ hsurj
  refine ⟨ψ.comp eq.symm.toEmbedding,
    K.strong_trans eq.symm.toEmbedding ψ (strong_of_equiv K eq.symm hM) hψ, fun i => ?_⟩
  ext y
  have h1 : eq.symm (e i y) = L.canon i y := by
    have h0 : eq (L.canon i y) = e i y := hφi i y
    rw [← h0]
    exact eq.left_inv (L.canon i y)
  simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding]
  rw [h1]
  exact congrFun (congrArg DFunLike.coe (hψc i)) y
end


section
variable {K : AbstractElementaryClass.{u}}

/-- A substructure of a model, as a model. -/
abbrev subM83 {M : Model K.τ} (A : K.τ.Substructure M.carrier) : Model K.τ := ⟨A, inferInstance⟩

/-- The directed system of a directed family of substructures, ordered by inclusion. -/
def subSystem83 {M : Model K.τ} (𝒮 : Set (K.τ.Substructure M.carrier)) (hne : 𝒮.Nonempty)
    (hdir : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, ∃ C ∈ 𝒮, A ≤ C ∧ B ≤ C) : DirectedSystem K.τ where
  ι := 𝒮
  nonempty := ⟨⟨hne.some, hne.some_mem⟩⟩
  rel A B := A.1 ≤ B.1
  refl _ := le_rfl
  trans h1 h2 := h1.trans h2
  directed A B := by
    obtain ⟨C, hC, h1, h2⟩ := hdir A.1 A.2 B.1 B.2
    exact ⟨⟨C, hC⟩, h1, h2⟩
  obj A := subM83 A.1
  map h := Language.Substructure.inclusion h
  map_refl _ := by ext; rfl
  map_trans _ _ := by ext; rfl

/-- **Arrow out of a model from compatible arrows on a directed family of strong substructures
covering it (proved).** Substructure form of `infra_83_arrow_of_cover`, the shape used by the
nested-list arity removal: if every `A ∈ 𝒮` is strong in `M`, `𝒮` is directed under `≤` and
covers `M`, then compatible strong `g_A : A → N` glue to a strong `f : M → N`. -/
theorem infra_83_arrow_of_substructure_cover {M N : Model K.τ} (hM : K.Mem M) (hN : K.Mem N)
    (𝒮 : Set (K.τ.Substructure M.carrier)) (hne : 𝒮.Nonempty)
    (hdir : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, ∃ C ∈ 𝒮, A ≤ C ∧ B ≤ C)
    (hS : ∀ A ∈ 𝒮, K.Strong (M := subM83 A) (N := M) A.subtype)
    (hcover : ∀ x : M.carrier, ∃ A ∈ 𝒮, x ∈ A)
    (g : ∀ A ∈ 𝒮, Language.Embedding K.τ A N.carrier)
    (hg : ∀ A (hA : A ∈ 𝒮), K.Strong (M := subM83 A) (N := N) (g A hA))
    (hgcomp : ∀ A (hA : A ∈ 𝒮) B (hB : B ∈ 𝒮) (h : A ≤ B),
      (g B hB).comp (Language.Substructure.inclusion h) = g A hA) :
    ∃ f : Language.Embedding K.τ M.carrier N.carrier, K.Strong f ∧
      ∀ A (hA : A ∈ 𝒮), f.comp (A.subtype) = g A hA := by
  have hmem : ∀ A ∈ 𝒮, K.Mem (subM83 A) := fun A hA => K.strong_mem_dom _ (hS A hA)
  obtain ⟨f, hf, hfc⟩ := infra_83_arrow_of_cover (subSystem83 𝒮 hne hdir)
    (fun A => hmem A.1 A.2)
    (fun {A B} hAB => K.coherence (M₀ := subM83 A.1) (M₁ := subM83 B.1) (M₂ := M)
      (Language.Substructure.inclusion hAB) A.1.subtype B.1.subtype (hS A.1 A.2) (hS B.1 B.2)
      (by ext; rfl))
    hM hN (fun A => A.1.subtype) (fun A => hS A.1 A.2) (fun _ => by ext; rfl)
    (fun x => by obtain ⟨A, hA, hx⟩ := hcover x; exact ⟨⟨A, hA⟩, ⟨x, hx⟩, rfl⟩)
    (fun A => g A.1 A.2) (fun A => hg A.1 A.2) (fun {A B} hAB => hgcomp A.1 A.2 B.1 B.2 hAB)
  exact ⟨f, hf, fun A hA => hfc ⟨A, hA⟩⟩
end


section
variable {K : AbstractElementaryClass.{u}}

/-- The directed system of an increasing `ℕ`-chain of substructures. -/
def natSubSystem83 {M : Model K.τ} (A : ℕ → K.τ.Substructure M.carrier) (hmono : Monotone A) :
    DirectedSystem K.τ where
  ι := ULift.{u} ℕ
  nonempty := ⟨⟨0⟩⟩
  rel i j := i.down ≤ j.down
  refl _ := le_rfl
  trans h1 h2 := h1.trans h2
  directed i j := ⟨⟨max i.down j.down⟩, le_max_left _ _, le_max_right _ _⟩
  obj i := subM83 (A i.down)
  map h := Language.Substructure.inclusion (hmono h)
  map_refl _ := by ext; rfl
  map_trans _ _ := by ext; rfl

/-- **Arrow out of a model from a compatible sequence on an exhausting chain (proved).**
Sequence form of `infra_83_arrow_of_chain`: compatible strong `G n : A n → N` glue to a strong
`f : M → N` with `f ∘ (A n).subtype = G n` for all `n`. -/
theorem infra_83_arrow_of_chain_seq {M N : Model K.τ} (hM : K.Mem M) (hN : K.Mem N)
    (A : ℕ → K.τ.Substructure M.carrier) (hmono : Monotone A)
    (hS : ∀ n, K.Strong (M := subM83 (A n)) (N := M) (A n).subtype)
    (hcover : ∀ x : M.carrier, ∃ n, x ∈ A n)
    (G : ∀ n, Language.Embedding K.τ (A n) N.carrier)
    (hG : ∀ n, K.Strong (M := subM83 (A n)) (N := N) (G n))
    (hstep : ∀ n, (G (n + 1)).comp (Language.Substructure.inclusion (hmono n.le_succ)) = G n) :
    ∃ f : Language.Embedding K.τ M.carrier N.carrier, K.Strong f ∧
      ∀ n, f.comp (A n).subtype = G n := by
  have hcomp : ∀ i j (h : i ≤ j),
      (G j).comp (Language.Substructure.inclusion (hmono h)) = (G i) := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base => ext x; rfl
    | succ j hij ih =>
      ext x
      have h1 := congrFun (congrArg DFunLike.coe (hstep j))
        (Language.Substructure.inclusion (hmono hij) x)
      have h2 := congrFun (congrArg DFunLike.coe ih) x
      simp only [Language.Embedding.comp_apply] at h1 h2 ⊢
      rw [← h2, ← h1]
      rfl
  have hmem : ∀ n, K.Mem (subM83 (A n)) := fun n => K.strong_mem_dom _ (hS n)
  obtain ⟨f, hf, hfc⟩ := infra_83_arrow_of_cover (natSubSystem83 A hmono)
    (fun i => hmem i.down)
    (fun {i j} hij => K.coherence (M₀ := subM83 (A i.down)) (M₁ := subM83 (A j.down)) (M₂ := M)
      (Language.Substructure.inclusion (hmono hij)) (A i.down).subtype (A j.down).subtype
      (hS i.down) (hS j.down) (by ext; rfl))
    hM hN (fun i => (A i.down).subtype) (fun i => hS i.down) (fun _ => by ext; rfl)
    (fun x => by obtain ⟨n, hx⟩ := hcover x; exact ⟨⟨n⟩, ⟨x, hx⟩, rfl⟩)
    (fun i => G i.down) (fun i => hG i.down) (fun {i j} hij => hcomp i.down j.down hij)
  exact ⟨f, hf, fun n => hfc ⟨n⟩⟩
end

section
variable {K : AbstractElementaryClass.{u}}

/-- **Arrow out of a model along an exhausting chain, built step by step (proved).** If `M` is
the union of an increasing chain `A 0 ≤ A 1 ≤ …` of strong substructures and every strong
`g : A n → N` extends to a strong `g' : A (n+1) → N`, then a strong `g₀ : A 0 → N` extends to a
strong `f : M → N`. This is the recursion-and-union skeleton of the paper's arity removal
(nested bounded-width lists, each step by Prop 7.5 constructive primeness); the remaining input
is the one-step extension. -/
theorem infra_83_arrow_of_chain {M N : Model K.τ} (hM : K.Mem M) (hN : K.Mem N)
    (A : ℕ → K.τ.Substructure M.carrier) (hmono : Monotone A)
    (hS : ∀ n, K.Strong (M := subM83 (A n)) (N := M) (A n).subtype)
    (hcover : ∀ x : M.carrier, ∃ n, x ∈ A n)
    (g₀ : Language.Embedding K.τ (A 0) N.carrier) (hg₀ : K.Strong (M := subM83 (A 0)) (N := N) g₀)
    (step : ∀ n (g : Language.Embedding K.τ (A n) N.carrier),
      K.Strong (M := subM83 (A n)) (N := N) g →
      ∃ g' : Language.Embedding K.τ (A (n + 1)) N.carrier,
        K.Strong (M := subM83 (A (n + 1))) (N := N) g' ∧
        g'.comp (Language.Substructure.inclusion (hmono n.le_succ)) = g) :
    ∃ f : Language.Embedding K.τ M.carrier N.carrier, K.Strong f ∧
      f.comp (A 0).subtype = g₀ := by
  let G : ∀ n, {g : Language.Embedding K.τ (A n) N.carrier //
      K.Strong (M := subM83 (A n)) (N := N) g} := fun n =>
    Nat.rec ⟨g₀, hg₀⟩ (fun n gn => ⟨Classical.choose (step n gn.1 gn.2),
      (Classical.choose_spec (step n gn.1 gn.2)).1⟩) n
  have hstep : ∀ n, (G (n + 1)).1.comp (Language.Substructure.inclusion (hmono n.le_succ)) =
      (G n).1 := fun n => (Classical.choose_spec (step n (G n).1 (G n).2)).2
  have hcomp : ∀ i j (h : i ≤ j),
      (G j).1.comp (Language.Substructure.inclusion (hmono h)) = (G i).1 := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base => ext x; rfl
    | succ j hij ih =>
      ext x
      have h1 := congrFun (congrArg DFunLike.coe (hstep j))
        (Language.Substructure.inclusion (hmono hij) x)
      have h2 := congrFun (congrArg DFunLike.coe ih) x
      simp only [Language.Embedding.comp_apply] at h1 h2 ⊢
      rw [← h2, ← h1]
      rfl
  have hmem : ∀ n, K.Mem (subM83 (A n)) := fun n => K.strong_mem_dom _ (hS n)
  obtain ⟨f, hf, hfc⟩ := infra_83_arrow_of_cover (natSubSystem83 A hmono)
    (fun i => hmem i.down)
    (fun {i j} hij => K.coherence (M₀ := subM83 (A i.down)) (M₁ := subM83 (A j.down)) (M₂ := M)
      (Language.Substructure.inclusion (hmono hij)) (A i.down).subtype (A j.down).subtype
      (hS i.down) (hS j.down) (by ext; rfl))
    hM hN (fun i => (A i.down).subtype) (fun i => hS i.down) (fun _ => by ext; rfl)
    (fun x => by obtain ⟨n, hx⟩ := hcover x; exact ⟨⟨n⟩, ⟨x, hx⟩, rfl⟩)
    (fun i => (G i.down).1) (fun i => (G i.down).2) (fun {i j} hij => hcomp i.down j.down hij)
  exact ⟨f, hf, hfc ⟨0⟩⟩
end


section
variable {K : AbstractElementaryClass.{u}}

theorem infra_83_equivRange_symm_self {τ : Tau.{u}} {A M : Model τ}
    (f : Language.Embedding τ A.carrier M.carrier) (p : f.toHom.range) (y : A.carrier)
    (hp : (p : M.carrier) = f y) :
    f.equivRange.symm p = y := by
  have : p = f.equivRange y := Subtype.ext (hp.trans (f.equivRange_apply y).symm)
  rw [this]
  exact f.equivRange.left_inv y

/-- **Arrow out of a model along an exhausting chain of strong pieces (proved).** Abstract-chain
form of `infra_83_arrow_of_chain`, matching scheme pieces given as arrows: models `A n` with
strong steps `s n : A n → A (n+1)` and strong `e n : A n → M` (`e (n+1) ∘ s n = e n`) whose
images cover `M`. If every strong `g : A n → N` extends along `s n` to a strong
`g' : A (n+1) → N`, then a strong `g₀ : A 0 → N` extends to a strong `f : M → N` with
`f ∘ e 0 = g₀`. (Reduced to the substructure form via the ranges of `e n`.) -/
theorem infra_83_arrow_of_model_chain {M N : Model K.τ} (hM : K.Mem M) (hN : K.Mem N)
    (A : ℕ → Model K.τ) (hA : ∀ n, K.Mem (A n))
    (s : ∀ n, Language.Embedding K.τ (A n).carrier (A (n + 1)).carrier)
    (e : ∀ n, Language.Embedding K.τ (A n).carrier M.carrier) (he : ∀ n, K.Strong (e n))
    (hes : ∀ n, (e (n + 1)).comp (s n) = e n)
    (hcover : ∀ x : M.carrier, ∃ n y, e n y = x)
    (g₀ : Language.Embedding K.τ (A 0).carrier N.carrier) (hg₀ : K.Strong g₀)
    (step : ∀ n (g : Language.Embedding K.τ (A n).carrier N.carrier), K.Strong g →
      ∃ g' : Language.Embedding K.τ (A (n + 1)).carrier N.carrier, K.Strong g' ∧
        g'.comp (s n) = g) :
    ∃ f : Language.Embedding K.τ M.carrier N.carrier, K.Strong f ∧ f.comp (e 0) = g₀ := by
  let R : ℕ → K.τ.Substructure M.carrier := fun n => (e n).toHom.range
  have hes' : ∀ n y, e (n + 1) (s n y) = e n y := fun n y =>
    congrFun (congrArg DFunLike.coe (hes n)) y
  have hmono : Monotone R := by
    refine monotone_nat_of_le_succ fun n => ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨s n y, hes' n y⟩
  have hmemR : ∀ n, K.Mem (subM83 (R n)) := fun n =>
    K.iso_closed (M := A n) (N := subM83 (R n)) ⟨(e n).equivRange⟩ (hA n)
  have hsubR : ∀ n, (R n).subtype = (e n).comp (e n).equivRange.symm.toEmbedding := by
    intro n
    ext ⟨x, y, rfl⟩
    simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding]
    rw [infra_83_equivRange_symm_self (e n) _ y rfl]
    rfl
  have hSR : ∀ n, K.Strong (M := subM83 (R n)) (N := M) (R n).subtype := by
    intro n
    rw [hsubR n]
    exact K.strong_trans (M := subM83 (R n)) (N := A n) (P := M) _ _
      (strong_of_equiv K (M := subM83 (R n)) (N := A n) (e n).equivRange.symm (hmemR n)) (he n)
  have hR0 : ((e 0).toHom.range : K.τ.Substructure M.carrier) = R 0 := rfl
  obtain ⟨f, hf, hfc⟩ := infra_83_arrow_of_chain hM hN R hmono hSR
    (fun x => by obtain ⟨n, y, rfl⟩ := hcover x; exact ⟨n, y, rfl⟩)
    (g₀.comp (e 0).equivRange.symm.toEmbedding)
    (K.strong_trans (M := subM83 (R 0)) (N := A 0) (P := N) _ _
      (strong_of_equiv K (M := subM83 (R 0)) (N := A 0) (e 0).equivRange.symm (hmemR 0)) hg₀)
    (fun n g hg => by
      obtain ⟨g', hg', hc⟩ := step n (g.comp (e n).equivRange.toEmbedding)
        (K.strong_trans (M := A n) (N := subM83 (R n)) (P := N) _ _
          (strong_of_equiv K (M := A n) (N := subM83 (R n)) (e n).equivRange (hA n)) hg)
      refine ⟨g'.comp (e (n + 1)).equivRange.symm.toEmbedding,
        K.strong_trans (M := subM83 (R (n + 1))) (N := A (n + 1)) (P := N) _ _
          (strong_of_equiv K (M := subM83 (R (n + 1))) (N := A (n + 1))
            (e (n + 1)).equivRange.symm (hmemR (n + 1))) hg', ?_⟩
      ext ⟨x, y, rfl⟩
      have hc' := congrFun (congrArg DFunLike.coe hc) y
      simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding] at hc' ⊢
      have h1 : (Language.Substructure.inclusion (hmono n.le_succ)
          (⟨(e n).toHom y, y, rfl⟩ : R n)) = ⟨e (n + 1) (s n y), s n y, rfl⟩ :=
        Subtype.ext (hes' n y).symm
      rw [h1, infra_83_equivRange_symm_self (e (n + 1)) _ (s n y) rfl, hc']
      congr 1
    )
  refine ⟨f, hf, ?_⟩
  ext y
  have h := congrFun (congrArg DFunLike.coe hfc) (⟨e 0 y, y, rfl⟩ : R 0)
  simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding] at h ⊢
  rw [infra_83_equivRange_symm_self (e 0) _ y rfl] at h
  exact h
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **Constructive primeness along a dominated chain (proved; Prop 7.5(1) + union).** Let
`Y` be exhausted by a chain of pieces `A 0 → A 1 → …` (arrows `s n`, `e n : A n → Y` with
`e (n+1) ∘ s n = e n`, images covering `Y`), where each step adds a mark `c n` of size `< μ`
that is all-dominated over `A n`. If, for every arrow `g : A n → V`, `V` realizes the
`g`-pushed type of `c n` over `A n`, then every arrow `g₀ : A 0 → V` extends to an arrow
`Y → V`. Each step is `infra_75_embed` (Prop 7.5(1)); the union is
`infra_83_arrow_of_model_chain`. This is the paper's nested-list arity removal in scheme form,
for the template arrow of `infra_83_full_single_of_template_arrows` (with `A 0` the piece
`X_I + b`). -/
theorem infra_83_arrow_of_dominated_chain (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) (Y V : P.scheme.Object μ hμ) (A : ℕ → P.scheme.Object μ hμ)
    (s : ∀ n, SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A n))
      (P.scheme.asSystem hμ (A (n + 1))))
    (e : ∀ n, SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A n)) (P.scheme.asSystem hμ Y))
    (hes : ∀ n, SystemArrow.comp (s n) (e (n + 1)) = e n)
    (hcover : ∀ x : ((P.scheme.asSystem hμ Y).obj PUnit.unit).carrier,
      ∃ n y, (e n).onVertex PUnit.unit y = x)
    {cIdx : ℕ → Type u}
    (c : ∀ n, cIdx n → Occurrence K oneVertexShape (P.scheme.asSystem hμ (A (n + 1))))
    (hc : ∀ n, #(cIdx n) < μ)
    (hD : ∀ n, AllDominated (s n) trivial (cIdx n) (c n))
    (hreal : ∀ n (g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A n))
        (P.scheme.asSystem hμ V)),
      ∃ c' : cIdx n → Occurrence K oneVertexShape (P.scheme.asSystem hμ V),
        SameGaloisType (asTuple (s n) trivial (c n)) (asTuple g trivial c')
          (Equiv.refl _) (Equiv.refl _))
    (g₀ : SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A 0)) (P.scheme.asSystem hμ V)) :
    ∃ f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y) (P.scheme.asSystem hμ V),
      SystemArrow.comp (e 0) f = g₀ := by
  obtain ⟨f, hf, hfc⟩ := infra_83_arrow_of_model_chain (K := K)
    (M := (P.scheme.asSystem hμ Y).obj PUnit.unit) (N := (P.scheme.asSystem hμ V).obj PUnit.unit)
    (K.strong_mem_cod _ ((e 0).onVertex_strong PUnit.unit))
    (K.strong_mem_cod _ (g₀.onVertex_strong PUnit.unit))
    (fun n => (P.scheme.asSystem hμ (A n)).obj PUnit.unit)
    (fun n => K.strong_mem_dom _ ((e n).onVertex_strong PUnit.unit))
    (fun n => (s n).onVertex PUnit.unit) (fun n => (e n).onVertex PUnit.unit)
    (fun n => (e n).onVertex_strong PUnit.unit)
    (fun n => congrArg (fun a => SystemArrow.onVertex a PUnit.unit) (hes n))
    hcover (g₀.onVertex PUnit.unit) (g₀.onVertex_strong PUnit.unit)
    (fun n g hg => by
      let G : SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A n)) (P.scheme.asSystem hμ V) :=
        ⟨fun _ => g, fun _ => hg, fun h => h.elim⟩
      obtain ⟨c', hc'⟩ := hreal n G
      obtain ⟨g', -, hcomp, -⟩ := infra_75_embed hμ (A n) (A (n + 1)) V (s n) trivial G trivial
        (c n) c' (hc n) hc' (hD n)
      exact ⟨g'.onVertex PUnit.unit, g'.onVertex_strong PUnit.unit,
        congrArg (fun a => SystemArrow.onVertex a PUnit.unit) hcomp⟩)
  refine ⟨⟨fun _ => f, fun _ => hf, fun h => h.elim⟩, ?_⟩
  show SystemArrow.mk _ _ _ = SystemArrow.mk _ _ _
  congr 1
  funext v
  exact hfc
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **Template arrow from a dominated chain (proved).** Primeness of `Y` over `X + mk` from the
paper's nested-list data: a first piece `a : X → A 0`, `e 0 : A 0 → Y` over `X` holding the mark
(`m ↦ mk`, all-dominated over `X`, size `< μ`), and a chain `A 0 → A 1 → …` exhausting `Y` whose
steps add marks all-dominated over the previous piece and realized in `V` over any arrow. Then
for every `(V, f, b')` with `tp(b'/X) = tp(m/X)` there is `h : Y → V` over `X` sending `mk` to
`b'` — exactly the hypothesis of `infra_83_full_single_of_template_arrows`. First step
`infra_75_embed` (Prop 7.5(1)), rest `infra_83_arrow_of_dominated_chain`. -/
theorem infra_83_template_arrow_of_chain (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) (X Y V : P.scheme.Object μ hμ) (A : ℕ → P.scheme.Object μ hμ)
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
    (a : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ (A 0)))
    (s : ∀ n, SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A n))
      (P.scheme.asSystem hμ (A (n + 1))))
    (e : ∀ n, SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A n)) (P.scheme.asSystem hμ Y))
    (hae : SystemArrow.comp a (e 0) = incl)
    (hes : ∀ n, SystemArrow.comp (s n) (e (n + 1)) = e n)
    (hcover : ∀ x : ((P.scheme.asSystem hμ Y).obj PUnit.unit).carrier,
      ∃ n y, (e n).onVertex PUnit.unit y = x)
    {bIdx : Type u} (m : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ (A 0)))
    (mk : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y))
    (hm : ∀ i, (e 0).mapOcc (m i) = mk i) (hbc : #bIdx < μ)
    (hDm : AllDominated a trivial bIdx m)
    {cIdx : ℕ → Type u}
    (c : ∀ n, cIdx n → Occurrence K oneVertexShape (P.scheme.asSystem hμ (A (n + 1))))
    (hc : ∀ n, #(cIdx n) < μ)
    (hD : ∀ n, AllDominated (s n) trivial (cIdx n) (c n))
    (hreal : ∀ n (g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A n))
        (P.scheme.asSystem hμ V)),
      ∃ c' : cIdx n → Occurrence K oneVertexShape (P.scheme.asSystem hμ V),
        SameGaloisType (asTuple (s n) trivial (c n)) (asTuple g trivial c')
          (Equiv.refl _) (Equiv.refl _))
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ V))
    (b' : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ V))
    (hS : SameGaloisType (asTuple a trivial m) (asTuple f trivial b')
      (Equiv.refl _) (Equiv.refl _)) :
    ∃ h : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y) (P.scheme.asSystem hμ V),
      SystemArrow.comp incl h = f ∧ ∀ i, h.mapOcc (mk i) = b' i := by
  obtain ⟨g₀, -, hg₀, hg₀m⟩ := infra_75_embed hμ X (A 0) V a trivial f trivial m b' hbc hS hDm
  obtain ⟨F, hF⟩ := infra_83_arrow_of_dominated_chain P hμ Y V A s e hes hcover c hc hD hreal g₀
  refine ⟨F, ?_, fun i => ?_⟩
  · rw [← hae, SystemArrow.comp_assoc, hF, hg₀]
  · rw [← hm i, ← SystemArrow.mapOcc_comp, hF]
    apply Sigma.ext
    · exact Subsingleton.elim _ _
    · exact heq_of_eq (hg₀m i)
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Arrow from a compatible sequence on an exhausting chain of strong pieces (proved).**
Sequence form of `infra_83_arrow_of_model_chain`: strong `G n : A n → N` with
`G (n+1) ∘ s n = G n` glue to a strong `f : M → N` with `f ∘ e n = G n` for all `n`. -/
theorem infra_83_arrow_of_model_chain_seq {M N : Model K.τ} (hM : K.Mem M) (hN : K.Mem N)
    (A : ℕ → Model K.τ) (hA : ∀ n, K.Mem (A n))
    (s : ∀ n, Language.Embedding K.τ (A n).carrier (A (n + 1)).carrier)
    (e : ∀ n, Language.Embedding K.τ (A n).carrier M.carrier) (he : ∀ n, K.Strong (e n))
    (hes : ∀ n, (e (n + 1)).comp (s n) = e n)
    (hcover : ∀ x : M.carrier, ∃ n y, e n y = x)
    (G : ∀ n, Language.Embedding K.τ (A n).carrier N.carrier) (hG : ∀ n, K.Strong (G n))
    (hGs : ∀ n, (G (n + 1)).comp (s n) = G n) :
    ∃ f : Language.Embedding K.τ M.carrier N.carrier, K.Strong f ∧ ∀ n, f.comp (e n) = G n := by
  let R : ℕ → K.τ.Substructure M.carrier := fun n => (e n).toHom.range
  have hes' : ∀ n y, e (n + 1) (s n y) = e n y := fun n y =>
    congrFun (congrArg DFunLike.coe (hes n)) y
  have hmono : Monotone R := by
    refine monotone_nat_of_le_succ fun n => ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨s n y, hes' n y⟩
  have hmemR : ∀ n, K.Mem (subM83 (R n)) := fun n =>
    K.iso_closed (M := A n) (N := subM83 (R n)) ⟨(e n).equivRange⟩ (hA n)
  have hsubR : ∀ n, (R n).subtype = (e n).comp (e n).equivRange.symm.toEmbedding := by
    intro n
    ext ⟨x, y, rfl⟩
    simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding]
    rw [infra_83_equivRange_symm_self (e n) _ y rfl]
    rfl
  have hSR : ∀ n, K.Strong (M := subM83 (R n)) (N := M) (R n).subtype := by
    intro n
    rw [hsubR n]
    exact K.strong_trans (M := subM83 (R n)) (N := A n) (P := M) _ _
      (strong_of_equiv K (M := subM83 (R n)) (N := A n) (e n).equivRange.symm (hmemR n)) (he n)
  obtain ⟨f, hf, hfc⟩ := infra_83_arrow_of_chain_seq hM hN R hmono hSR
    (fun x => by obtain ⟨n, y, rfl⟩ := hcover x; exact ⟨n, y, rfl⟩)
    (fun n => (G n).comp (e n).equivRange.symm.toEmbedding)
    (fun n => K.strong_trans (M := subM83 (R n)) (N := A n) (P := N) _ _
      (strong_of_equiv K (M := subM83 (R n)) (N := A n) (e n).equivRange.symm (hmemR n)) (hG n))
    (fun n => by
      ext ⟨x, y, rfl⟩
      have hc' := congrFun (congrArg DFunLike.coe (hGs n)) y
      simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding] at hc' ⊢
      have h1 : (Language.Substructure.inclusion (hmono n.le_succ)
          (⟨(e n).toHom y, y, rfl⟩ : R n)) = ⟨e (n + 1) (s n y), s n y, rfl⟩ :=
        Subtype.ext (hes' n y).symm
      rw [h1, infra_83_equivRange_symm_self (e (n + 1)) _ (s n y) rfl, hc',
        infra_83_equivRange_symm_self (e n) _ y rfl])
  refine ⟨f, hf, fun n => ?_⟩
  ext y
  have h := congrFun (congrArg DFunLike.coe (hfc n)) (⟨e n y, y, rfl⟩ : R n)
  simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding] at h ⊢
  rw [infra_83_equivRange_symm_self (e n) _ y rfl] at h
  exact h
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **Constructive primeness along a dominated chain, with an invariant (proved).** Refinement
of `infra_83_arrow_of_dominated_chain` in which the realization of the step types is only needed
for arrows `g : A n → V` satisfying an invariant `Inv n g` (e.g. "`g` is over `X` and carries the
marks chosen so far"), which every Prop 7.5(1) extension carrying `c n` to the chosen
realization must re-establish. The resulting `F : Y → V` restricts on each `A n` to an arrow
satisfying `Inv n`, and to `g₀` on `A 0`. -/
theorem infra_83_arrow_of_dominated_chain_inv (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) (Y V : P.scheme.Object μ hμ) (A : ℕ → P.scheme.Object μ hμ)
    (s : ∀ n, SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A n))
      (P.scheme.asSystem hμ (A (n + 1))))
    (e : ∀ n, SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A n)) (P.scheme.asSystem hμ Y))
    (hes : ∀ n, SystemArrow.comp (s n) (e (n + 1)) = e n)
    (hcover : ∀ x : ((P.scheme.asSystem hμ Y).obj PUnit.unit).carrier,
      ∃ n y, (e n).onVertex PUnit.unit y = x)
    {cIdx : ℕ → Type u}
    (c : ∀ n, cIdx n → Occurrence K oneVertexShape (P.scheme.asSystem hμ (A (n + 1))))
    (hc : ∀ n, #(cIdx n) < μ)
    (hD : ∀ n, AllDominated (s n) trivial (cIdx n) (c n))
    (Inv : ∀ n, SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A n))
      (P.scheme.asSystem hμ V) → Prop)
    (hreal : ∀ n (g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A n))
        (P.scheme.asSystem hμ V)), Inv n g →
      ∃ c' : cIdx n → Occurrence K oneVertexShape (P.scheme.asSystem hμ V),
        SameGaloisType (asTuple (s n) trivial (c n)) (asTuple g trivial c')
          (Equiv.refl _) (Equiv.refl _) ∧
        ∀ g' : SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A (n + 1)))
            (P.scheme.asSystem hμ V),
          SystemArrow.comp (s n) g' = g → (∀ i, g'.mapOcc (c n i) = c' i) → Inv (n + 1) g')
    (g₀ : SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A 0)) (P.scheme.asSystem hμ V))
    (h₀ : Inv 0 g₀) :
    ∃ F : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y) (P.scheme.asSystem hμ V),
      SystemArrow.comp (e 0) F = g₀ ∧ ∀ n, Inv n (SystemArrow.comp (e n) F) := by
  have stepE : ∀ n (g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A n))
      (P.scheme.asSystem hμ V)), Inv n g →
      ∃ g', Inv (n + 1) g' ∧ SystemArrow.comp (s n) g' = g := by
    intro n g hI
    obtain ⟨c', hS, hI'⟩ := hreal n g hI
    obtain ⟨g', -, hcomp, hm⟩ := infra_75_embed hμ (A n) (A (n + 1)) V (s n) trivial g trivial
      (c n) c' (hc n) hS (hD n)
    refine ⟨g', hI' g' hcomp (fun i => ?_), hcomp⟩
    apply Sigma.ext
    · exact Subsingleton.elim _ _
    · exact heq_of_eq (hm i)
  let G : ∀ n, {g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A n))
      (P.scheme.asSystem hμ V) // Inv n g} := fun n =>
    Nat.rec ⟨g₀, h₀⟩ (fun n gn => ⟨Classical.choose (stepE n gn.1 gn.2),
      (Classical.choose_spec (stepE n gn.1 gn.2)).1⟩) n
  have hGs : ∀ n, SystemArrow.comp (s n) (G (n + 1)).1 = (G n).1 := fun n =>
    (Classical.choose_spec (stepE n (G n).1 (G n).2)).2
  obtain ⟨f, hf, hfc⟩ := infra_83_arrow_of_model_chain_seq (K := K)
    (M := (P.scheme.asSystem hμ Y).obj PUnit.unit) (N := (P.scheme.asSystem hμ V).obj PUnit.unit)
    (K.strong_mem_cod _ ((e 0).onVertex_strong PUnit.unit))
    (K.strong_mem_cod _ (g₀.onVertex_strong PUnit.unit))
    (fun n => (P.scheme.asSystem hμ (A n)).obj PUnit.unit)
    (fun n => K.strong_mem_dom _ ((e n).onVertex_strong PUnit.unit))
    (fun n => (s n).onVertex PUnit.unit) (fun n => (e n).onVertex PUnit.unit)
    (fun n => (e n).onVertex_strong PUnit.unit)
    (fun n => congrArg (fun a => SystemArrow.onVertex a PUnit.unit) (hes n))
    hcover (fun n => (G n).1.onVertex PUnit.unit) (fun n => (G n).1.onVertex_strong PUnit.unit)
    (fun n => congrArg (fun a => SystemArrow.onVertex a PUnit.unit) (hGs n))
  let F : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y) (P.scheme.asSystem hμ V) :=
    ⟨fun _ => f, fun _ => hf, fun h => h.elim⟩
  have hF : ∀ n, SystemArrow.comp (e n) F = (G n).1 := by
    intro n
    show SystemArrow.mk _ _ _ = SystemArrow.mk _ _ _
    congr 1
    funext v
    exact hfc n
  exact ⟨F, hF 0, fun n => by rw [hF n]; exact (G n).2⟩
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **Template arrow from a dominated chain with an invariant (proved).** As
`infra_83_template_arrow_of_chain`, but the step realizations are only required along arrows
satisfying an invariant `Inv` that holds for every Prop 7.5(1) first-step arrow over `X`
carrying `m` to `b'` and is re-established by each step. This is the form the paper's
nested-list argument supplies (realize each list over the previous assignment). -/
theorem infra_83_template_arrow_of_chain_inv (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) (X Y V : P.scheme.Object μ hμ) (A : ℕ → P.scheme.Object μ hμ)
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
    (a : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ (A 0)))
    (s : ∀ n, SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A n))
      (P.scheme.asSystem hμ (A (n + 1))))
    (e : ∀ n, SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A n)) (P.scheme.asSystem hμ Y))
    (hae : SystemArrow.comp a (e 0) = incl)
    (hes : ∀ n, SystemArrow.comp (s n) (e (n + 1)) = e n)
    (hcover : ∀ x : ((P.scheme.asSystem hμ Y).obj PUnit.unit).carrier,
      ∃ n y, (e n).onVertex PUnit.unit y = x)
    {bIdx : Type u} (m : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ (A 0)))
    (mk : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y))
    (hm : ∀ i, (e 0).mapOcc (m i) = mk i) (hbc : #bIdx < μ)
    (hDm : AllDominated a trivial bIdx m)
    {cIdx : ℕ → Type u}
    (c : ∀ n, cIdx n → Occurrence K oneVertexShape (P.scheme.asSystem hμ (A (n + 1))))
    (hc : ∀ n, #(cIdx n) < μ)
    (hD : ∀ n, AllDominated (s n) trivial (cIdx n) (c n))
    (Inv : ∀ n, SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A n))
      (P.scheme.asSystem hμ V) → Prop)
    (hreal : ∀ n (g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A n))
        (P.scheme.asSystem hμ V)), Inv n g →
      ∃ c' : cIdx n → Occurrence K oneVertexShape (P.scheme.asSystem hμ V),
        SameGaloisType (asTuple (s n) trivial (c n)) (asTuple g trivial c')
          (Equiv.refl _) (Equiv.refl _) ∧
        ∀ g' : SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A (n + 1)))
            (P.scheme.asSystem hμ V),
          SystemArrow.comp (s n) g' = g → (∀ i, g'.mapOcc (c n i) = c' i) → Inv (n + 1) g')
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ V))
    (b' : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ V))
    (hS : SameGaloisType (asTuple a trivial m) (asTuple f trivial b')
      (Equiv.refl _) (Equiv.refl _))
    (hInv0 : ∀ g₀ : SystemArrow K oneVertexShape (P.scheme.asSystem hμ (A 0))
        (P.scheme.asSystem hμ V),
      SystemArrow.comp a g₀ = f → (∀ i, g₀.mapOcc (m i) = b' i) → Inv 0 g₀) :
    ∃ h : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y) (P.scheme.asSystem hμ V),
      SystemArrow.comp incl h = f ∧ ∀ i, h.mapOcc (mk i) = b' i := by
  obtain ⟨g₀, -, hg₀, hg₀m⟩ := infra_75_embed hμ X (A 0) V a trivial f trivial m b' hbc hS hDm
  have hg₀m' : ∀ i, g₀.mapOcc (m i) = b' i := fun i => by
    apply Sigma.ext
    · exact Subsingleton.elim _ _
    · exact heq_of_eq (hg₀m i)
  obtain ⟨F, hF, -⟩ := infra_83_arrow_of_dominated_chain_inv P hμ Y V A s e hes hcover c hc hD
    Inv hreal g₀ (hInv0 g₀ hg₀ hg₀m')
  refine ⟨F, ?_, fun i => ?_⟩
  · rw [← hae, SystemArrow.comp_assoc, hF, hg₀]
  · rw [← hm i, ← SystemArrow.mapOcc_comp, hF]
    apply Sigma.ext
    · exact Subsingleton.elim _ _
    · exact heq_of_eq (hg₀m i)
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **Prop 7.5(1) along one chosen tower (proved): constructive primeness needs isolation only
on the stages of a single exhausting tower.** If `Y` is exhausted by a countable tower of small
strong submodels `j n : M n → Y` (with `b` inside `M 0`) and, for every `n`, the joint tuple
`(b, M n)` is isolated relative to `b` over `X`, then `Y` maps over `X` into every `N`
realizing `tp(b/X)`, sending `b` to `b'`. This is `infra_75_embed` with `AllDominated` replaced
by isolation on the stages of the given tower — the paper's arity removal: choose the stages as
nested lists of bounded per-entry width, whose isolation comes from bounded-arity matches. -/
theorem infra_83_embed_of_tower
    {P : SingleModelData K} {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (X Y N : P.scheme.Object μ hμ)
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
    (hincl : P.scheme.permitted (X := X) (Y := Y) incl)
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ N))
    (hf : P.scheme.permitted (X := X) (Y := N) f)
    {bIdx : Type u}
    (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y))
    (b' : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ N))
    (hb : #bIdx < μ)
    (hGalB : SameGaloisType (asTuple incl hincl b) (asTuple f hf b')
      (Equiv.refl bIdx) (Equiv.refl bIdx))
    (M : ℕ → Model K.τ) (j : ∀ n, Language.Embedding K.τ (M n).carrier Y.model.carrier)
    (hj : ∀ n, K.Strong (j n)) (hMc : ∀ n, Model.card (M n) < μ)
    (hmono : ∀ n x, ∃ y, j (n + 1) y = j n x) (hcov : ∀ y, ∃ n x, j n x = y)
    (hd : ∀ i, ∃ x, j 0 x = (b i).2)
    (hIsoT : ∀ n, IsRelativelyIsolated (uIdx := bIdx) (cIdx := (M n).carrier)
      (asTuple incl hincl (seqJoint b (fun x => Y.occ (j n x))))
      (Equiv.refl (bIdx ⊕ (M n).carrier))) :
    ∃ g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y) (P.scheme.asSystem hμ N),
      P.scheme.permitted (X := Y) (Y := N) g ∧
      SystemArrow.comp incl g = f ∧
      ∀ i, g.onVertex (b i).1 (b i).2 = (b' i).2 := by
  classical
  choose ιS hιS using hmono
  have hIso0 := hIsoT 0
  obtain ⟨h0, hh0, hGal0⟩ :=
    infra_75_stage0 hμ incl hincl f hf b b' hGalB (j 0) (hj 0) (hMc 0) hb hIso0
  let Stage (n : ℕ) :=
    { p : Language.Embedding K.τ (M n).carrier N.model.carrier //
      K.Strong p ∧
      SameGaloisType
        (asTuple incl hincl (seqJoint b (fun x => Y.occ (j n x))))
        (asTuple f hf (seqJoint b' (fun x => N.occ (p x))))
        (Equiv.refl (bIdx ⊕ (M n).carrier)) (Equiv.refl (bIdx ⊕ (M n).carrier)) }
  have hstep : ∀ n (prev : Stage n), ∃ s : Stage (n + 1), ∀ x, s.1 (ιS n x) = prev.1 x := by
    intro n prev
    have hIso := hIsoT (n + 1)
    have hγ : #(bIdx ⊕ (M n).carrier) < μ :=
      infra_75_sum_lt (P.aleph0_le hμ) hb (by simpa [Model.card] using hMc n)
    obtain ⟨h', hh', hGal', hext⟩ :=
      infra_75_tower_step hμ incl hincl f hf b b' hGalB (j n) (hj n) (j (n + 1)) (hj (n + 1))
        (hMc n) (hMc (n + 1)) (ιS n) (hιS n) prev.1 hγ hb prev.2.2 hIso
    exact ⟨⟨h', hh', hGal'⟩, hext⟩
  let seq : ∀ n, Stage n := fun n =>
    Nat.rec (motive := fun n => Stage n) ⟨h0, hh0, hGal0⟩
      (fun n prev => Classical.choose (hstep n prev)) n
  have hseq : ∀ n x, (seq (n + 1)).1 (ιS n x) = (seq n).1 x :=
    fun n => Classical.choose_spec (hstep n (seq n))
  have hcoh : ∀ n x y, j (n + 1) y = j n x → (seq (n + 1)).1 y = (seq n).1 x := by
    intro n x y hxy
    have hy : y = ιS n x := (j (n + 1)).injective (hxy.trans (hιS n x).symm)
    rw [hy]
    exact hseq n x
  obtain ⟨F, hF, hFj⟩ := exists_strong_of_nat_exhaustion Y.mem N.mem M j hj
    (fun n x => ⟨ιS n x, hιS n x⟩) hcov (fun n => (seq n).1) (fun n => (seq n).2.1) hcoh
  refine ⟨oneVertexArrow F hF, trivial, ?_, ?_⟩
  · apply SystemArrow.ext
    intro v
    ext a
    have hv : v = PUnit.unit := Subsingleton.elim _ _
    have hunit : incl.onVertex v a = incl.onVertex PUnit.unit a :=
      infra_75_onVertex_eq_unit incl hv a
    have funit : f.onVertex v a = f.onVertex PUnit.unit a :=
      infra_75_onVertex_eq_unit f hv a
    obtain ⟨n, x, hx⟩ := hcov (incl.onVertex PUnit.unit a)
    have hidx : #(bIdx ⊕ (M n).carrier) < μ :=
      infra_75_sum_lt (P.aleph0_le hμ) hb (by simpa [Model.card] using hMc n)
    have hi : (seqJoint b (fun y => Y.occ (j n y)) (Sum.inr x)).2 =
        incl.onVertex PUnit.unit a := by
      have hseq : (seqJoint b (fun y => Y.occ (j n y)) (Sum.inr x)).2 = j n x := rfl
      exact hseq.trans hx
    have hfix := infra_75_fixes_carrier incl hincl f hf
      (seqJoint b (fun y => Y.occ (j n y)))
      (seqJoint b' (fun y => N.occ ((seq n).1 y))) (seq n).2.2 (i := Sum.inr x) hi
    have hFx : F (j n x) = (seq n).1 x := hFj n x
    change F (incl.onVertex v a) = f.onVertex v a
    rw [hunit, funit, ← hx, hFx]
    exact hfix
  · intro i
    obtain ⟨x, hx⟩ := hd i
    have hidx : #(bIdx ⊕ (M 0).carrier) < μ :=
      infra_75_sum_lt (P.aleph0_le hμ) hb (by simpa [Model.card] using hMc 0)
    have hij : (seqJoint b (fun y => Y.occ (j 0 y)) (Sum.inl i)).2 =
        (seqJoint b (fun y => Y.occ (j 0 y)) (Sum.inr x)).2 := by
      have hL : (seqJoint b (fun y => Y.occ (j 0 y)) (Sum.inl i)).2 = (b i).2 := rfl
      have hR : (seqJoint b (fun y => Y.occ (j 0 y)) (Sum.inr x)).2 = j 0 x := rfl
      exact hL.trans ((hx.symm).trans hR.symm)
    have heq := infra_75_preserves_eq incl hincl f hf
      (seqJoint b (fun y => Y.occ (j 0 y)))
      (seqJoint b' (fun y => N.occ ((seq 0).1 y))) (seq 0).2.2 hidx hij
    have hFx : F (j 0 x) = (seq 0).1 x := hFj 0 x
    change (oneVertexArrow (hM := Y.mem) (hN := N.mem) F hF).onVertex (b i).1 (b i).2 = (b' i).2
    have hv : (b i).1 = PUnit.unit := Subsingleton.elim _ _
    have hcar := infra_75_onVertex_eq_unit
      (oneVertexArrow (hM := Y.mem) (hN := N.mem) F hF) hv (b i).2
    rw [hcar]
    change F (b i).2 = (b' i).2
    have hbcar : (b i).2 = j 0 x := hx.symm
    rw [hbcar, hFx]
    have hb' : (seqJoint b' (fun y => N.occ ((seq 0).1 y)) (Sum.inl i)).2 = (b' i).2 := by
      simp [seqJoint]
    have himg : (seqJoint b' (fun y => N.occ ((seq 0).1 y)) (Sum.inr x)).2 = (seq 0).1 x := by
      have hocc : (N.occ ((seq 0).1 x)).2 = (seq 0).1 x := rfl
      simp [seqJoint, hocc]
      rfl
    rw [← himg, ← hb', heq]

end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **All-domination from isolation along one tower (proved).** At a closed level, a finite mark
`b` of `X ≤ Y` is all-dominated as soon as `Y` has one exhausting countable tower of small strong
submodels `M n` (with `b` in `M 0`) such that each `(b, M n)` is isolated relative to `b` over
`X`: `infra_83_embed_of_tower` gives the primeness arrows and
`infra_83_dominated_of_primeness_at` converts them. So arity removal for the template reduces to
choosing such a tower in `Y_I` (nested bounded-width lists) and proving isolation of its
stages. -/
theorem infra_83_dominated_of_tower_at (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ infra_78_closedTail P ∩ infra_615_closed P) {X Y : P.scheme.Object μ hμ.1.1}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y))
    {bIdx : Type u} [Finite bIdx]
    (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y))
    (M : ℕ → Model K.τ) (j : ∀ n, Language.Embedding K.τ (M n).carrier Y.model.carrier)
    (hj : ∀ n, K.Strong (j n)) (hMc : ∀ n, Model.card (M n) < μ)
    (hmono : ∀ n x, ∃ y, j (n + 1) y = j n x) (hcov : ∀ y, ∃ n x, j n x = y)
    (hd : ∀ i, ∃ x, j 0 x = (b i).2)
    (hIsoT : ∀ n, IsRelativelyIsolated (uIdx := bIdx) (cIdx := (M n).carrier)
      (asTuple incl trivial (seqJoint b (fun x => Y.occ (j n x))))
      (Equiv.refl (bIdx ⊕ (M n).carrier))) :
    AllDominated incl trivial bIdx b := by
  refine infra_83_dominated_of_primeness_at P hμ incl b (fun V inclV b' _ hS => ?_)
  obtain ⟨h, -, hh, hb⟩ := infra_83_embed_of_tower hμ.1.1 X Y V incl trivial inclV trivial b b'
    ((Cardinal.lt_aleph0_of_finite _).trans (P.aleph0_lt hμ.1.1)) hS M j hj hMc hmono hcov hd hIsoT
  refine ⟨h, hh, fun i => ?_⟩
  apply Sigma.ext
  · exact Subsingleton.elim _ _
  · exact heq_of_eq (hb i)
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **`full_single` from realization + one isolated tower per level (proved reduction).**
Lemma 8.3 follows once, at each closed well-ordered level, the template mark realizes the
prescription and `Y_I` has one exhausting countable tower of small strong submodels containing
the mark whose stages are isolated relative to the mark over `X_I`
(`infra_83_dominated_of_tower_at` + `infra_83_full_single_of_dominated` assembly). Remaining
arity-removal content: such a tower of nested bounded-width lists and the isolation of its
stages from bounded-arity matches. -/
theorem infra_83_full_single_of_towers (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))),
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P),
          (∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hI.2.1 (X I hI.2.1)).idx,
            SameGaloisType (asTuple (incl I hI.2.1) trivial
              (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down))
              (Pr.assign hI.2.1 (X I hI.2.1)) realEq (Equiv.refl _)) ∧
          ∃ (M : ℕ → Model K.τ)
            (j : ∀ n, Language.Embedding K.τ (M n).carrier (Y I hI.2.1).model.carrier),
            (∀ n, K.Strong (j n)) ∧ (∀ n, Model.card (M n) < #I) ∧
            (∀ n x, ∃ y, j (n + 1) y = j n x) ∧ (∀ y, ∃ n x, j n x = y) ∧
            (∀ a : ULift.{u} (Fin Pr.n), ∃ x, j 0 x = (mk I hI.2.1 a.down).2) ∧
            ∀ n, IsRelativelyIsolated (uIdx := ULift.{u} (Fin Pr.n)) (cIdx := (M n).carrier)
              (asTuple (incl I hI.2.1) trivial
                (seqJoint (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down)
                  (fun x => (Y I hI.2.1).occ (j n x))))
              (Equiv.refl (ULift.{u} (Fin Pr.n) ⊕ (M n).carrier))) →
      Lemma83Conclusion P.scheme Pr := by
  obtain ⟨F, X, Y, eX, eY, incl, mk, hincl, harr⟩ := infra_83_pair_template_clauses P Pr
  refine ⟨X, Y, incl, mk, fun hS => ?_⟩
  refine infra_83_conclusion_of_marked_values_idx P Pr F X Y eX eY incl mk hincl harr _
    (infra_83_closed_tail P) (fun I _ _ _ hI => ?_)
  obtain ⟨⟨realEq, hr⟩, M, j, hj, hMc, hmono, hcov, hd, hIso⟩ := hS I hI
  exact ⟨ULift.{u} (Fin Pr.n), Equiv.refl _, realEq, hr,
    infra_83_dominated_of_tower_at P hI (incl I hI.2.1) _ M j hj hMc hmono hcov hd hIso⟩
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 3200000 in
/-- **All-domination from bounded-arity matches of the stages of one tower (proved).** At a
closed level `μ`, a finite mark `b` of `X ≤ Y` is all-dominated once `Y` has an exhausting
countable tower of small strong submodels `M n ∋ b` such that each stage list `(b, M n)` has a
sample match in the sense of `infra_83_isolation_of_matched_tuple` (an embedding `toA` of `X`
into a sample base `A ≤ U` at a closed level `l ≥ μ`, `μ` retractions almost fixing `A`, an
image `dU` of the list whose retraction images land in `toA[X]`, the type of the list over `X`
equal to the restriction of `tp(dU/A)`, and `tp(dU/A)` isolated relative to its mark part).
This is the paper's arity removal: the stages are nested lists, and only their (bounded-width)
matches are required. -/
theorem infra_83_dominated_of_tower_matches_at (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ infra_78_closedTail P ∩ infra_615_closed P) {X Y : P.scheme.Object μ hμ.1.1}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y))
    {bIdx : Type u} [Finite bIdx]
    (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y))
    (M : ℕ → Model K.τ) (j : ∀ n, Language.Embedding K.τ (M n).carrier Y.model.carrier)
    (hj : ∀ n, K.Strong (j n)) (hMc : ∀ n, Model.card (M n) < μ)
    (hmono : ∀ n x, ∃ y, j (n + 1) y = j n x) (hcov : ∀ y, ∃ n x, j n x = y)
    (hd : ∀ i, ∃ x, j 0 x = (b i).2)
    (hmatch : ∀ n, ∃ (l : Cardinal.{u}) (hlC : l ∈ infra_615_closed P)
      (_ : l ∈ infra_78_closedTail P) (_ : μ ≤ l)
      (A U : P.scheme.Object l hlC.1)
      (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hμ.2.1 X)
        (P.scheme.asSystem hlC.1 A))
      (inclS : SystemArrow K oneVertexShape (P.scheme.asSystem hlC.1 A)
        (P.scheme.asSystem hlC.1 U))
      (ι : Type u) (r : ι → SystemArrow K oneVertexShape
        (P.scheme.asSystem hlC.1 U) (P.scheme.asSystem hlC.1 A))
      (_ : #ι = μ)
      (_ : ∀ a : Occurrence K oneVertexShape (P.scheme.asSystem hlC.1 A),
        Finite {i : ι // (r i).onVertex a.1 (inclS.onVertex a.1 a.2) ≠ a.2})
      (dU : bIdx ⊕ (M n).carrier → Occurrence K oneVertexShape (P.scheme.asSystem hlC.1 U)),
      (∀ i s, ∃ y, toA.onVertex (dU s).1 y = (r i).onVertex (dU s).1 (dU s).2) ∧
      SameGaloisType (asTuple incl trivial (seqJoint b (fun x => Y.occ (j n x))))
        ((asTuple inclS trivial dU).restrict toA trivial) (Equiv.refl _) (Equiv.refl _) ∧
      IsRelativelyIsolated (uIdx := bIdx) (cIdx := (M n).carrier) (asTuple inclS trivial dU)
        (Equiv.refl _)) :
    AllDominated incl trivial bIdx b := by
  refine infra_83_dominated_of_tower_at P hμ incl b M j hj hMc hmono hcov hd (fun n => ?_)
  obtain ⟨l, hlC, hlT, hμl, A, U, toA, inclS, ι, r, hιcard, halmost, dU, himg, hExt, hIso⟩ :=
    hmatch n
  have hsz : #(bIdx ⊕ (M n).carrier) < μ :=
    infra_75_sum_lt (P.aleph0_le hμ.1.1)
      ((Cardinal.lt_aleph0_of_finite _).trans (P.aleph0_lt hμ.1.1))
      (by simpa [Model.card] using hMc n)
  exact infra_83_isolation_of_matched_tuple P hμ.2 hlC hμ.1 hlT hμl A U X Y toA trivial inclS
    trivial incl trivial r hιcard halmost (seqJoint b (fun x => Y.occ (j n x))) dU hsz himg hExt
    hIso
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **All-domination from isolation on small strong submodels holding the mark (proved).** At a
closed level, a finite mark `b` of `X ≤ Y` is all-dominated if for every small strong submodel
`j : M → Y` containing `b`, the list `(b, M)` is isolated relative to `b` over `X`. The tower is
supplied by `exists_strong_tower` (countable cofinality of the level), so no tower bookkeeping
remains: only isolation (e.g. from sample matches) of small strong pieces holding the mark. -/
theorem infra_83_dominated_of_small_pieces_at (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ infra_78_closedTail P ∩ infra_615_closed P) {X Y : P.scheme.Object μ hμ.1.1}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y))
    {bIdx : Type u} [Finite bIdx]
    (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y))
    (hIsoS : ∀ (M : Model K.τ) (j : Language.Embedding K.τ M.carrier Y.model.carrier),
      K.Strong j → Model.card M < μ → (∀ i, ∃ x, j x = (b i).2) →
      IsRelativelyIsolated (uIdx := bIdx) (cIdx := M.carrier)
        (asTuple incl trivial (seqJoint b (fun x => Y.occ (j x))))
        (Equiv.refl (bIdx ⊕ M.carrier))) :
    AllDominated incl trivial bIdx b := by
  have hb : #bIdx < μ := (Cardinal.lt_aleph0_of_finite _).trans (P.aleph0_lt hμ.1.1)
  obtain ⟨M, j, hj, hMc, hmono, hcov, hd⟩ :=
    exists_strong_tower Y.mem (P.aleph0_le hμ.1.1) hμ.1.1.1.working.countableCof
      (P.ls_lt hμ.1.1) Y.card (fun i => (b i).2) hb
  refine infra_83_dominated_of_tower_at P hμ incl b M j hj hMc hmono hcov hd (fun n => ?_)
  have hbn : ∀ i, ∃ x, j n x = (b i).2 := by
    intro i
    obtain ⟨x, hx⟩ := hd i
    induction n with
    | zero => exact ⟨x, hx⟩
    | succ n ih =>
      obtain ⟨x', hx'⟩ := ih
      obtain ⟨y, hy⟩ := hmono n x'
      exact ⟨y, hy.trans hx'⟩
  exact hIsoS (M n) (j n) (hj n) (hMc n) hbn
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **All-domination iff isolation of small strong pieces holding the mark (proved).** The
hypothesis of `infra_83_dominated_of_small_pieces_at` loses nothing: conversely, all-domination
gives isolation of every small list, in particular of `(b, M)` for small strong `M ∋ b`. -/
theorem infra_83_dominated_iff_small_pieces_at (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ infra_78_closedTail P ∩ infra_615_closed P) {X Y : P.scheme.Object μ hμ.1.1}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y))
    {bIdx : Type u} [Finite bIdx]
    (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y)) :
    AllDominated incl trivial bIdx b ↔
    ∀ (M : Model K.τ) (j : Language.Embedding K.τ M.carrier Y.model.carrier),
      K.Strong j → Model.card M < μ → (∀ i, ∃ x, j x = (b i).2) →
      IsRelativelyIsolated (uIdx := bIdx) (cIdx := M.carrier)
        (asTuple incl trivial (seqJoint b (fun x => Y.occ (j x))))
        (Equiv.refl (bIdx ⊕ M.carrier)) :=
  ⟨fun hD M j _ hMc _ => hD M.carrier (fun x => Y.occ (j x)) (by simpa [Model.card] using hMc),
    infra_83_dominated_of_small_pieces_at P hμ incl b⟩
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **`full_single` from realization + isolation of small strong pieces (proved reduction).**
Lemma 8.3 follows once, at each closed well-ordered level, the template mark realizes the
prescription and every small strong submodel `M ≤ Y_I` holding the mark has `(mk, M)` isolated
relative to `mk` over `X_I` (exact, by `infra_83_dominated_iff_small_pieces_at`). -/
theorem infra_83_full_single_of_small_pieces (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))),
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P),
          (∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hI.2.1 (X I hI.2.1)).idx,
            SameGaloisType (asTuple (incl I hI.2.1) trivial
              (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down))
              (Pr.assign hI.2.1 (X I hI.2.1)) realEq (Equiv.refl _)) ∧
          ∀ (M : Model K.τ) (j : Language.Embedding K.τ M.carrier (Y I hI.2.1).model.carrier),
            K.Strong j → Model.card M < #I →
            (∀ a : ULift.{u} (Fin Pr.n), ∃ x, j x = (mk I hI.2.1 a.down).2) →
            IsRelativelyIsolated (uIdx := ULift.{u} (Fin Pr.n)) (cIdx := M.carrier)
              (asTuple (incl I hI.2.1) trivial
                (seqJoint (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down)
                  (fun x => (Y I hI.2.1).occ (j x))))
              (Equiv.refl (ULift.{u} (Fin Pr.n) ⊕ M.carrier))) →
      Lemma83Conclusion P.scheme Pr := by
  obtain ⟨F, X, Y, eX, eY, incl, mk, hincl, harr⟩ := infra_83_pair_template_clauses P Pr
  refine ⟨X, Y, incl, mk, fun hS => ?_⟩
  refine infra_83_conclusion_of_marked_values_idx P Pr F X Y eX eY incl mk hincl harr _
    (infra_83_closed_tail P) (fun I _ _ _ hI => ?_)
  obtain ⟨⟨realEq, hr⟩, hIso⟩ := hS I hI
  exact ⟨ULift.{u} (Fin Pr.n), Equiv.refl _, realEq, hr,
    infra_83_dominated_of_small_pieces_at P hI (incl I hI.2.1) _ hIso⟩
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **A Galois match as one common strong amalgam (proved).** A same-Galois-type match of
`v1` (over `incl : X → Y`) and `v2` (over `f : X → N`) gives strong `g0 : Y → T`, `g1 : N → T`
agreeing on the matched coordinates and over `X`. -/
theorem infra_83_galois_common {P : SingleModelData K} {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible}
    {X Y N : P.scheme.Object μ hμ} {ι : Type u}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
    (hincl : P.scheme.permitted (X := X) (Y := Y) incl)
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ N))
    (hf : P.scheme.permitted (X := X) (Y := N) f)
    (v1 : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y))
    (v2 : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ N))
    (h : SameGaloisType (asTuple incl hincl v1) (asTuple f hf v2)
      (Equiv.refl ι) (Equiv.refl ι)) :
    ∃ (T : Model K.τ) (g0 : Language.Embedding K.τ Y.model.carrier T.carrier)
      (g1 : Language.Embedding K.τ N.model.carrier T.carrier),
      K.Strong g0 ∧ K.Strong g1 ∧ (∀ k, g0 (v1 k).2 = g1 (v2 k).2) ∧
      ∀ a, g0 (incl.onVertex PUnit.unit a) = g1 (f.onVertex PUnit.unit a) := by
  rcases h with ⟨_, _, top, f1, f2, _, _, hcomm, hval⟩
  let v0 : oneVertexShape.Vertex := PUnit.unit
  refine ⟨_, f1.onVertex v0, f2.onVertex v0, f1.onVertex_strong v0, f2.onVertex_strong v0,
    fun k => ?_, fun a => DFunLike.congr_fun (hcomm v0) a⟩
  have hv := hval k
  obtain ⟨_, hsnd⟩ := Sigma.ext_iff.mp hv
  have hEqv := eq_of_heq hsnd
  have hEL := infra_75_onVertex_eq_unit
    (v := ((asTuple incl hincl v1).val ((Equiv.refl ι).symm k)).1)
    f1 (Subsingleton.elim _ _)
    ((asTuple incl hincl v1).val ((Equiv.refl ι).symm k)).2
  have hER := infra_75_onVertex_eq_unit
    (v := ((asTuple f hf v2).val ((Equiv.refl ι).symm k)).1)
    f2 (Subsingleton.elim _ _)
    ((asTuple f hf v2).val ((Equiv.refl ι).symm k)).2
  exact hEL.symm.trans (hEqv.trans hER)

/-- **Strong restriction of a list match to a witness model (proved).** If a list `s` of `Y`
is Galois-matched (together with `b`, over `X`) by `s'` in `N`, and a strong submodel
`w : W → Y` lies inside the list (`s (φ a) = w a`), then `a ↦ s' (φ a)` is a strong embedding
`W → N`. This is how the list-based tower gets strongness: from the common strong amalgam of
the Galois match, by coherence. -/
theorem infra_83_witness_strong {P : SingleModelData K} {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible}
    {X Y N : P.scheme.Object μ hμ}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
    (hincl : P.scheme.permitted (X := X) (Y := Y) incl)
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ N))
    (hf : P.scheme.permitted (X := X) (Y := N) f)
    {bIdx δ : Type u}
    (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y))
    (b' : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ N))
    (s : δ → Y.model.carrier) (s' : δ → N.model.carrier)
    (h : SameGaloisType
      (asTuple incl hincl (seqJoint b (fun k => Y.occ (s k))))
      (asTuple f hf (seqJoint b' (fun k => N.occ (s' k))))
      (Equiv.refl (bIdx ⊕ δ)) (Equiv.refl (bIdx ⊕ δ)))
    {W : Model K.τ} (w : Language.Embedding K.τ W.carrier Y.model.carrier) (hw : K.Strong w)
    (φ : W.carrier → δ) (hφ : ∀ a, s (φ a) = w a) :
    ∃ G : Language.Embedding K.τ W.carrier N.model.carrier, K.Strong G ∧ ∀ a, G a = s' (φ a) := by
  obtain ⟨T, g0, g1, hg0, hg1, hk, -⟩ := infra_83_galois_common incl hincl f hf _ _ h
  have hmap : ∀ k, g0 (s k) = g1 (s' k) := fun k => hk (Sum.inr k)
  have himg : ∀ a, ∃ y, g1 y = (g0.comp w) a := fun a =>
    ⟨s' (φ a), by rw [Language.Embedding.comp_apply, ← hφ a, hmap]⟩
  refine ⟨factorEmbedding (g0.comp w) g1 himg,
    strong_factorEmbedding (g0.comp w) g1 (K.strong_trans w g0 hw hg0) hg1 himg, fun a => ?_⟩
  apply g1.injective
  rw [factorEmbedding_apply, Language.Embedding.comp_apply, ← hφ a, hmap]
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 3200000 in
/-- **List-based tower, realizations (proved).** Given nested small lists `s n` of `Y` (each
entry of `s n` reappears in `s (n+1)`) with every `(b, s n)` isolated relative to `b` over
`X`, and `N` realizing `tp(b/X)` by `b'` over `f`, there are realizations `s' n` in `N` with
`(b, s n) ~ (b', s' n)` over `X` for every `n`, consistent along the nesting. Each step is
`infra_75_place` (Prop 7.5's one-list placement) applied to the previous list. No strong
submodel stages are needed, so the lists may be chosen of bounded per-entry width. -/
theorem infra_83_list_realizations {P : SingleModelData K} {μ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) {X Y N : P.scheme.Object μ hμ}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
    (hincl : P.scheme.permitted (X := X) (Y := Y) incl)
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ N))
    (hf : P.scheme.permitted (X := X) (Y := N) f)
    {bIdx : Type u}
    (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y))
    (b' : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ N))
    (hb : #bIdx < μ)
    (hGalB : SameGaloisType (asTuple incl hincl b) (asTuple f hf b')
      (Equiv.refl bIdx) (Equiv.refl bIdx))
    {δ : ℕ → Type u} (s : ∀ n, δ n → Y.model.carrier) (hδ : ∀ n, #(δ n) < μ)
    (hIso : ∀ n, IsRelativelyIsolated (uIdx := bIdx) (cIdx := δ n)
      (asTuple incl hincl (seqJoint b (fun k => Y.occ (s n k))))
      (Equiv.refl (bIdx ⊕ δ n))) :
    ∃ s' : ∀ n, δ n → N.model.carrier,
      (∀ n, SameGaloisType
        (asTuple incl hincl (seqJoint b (fun k => Y.occ (s n k))))
        (asTuple f hf (seqJoint b' (fun k => N.occ (s' n k))))
        (Equiv.refl (bIdx ⊕ δ n)) (Equiv.refl (bIdx ⊕ δ n))) ∧
      ∀ n k k', s (n + 1) k' = s n k → s' (n + 1) k' = s' n k := by
  classical
  let Stage (n : ℕ) :=
    { p : δ n → N.model.carrier //
      SameGaloisType
        (asTuple incl hincl (seqJoint b (fun k => Y.occ (s n k))))
        (asTuple f hf (seqJoint b' (fun k => N.occ (p k))))
        (Equiv.refl (bIdx ⊕ δ n)) (Equiv.refl (bIdx ⊕ δ n)) }
  have h0 : Nonempty (Stage 0) := by
    have hγ : #(bIdx ⊕ PEmpty.{u + 1}) < μ :=
      infra_75_sum_lt (P.aleph0_le hμ) hb (by simp; exact (P.aleph0_lt hμ).trans_le' (by simp))
    obtain ⟨s', hGalS, -⟩ :=
      infra_75_place hμ incl hincl f hf b b' (fun e : PEmpty.{u + 1} => e.elim)
        (fun e : PEmpty.{u + 1} => e.elim) (s 0) hγ (hδ 0) hGalB
        (infra_75_galois_pad_empty incl hincl f hf b b' hGalB) (hIso 0)
    exact ⟨⟨s', hGalS⟩⟩
  have hstep : ∀ n (prev : Stage n), ∃ nx : Stage (n + 1),
      ∀ k k', s (n + 1) k' = s n k → nx.1 k' = prev.1 k := by
    intro n prev
    have hγ : #(bIdx ⊕ δ n) < μ := infra_75_sum_lt (P.aleph0_le hμ) hb (hδ n)
    obtain ⟨s', hGalS, hover, -⟩ :=
      infra_75_place hμ incl hincl f hf b b' (s n) prev.1 (s (n + 1)) hγ (hδ (n + 1)) hGalB
        prev.2 (hIso (n + 1))
    exact ⟨⟨s', hGalS⟩, fun k k' hk => hover k' (Sum.inr k) hk⟩
  let seq : ∀ n, Stage n := fun n =>
    Nat.rec (motive := fun n => Stage n) (Classical.choice h0)
      (fun n prev => Classical.choose (hstep n prev)) n
  exact ⟨fun n => (seq n).1, fun n => (seq n).2,
    fun n => Classical.choose_spec (hstep n (seq n))⟩
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 3200000 in
/-- **Prop 7.5(1) from nested isolated lists and witness models (proved): the list-based
tower.** Let `Y` be covered by a directed family `𝒮` of strong substructures ("witness
models"), each contained in one of the nested small lists `s n` of `Y` (entries of `s n`
reappear in `s (n+1)`), with every `(b, s n)` isolated relative to `b` over `X`. Then `Y` maps
over `X` into every `N` realizing `tp(b/X)` by `b'`, sending `b` to `b'`. The map is defined
element-wise from the consistent realizations of `infra_83_list_realizations`; its restriction
to each witness model is strong (`infra_83_witness_strong`), and the pieces glue strongly by
`infra_83_arrow_of_substructure_cover`. Unlike `infra_83_embed_of_tower`, isolation is required
only for the lists, which may be chosen of bounded per-entry width. -/
theorem infra_83_embed_of_lists {P : SingleModelData K} {μ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) (X Y N : P.scheme.Object μ hμ)
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
    (hincl : P.scheme.permitted (X := X) (Y := Y) incl)
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ N))
    (hf : P.scheme.permitted (X := X) (Y := N) f)
    {bIdx : Type u}
    (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y))
    (b' : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hμ N))
    (hb : #bIdx < μ)
    (hGalB : SameGaloisType (asTuple incl hincl b) (asTuple f hf b')
      (Equiv.refl bIdx) (Equiv.refl bIdx))
    {δ : ℕ → Type u} (s : ∀ n, δ n → Y.model.carrier) (hδ : ∀ n, #(δ n) < μ)
    (hnest : ∀ n k, ∃ k', s (n + 1) k' = s n k)
    (hIso : ∀ n, IsRelativelyIsolated (uIdx := bIdx) (cIdx := δ n)
      (asTuple incl hincl (seqJoint b (fun k => Y.occ (s n k))))
      (Equiv.refl (bIdx ⊕ δ n)))
    (𝒮 : Set (K.τ.Substructure Y.model.carrier)) (hne : 𝒮.Nonempty)
    (hdir : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, ∃ C ∈ 𝒮, A ≤ C ∧ B ≤ C)
    (hS : ∀ A ∈ 𝒮, K.Strong (M := subM83 A) (N := Y.model) A.subtype)
    (hcover : ∀ y : Y.model.carrier, ∃ A ∈ 𝒮, y ∈ A)
    (hlist : ∀ A ∈ 𝒮, ∃ n, ∀ y ∈ A, ∃ k, s n k = y) :
    ∃ g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y) (P.scheme.asSystem hμ N),
      P.scheme.permitted (X := Y) (Y := N) g ∧
      SystemArrow.comp incl g = f ∧
      ∀ i, g.onVertex (b i).1 (b i).2 = (b' i).2 := by
  classical
  obtain ⟨s', hG, hcons⟩ := infra_83_list_realizations hμ incl hincl f hf b b' hb hGalB s hδ hIso
  have hcard : ∀ n, #(bIdx ⊕ δ n) < μ := fun n => infra_75_sum_lt (P.aleph0_le hμ) hb (hδ n)
  have hpush : ∀ d n k, ∃ k'', s (n + d) k'' = s n k ∧ s' (n + d) k'' = s' n k := by
    intro d
    induction d with
    | zero => intro n k; exact ⟨k, rfl, rfl⟩
    | succ d ih =>
      intro n k
      obtain ⟨k1, h1, h1'⟩ := ih n k
      obtain ⟨k2, h2⟩ := hnest (n + d) k1
      exact ⟨k2, h2.trans h1, (hcons (n + d) k1 k2 h2).trans h1'⟩
  have hle : ∀ n d k k', s n k = s (n + d) k' → s' n k = s' (n + d) k' := by
    intro n d k k' hEq
    obtain ⟨k'', h1, h1'⟩ := hpush d n k
    have := infra_75_preserves_eq incl hincl f hf
      (seqJoint b (fun k => Y.occ (s (n + d) k))) (seqJoint b' (fun k => N.occ (s' (n + d) k)))
      (hG (n + d)) (hcard (n + d)) (i := Sum.inr k'') (j := Sum.inr k') (h1.trans hEq)
    exact h1'.symm.trans this
  have hwd : ∀ n k m k', s n k = s m k' → s' n k = s' m k' := by
    intro n k m k' hEq
    rcases le_total n m with hnm | hmn
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
      exact hle n d k k' hEq
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact (hle m d k' k hEq.symm).symm
  have hGA : ∀ A ∈ 𝒮, ∃ G : Language.Embedding K.τ A N.model.carrier,
      K.Strong (M := subM83 A) (N := N.model) G ∧
      ∀ (a : A) n k, s n k = (a : Y.model.carrier) → G a = s' n k := by
    intro A hA
    obtain ⟨n, hn⟩ := hlist A hA
    let φ : A → δ n := fun a => Classical.choose (hn a.1 a.2)
    have hφ : ∀ a : A, s n (φ a) = A.subtype a := fun a => Classical.choose_spec (hn a.1 a.2)
    obtain ⟨G, hGs, hGv⟩ := infra_83_witness_strong (W := subM83 A) incl hincl f hf b b' (s n)
      (s' n) (hG n) A.subtype (hS A hA) φ hφ
    exact ⟨G, hGs, fun a m k hk => (hGv a).trans (hwd n (φ a) m k ((hφ a).trans hk.symm))⟩
  choose gA hgA hgAv using hGA
  obtain ⟨Fm, hFm, hFmc⟩ := infra_83_arrow_of_substructure_cover Y.mem N.mem 𝒮 hne hdir hS
    hcover gA hgA (fun A hA B hB h => by
      ext a
      obtain ⟨n, hn⟩ := hlist A hA
      obtain ⟨k, hk⟩ := hn a.1 a.2
      rw [Language.Embedding.comp_apply, hgAv A hA a n k hk, hgAv B hB _ n k hk])
  have hval : ∀ n k, Fm (s n k) = s' n k := by
    intro n k
    obtain ⟨A, hA, hy⟩ := hcover (s n k)
    have := congrFun (congrArg DFunLike.coe (hFmc A hA)) ⟨s n k, hy⟩
    rw [Language.Embedding.comp_apply] at this
    exact this.trans (hgAv A hA ⟨s n k, hy⟩ n k rfl)
  have hin : ∀ y, ∃ n k, s n k = y := by
    intro y
    obtain ⟨A, hA, hy⟩ := hcover y
    obtain ⟨n, hn⟩ := hlist A hA
    obtain ⟨k, hk⟩ := hn y hy
    exact ⟨n, k, hk⟩
  refine ⟨oneVertexArrow (hM := Y.mem) (hN := N.mem) Fm hFm, trivial, ?_, fun i => ?_⟩
  · apply SystemArrow.ext
    intro v
    ext a
    have hv : v = PUnit.unit := Subsingleton.elim _ _
    have hunit : incl.onVertex v a = incl.onVertex PUnit.unit a :=
      infra_75_onVertex_eq_unit incl hv a
    have funit : f.onVertex v a = f.onVertex PUnit.unit a :=
      infra_75_onVertex_eq_unit f hv a
    obtain ⟨n, k, hk⟩ := hin (incl.onVertex PUnit.unit a)
    have hfix := infra_75_fixes_carrier incl hincl f hf
      (seqJoint b (fun k => Y.occ (s n k))) (seqJoint b' (fun k => N.occ (s' n k))) (hG n)
      (i := Sum.inr k) hk
    change Fm (incl.onVertex v a) = f.onVertex v a
    rw [hunit, funit, ← hk, hval]
    exact hfix
  · change Fm (b i).2 = (b' i).2
    obtain ⟨n, k, hk⟩ := hin (b i).2
    have heq := infra_75_preserves_eq incl hincl f hf
      (seqJoint b (fun k => Y.occ (s n k))) (seqJoint b' (fun k => N.occ (s' n k))) (hG n)
      (hcard n) (i := Sum.inr k) (j := Sum.inl i) hk
    rw [← hk, hval]
    exact heq
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **All-domination from nested isolated lists with witness models (proved).** At a closed
level, a finite mark `b` of `X ≤ Y` is all-dominated if `Y` is covered by a directed family of
strong witness substructures, each inside one of nested small lists `s n` of `Y` with
`(b, s n)` isolated relative to `b` over `X` (`infra_83_embed_of_lists` +
`infra_83_dominated_of_primeness_at`). -/
theorem infra_83_dominated_of_lists_at (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ infra_78_closedTail P ∩ infra_615_closed P) {X Y : P.scheme.Object μ hμ.1.1}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y))
    {bIdx : Type u} [Finite bIdx]
    (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y))
    {δ : ℕ → Type u} (s : ∀ n, δ n → Y.model.carrier) (hδ : ∀ n, #(δ n) < μ)
    (hnest : ∀ n k, ∃ k', s (n + 1) k' = s n k)
    (hIso : ∀ n, IsRelativelyIsolated (uIdx := bIdx) (cIdx := δ n)
      (asTuple incl trivial (seqJoint b (fun k => Y.occ (s n k))))
      (Equiv.refl (bIdx ⊕ δ n)))
    (𝒮 : Set (K.τ.Substructure Y.model.carrier)) (hne : 𝒮.Nonempty)
    (hdir : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, ∃ C ∈ 𝒮, A ≤ C ∧ B ≤ C)
    (hS : ∀ A ∈ 𝒮, K.Strong (M := subM83 A) (N := Y.model) A.subtype)
    (hcover : ∀ y : Y.model.carrier, ∃ A ∈ 𝒮, y ∈ A)
    (hlist : ∀ A ∈ 𝒮, ∃ n, ∀ y ∈ A, ∃ k, s n k = y) :
    AllDominated incl trivial bIdx b := by
  refine infra_83_dominated_of_primeness_at P hμ incl b (fun V inclV b' _ hS' => ?_)
  obtain ⟨h, -, hh, hb⟩ := infra_83_embed_of_lists hμ.1.1 X Y V incl trivial inclV trivial b b'
    ((Cardinal.lt_aleph0_of_finite _).trans (P.aleph0_lt hμ.1.1)) hS' s hδ hnest hIso 𝒮 hne hdir
    hS hcover hlist
  refine ⟨h, hh, fun i => ?_⟩
  apply Sigma.ext
  · exact Subsingleton.elim _ _
  · exact heq_of_eq (hb i)
end


section

/-- The `n`-th nested list: everything in a piece over at most `n` indices from `D n`. -/
def nestedList83 {Y Z : Type u} (D : ℕ → Set Z) (Piece : Finset Z → Set Y) (n : ℕ) : Set Y :=
  ⋃ J : {J : Finset Z // (↑J : Set Z) ⊆ D n ∧ J.card ≤ n}, Piece J.1

/-- **Nested bounded-width lists from an exhaustion of the index set (proved).** If the index
set `Z` is exhausted by an increasing sequence `D n` of sets of size `< μ` (countable
cofinality) and every element of `Y` lies in a piece `Piece J` over a finite `J ⊆ Z`, pieces
having size `≤ lam < μ`, then the lists `nestedList83 D Piece n` (elements in a piece over at most
`n` indices of `D n`) are small, nested, and every piece lies inside one of them. Entries of the
`n`-th list have horizontal width `≤ n`: these are the paper's nested bounded-width lists. -/
theorem infra_83_nested_lists {Y Z : Type u} {μ lam : Cardinal.{u}} (hμ : ℵ₀ < μ) (hlam : lam < μ)
    (D : ℕ → Set Z) (hDmono : Monotone D) (hDcov : ∀ z, ∃ n, z ∈ D n)
    (hDcard : ∀ n, #(D n) < μ) (Piece : Finset Z → Set Y) (hPcard : ∀ J, #(Piece J) ≤ lam) :
    (∀ n, #(nestedList83 D Piece n) < μ) ∧
    (∀ n, nestedList83 D Piece n ⊆ nestedList83 D Piece (n + 1)) ∧
    ∀ J : Finset Z, ∃ n, Piece J ⊆ nestedList83 D Piece n := by
  classical
  refine ⟨fun n => ?_, fun n => ?_, fun J => ?_⟩
  · have hidx : #{J : Finset Z // (↑J : Set Z) ⊆ D n ∧ J.card ≤ n} < μ := by
      have h1 : #{J : Finset Z // (↑J : Set Z) ⊆ D n ∧ J.card ≤ n} ≤ #(Finset (D n)) := by
        refine Cardinal.mk_le_of_injective (f := fun J => J.1.subtype (· ∈ D n)) ?_
        intro J1 J2 h0
        have h : J1.1.subtype (· ∈ D n) = J2.1.subtype (· ∈ D n) := h0
        apply Subtype.ext
        ext z
        constructor
        · intro hz
          have hzD : z ∈ D n := J1.2.1 hz
          have : (⟨z, hzD⟩ : D n) ∈ J1.1.subtype (· ∈ D n) := Finset.mem_subtype.mpr hz
          rw [h] at this
          exact Finset.mem_subtype.mp this
        · intro hz
          have hzD : z ∈ D n := J2.2.1 hz
          have : (⟨z, hzD⟩ : D n) ∈ J2.1.subtype (· ∈ D n) := Finset.mem_subtype.mpr hz
          rw [← h] at this
          exact Finset.mem_subtype.mp this
      have h2 : #(Finset (D n)) ≤ #(List (D n)) :=
        Cardinal.mk_le_of_surjective (f := List.toFinset) (fun t => ⟨t.toList, by simp⟩)
      exact (h1.trans (h2.trans (Cardinal.mk_list_le_max _))).trans_lt (max_lt hμ (hDcard n))
    refine (Cardinal.mk_iUnion_le _).trans_lt (lt_of_le_of_lt ?_ (Cardinal.mul_lt_of_lt hμ.le hidx hlam))
    gcongr
    exact ciSup_le' fun J => hPcard J.1
  · intro y hy
    simp only [nestedList83, Set.mem_iUnion] at hy ⊢
    obtain ⟨⟨J, hJ, hc⟩, hyJ⟩ := hy
    exact ⟨⟨J, hJ.trans (hDmono n.le_succ), hc.trans n.le_succ⟩, hyJ⟩
  · have : ∃ n, (↑J : Set Z) ⊆ D n := by
      induction J using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a J _ ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨m, hm⟩ := hDcov a
        refine ⟨max n m, ?_⟩
        intro z hz
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz
        rcases hz with rfl | hz
        · exact hDmono (le_max_right n m) hm
        · exact hDmono (le_max_left n m) (hn hz)
    obtain ⟨n, hn⟩ := this
    refine ⟨max n J.card, fun y hy => ?_⟩
    simp only [nestedList83, Set.mem_iUnion]
    exact ⟨⟨J, hn.trans (hDmono (le_max_left _ _)), le_max_right _ _⟩, hy⟩
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **All-domination from isolation of the nested bounded-width lists (proved).** At a closed
level `μ`, let `Y` carry strong "finite-support pieces" `Piece J` (`J` a finite set of indices
of some `Z`, monotone in `J`, of size `≤ lam < μ`, covering `Y`), and let `D n` be an increasing
exhaustion of `Z` by sets of size `< μ`. If the mark `b` together with each nested list
`nestedList83 D Piece n` (elements over `≤ n` indices of `D n`) is isolated relative to `b`
over `X`, then `b` is all-dominated. For `Y = F(Z)` the pieces are `F(J)` and the `n`-th list
has entries of width `≤ n`: the paper's arity removal, reducing all-domination to isolation of
bounded-width lists. -/
theorem infra_83_dominated_of_bounded_lists_at (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ infra_78_closedTail P ∩ infra_615_closed P) {X Y : P.scheme.Object μ hμ.1.1}
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem _ X) (P.scheme.asSystem _ Y))
    {bIdx : Type u} [Finite bIdx]
    (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ Y))
    {Z : Type u} {lam : Cardinal.{u}} (hlam : lam < μ)
    (D : ℕ → Set Z) (hDmono : Monotone D) (hDcov : ∀ z, ∃ n, z ∈ D n)
    (hDcard : ∀ n, #(D n) < μ)
    (Piece : Finset Z → K.τ.Substructure Y.model.carrier) (hPmono : Monotone Piece)
    (hPcard : ∀ J, #(Piece J) ≤ lam)
    (hPS : ∀ J, K.Strong (M := subM83 (Piece J)) (N := Y.model) (Piece J).subtype)
    (hPcov : ∀ y, ∃ J, y ∈ Piece J)
    (hIso : ∀ n, IsRelativelyIsolated (uIdx := bIdx)
      (cIdx := nestedList83 D (fun J => (Piece J : Set Y.model.carrier)) n)
      (asTuple incl trivial (seqJoint b (fun k => Y.occ k.1)))
      (Equiv.refl _)) :
    AllDominated incl trivial bIdx b := by
  classical
  obtain ⟨hcard, hsub, habs⟩ := infra_83_nested_lists (P.aleph0_lt hμ.1.1) hlam D hDmono hDcov
    hDcard (fun J => (Piece J : Set Y.model.carrier)) hPcard
  refine infra_83_dominated_of_lists_at P hμ incl b
    (δ := fun n => nestedList83 D (fun J => (Piece J : Set Y.model.carrier)) n)
    (fun n k => k.1) hcard (fun n k => ⟨⟨k.1, hsub n k.2⟩, rfl⟩) hIso (Set.range Piece)
    ⟨Piece ∅, ∅, rfl⟩ ?_ ?_ ?_ ?_
  · rintro _ ⟨J1, rfl⟩ _ ⟨J2, rfl⟩
    exact ⟨Piece (J1 ∪ J2), ⟨_, rfl⟩, hPmono Finset.subset_union_left,
      hPmono Finset.subset_union_right⟩
  · rintro _ ⟨J, rfl⟩
    exact hPS J
  · intro y
    obtain ⟨J, hJ⟩ := hPcov y
    exact ⟨Piece J, ⟨J, rfl⟩, hJ⟩
  · rintro _ ⟨J, rfl⟩
    obtain ⟨n, hn⟩ := habs J
    exact ⟨n, fun y hy => ⟨⟨y, hn hy⟩, rfl⟩⟩
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **`full_single` from realization + isolation of nested bounded-width lists (proved
reduction).** Lemma 8.3 follows once, at each closed well-ordered level, the template mark
realizes the prescription and `Y_I` carries strong monotone finite-support pieces (size
`≤ lam < #I`, covering) over an index type with an exhaustion `D n` (sizes `< #I`) such that
the mark with each nested bounded-width list is isolated relative to the mark over `X_I`
(`infra_83_dominated_of_bounded_lists_at`). -/
theorem infra_83_full_single_of_bounded_lists (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))),
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P),
          (∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hI.2.1 (X I hI.2.1)).idx,
            SameGaloisType (asTuple (incl I hI.2.1) trivial
              (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down))
              (Pr.assign hI.2.1 (X I hI.2.1)) realEq (Equiv.refl _)) ∧
          ∃ (Z : Type u) (lam : Cardinal.{u}) (D : ℕ → Set Z)
            (Piece : Finset Z → K.τ.Substructure (Y I hI.2.1).model.carrier),
            lam < #I ∧ Monotone D ∧ (∀ z, ∃ n, z ∈ D n) ∧ (∀ n, #(D n) < #I) ∧
            Monotone Piece ∧ (∀ J, #(Piece J) ≤ lam) ∧
            (∀ J, K.Strong (M := subM83 (Piece J)) (N := (Y I hI.2.1).model) (Piece J).subtype) ∧
            (∀ y, ∃ J, y ∈ Piece J) ∧
            ∀ n, IsRelativelyIsolated (uIdx := ULift.{u} (Fin Pr.n))
              (cIdx := nestedList83 D (fun J => (Piece J : Set (Y I hI.2.1).model.carrier)) n)
              (asTuple (incl I hI.2.1) trivial
                (seqJoint (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down)
                  (fun k => (Y I hI.2.1).occ k.1)))
              (Equiv.refl _)) →
      Lemma83Conclusion P.scheme Pr := by
  obtain ⟨F, X, Y, eX, eY, incl, mk, hincl, harr⟩ := infra_83_pair_template_clauses P Pr
  refine ⟨X, Y, incl, mk, fun hS => ?_⟩
  refine infra_83_conclusion_of_marked_values_idx P Pr F X Y eX eY incl mk hincl harr _
    (infra_83_closed_tail P) (fun I _ _ _ hI => ?_)
  obtain ⟨⟨realEq, hr⟩, Z, lam, D, Piece, hlam, hDm, hDc, hDk, hPm, hPk, hPS, hPc, hIso⟩ :=
    hS I hI
  exact ⟨ULift.{u} (Fin Pr.n), Equiv.refl _, realEq, hr,
    infra_83_dominated_of_bounded_lists_at P hI (incl I hI.2.1) _ hlam D hDm hDc hDk Piece hPm
      hPk hPS hPc hIso⟩
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Range pieces of strong finite-support embeddings (proved).** Strong embeddings
`e J : A J → M` from members of size `≤ lam`, indexed by finite sets, with increasing ranges
covering `M`, give the piece data of `infra_83_dominated_of_bounded_lists_at`:
`Piece J := range (e J)` is monotone, of size `≤ lam`, strong, and covering. -/
theorem infra_83_range_pieces {M : Model K.τ} {Z : Type u} {lam : Cardinal.{u}}
    (A : Finset Z → Model K.τ) (hA : ∀ J, K.Mem (A J))
    (e : ∀ J, Language.Embedding K.τ (A J).carrier M.carrier) (he : ∀ J, K.Strong (e J))
    (hAcard : ∀ J, #(A J).carrier ≤ lam)
    (hmono : ∀ {J J'}, J ⊆ J' → ∀ y, ∃ y', e J' y' = e J y)
    (hcov : ∀ x : M.carrier, ∃ J y, e J y = x) :
    ∃ Piece : Finset Z → K.τ.Substructure M.carrier,
      Monotone Piece ∧ (∀ J, #(Piece J) ≤ lam) ∧
      (∀ J, K.Strong (M := subM83 (Piece J)) (N := M) (Piece J).subtype) ∧
      ∀ y, ∃ J, y ∈ Piece J := by
  let R : Finset Z → K.τ.Substructure M.carrier := fun J => (e J).toHom.range
  have hmemR : ∀ J, K.Mem (subM83 (R J)) := fun J =>
    K.iso_closed (M := A J) (N := subM83 (R J)) ⟨(e J).equivRange⟩ (hA J)
  have hsubR : ∀ J, (R J).subtype = (e J).comp (e J).equivRange.symm.toEmbedding := by
    intro J
    ext ⟨x, y, rfl⟩
    simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding]
    rw [infra_83_equivRange_symm_self (e J) _ y rfl]
    rfl
  refine ⟨R, fun J J' h => ?_, fun J => ?_, fun J => ?_, fun x => ?_⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨y', hy'⟩ := hmono h y
    exact ⟨y', hy'⟩
  · calc #(R J) = #(A J).carrier := (Cardinal.mk_congr (e J).equivRange.toEquiv).symm
      _ ≤ lam := hAcard J
  · rw [hsubR J]
    exact K.strong_trans (M := subM83 (R J)) (N := A J) (P := M) _ _
      (strong_of_equiv K (M := subM83 (R J)) (N := A J) (e J).equivRange.symm (hmemR J)) (he J)
  · obtain ⟨J, y, rfl⟩ := hcov x
    exact ⟨J, y, rfl⟩
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Finite-support pieces of a generic EM value (proved).** For finite pieces `F` with every
`F.obj k` of size `≤ lam` and a point `i0 ∈ I`, the pieces `Piece J := range (canon (J ∪ {i0}))`
of `F.limit I` are monotone, of size `≤ lam`, strong, and cover: the piece data of the template
model `Y_I ≅ FY.limit I` for `infra_83_dominated_of_bounded_lists_at`. -/
theorem infra_83_finPieces_pieces (F : EM83.FinPieces K) (I : Type u) [LinearOrder I]
    [Nonempty I] {lam : Cardinal.{u}} (hF : ∀ k, #(F.obj k).carrier ≤ lam) :
    ∃ Piece : Finset I → K.τ.Substructure (F.limit I).obj.carrier,
      Monotone Piece ∧ (∀ J, #(Piece J) ≤ lam) ∧
      (∀ J, K.Strong (M := subM83 (Piece J)) (N := (F.limit I).obj) (Piece J).subtype) ∧
      ∀ y, ∃ J, y ∈ Piece J := by
  classical
  let i0 : I := Classical.choice ‹Nonempty I›
  let sJ : Finset I → (F.system I).ι := fun J => ⟨insert i0 J, Finset.insert_nonempty _ _⟩
  have hL := F.limit_spec I
  refine infra_83_range_pieces (fun J => (F.system I).obj (sJ J)) (fun J => F.mem _)
    (fun J => (F.limit I).canon (sJ J)) (fun J => hL.2.1 _) (fun J => hF _) ?_ ?_
  · intro J J' h y
    have hr : (F.system I).rel (sJ J) (sJ J') := Finset.insert_subset_insert _ h
    exact ⟨(F.system I).map hr y, congrFun (congrArg DFunLike.coe ((F.limit I).compat hr)) y⟩
  · intro x
    obtain ⟨i, y, hy⟩ := (F.limit I).joint x
    have hr : (F.system I).rel i (sJ i.1) := Finset.subset_insert _ _
    refine ⟨i.1, (F.system I).map hr y, ?_⟩
    rw [← hy]
    exact congrFun (congrArg DFunLike.coe ((F.limit I).compat hr)) y
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Transporting piece data along an isomorphism (proved).** Monotone strong covering pieces
of size `≤ lam` on `M` give such pieces on any `N ≃ M` (images under the isomorphism): moves the
template pieces of `FY.limit I` to `Y_I` along `eY`. -/
theorem infra_83_pieces_transport {M N : Model K.τ} {Z : Type u} {lam : Cardinal.{u}}
    (eq : M.carrier ≃[K.τ] N.carrier)
    (Piece : Finset Z → K.τ.Substructure M.carrier) (hPm : Monotone Piece)
    (hPk : ∀ J, #(Piece J) ≤ lam)
    (hPS : ∀ J, K.Strong (M := subM83 (Piece J)) (N := M) (Piece J).subtype)
    (hPc : ∀ y, ∃ J, y ∈ Piece J) :
    ∃ Piece' : Finset Z → K.τ.Substructure N.carrier,
      Monotone Piece' ∧ (∀ J, #(Piece' J) ≤ lam) ∧
      (∀ J, K.Strong (M := subM83 (Piece' J)) (N := N) (Piece' J).subtype) ∧
      ∀ y, ∃ J, y ∈ Piece' J := by
  classical
  obtain ⟨J0⟩ : Nonempty (Finset Z) := ⟨∅⟩
  have hMm : K.Mem M := K.strong_mem_cod _ (hPS J0)
  refine infra_83_range_pieces (fun J => subM83 (Piece J))
    (fun J => K.strong_mem_dom _ (hPS J))
    (fun J => eq.toEmbedding.comp (Piece J).subtype)
    (fun J => K.strong_trans _ _ (hPS J) (strong_of_equiv K eq hMm)) hPk ?_ ?_
  · intro J J' h y
    exact ⟨⟨y.1, hPm h y.2⟩, rfl⟩
  · intro x
    obtain ⟨J, hJ⟩ := hPc (eq.symm x)
    refine ⟨J, ⟨eq.symm x, hJ⟩, ?_⟩
    simp
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Bounded-list data for a template model (proved).** If `N ≃ F.limit I` for finite pieces
`F` with every `F.obj k` of size `≤ lam`, `#I = μ ≥ ℵ₀` and `cf μ = ℵ₀`, then `N` carries all
the piece and exhaustion data of `infra_83_dominated_of_bounded_lists_at` over the index set
`I`: an exhaustion `D n` of `I` with `#(D n) < μ` and monotone strong covering pieces of size
`≤ lam`. Only the isolation of the nested lists remains as input there. -/
theorem infra_83_template_list_data (F : EM83.FinPieces K) (I : Type u) [LinearOrder I]
    [Nonempty I] {N : Model K.τ} (eq : (F.limit I).obj.carrier ≃[K.τ] N.carrier)
    {μ lam : Cardinal.{u}} (hI : #I = μ) (hμ : ℵ₀ ≤ μ) (hcof : Ordinal.cof μ.ord = ℵ₀)
    (hF : ∀ k, #(F.obj k).carrier ≤ lam) :
    ∃ (D : ℕ → Set I) (Piece : Finset I → K.τ.Substructure N.carrier),
      Monotone D ∧ (∀ z, ∃ n, z ∈ D n) ∧ (∀ n, #(D n) < μ) ∧
      Monotone Piece ∧ (∀ J, #(Piece J) ≤ lam) ∧
      (∀ J, K.Strong (M := subM83 (Piece J)) (N := N) (Piece J).subtype) ∧
      ∀ y, ∃ J, y ∈ Piece J := by
  obtain ⟨D, hDk, hDs, hDc⟩ := exists_countable_set_exhaustion (X := I) hI hμ hcof
  obtain ⟨P0, hm, hk, hs, hc⟩ := infra_83_finPieces_pieces F I hF
  obtain ⟨P1, hm', hk', hs', hc'⟩ := infra_83_pieces_transport eq P0 hm hk hs hc
  exact ⟨D, P1, monotone_nat_of_le_succ hDs, hDc, hDk, hm', hk', hs', hc'⟩
end


section

/-- **Size of a term hull (proved).** The term hull of a tuple `v : ι → M` has at most
`max ℵ₀ #(ι ⊕ Σ i, L.Functions i)` elements (it is a quotient of `L.Term ι`): the size bound
`F.obj k ≤ lam` for the hull pieces of the template (`infra_83_template_list_data`). -/
theorem infra_83_hull_card_le {L : FirstOrder.Language.{u, u}} {M : Type u} [L.Structure M]
    {ι : Type} (v : ι → M) :
    #(Hull83.Hull (L := L) v) ≤ max ℵ₀ #(ι ⊕ (Σ i, L.Functions i)) :=
  (Cardinal.mk_le_of_surjective Quotient.mk_surjective).trans FirstOrder.Language.Term.card_le
end


section

/-- **Size of a finite term hull (proved).** For a finite tuple, the term hull has at most
`max ℵ₀ #(Σ i, L.Functions i)` elements. -/
theorem infra_83_hull_card_le_finite {L : FirstOrder.Language.{u, u}} {M : Type u}
    [L.Structure M] {ι : Type} [Finite ι] (v : ι → M) :
    #(Hull83.Hull (L := L) v) ≤ max ℵ₀ #(Σ i, L.Functions i) := by
  refine (infra_83_hull_card_le v).trans (max_le (le_max_left _ _) ?_)
  rw [Cardinal.mk_sum]
  have h1 : Cardinal.lift.{u} #ι ≤ max ℵ₀ #(Σ i, L.Functions i) :=
    ((Cardinal.lift_lt_aleph0.mpr (Cardinal.lt_aleph0_of_finite ι)).le).trans (le_max_left _ _)
  have h2 : Cardinal.lift.{0} #(Σ i, L.Functions i) ≤ max ℵ₀ #(Σ i, L.Functions i) := by
    rw [Cardinal.lift_uzero]
    exact le_max_right _ _
  calc Cardinal.lift.{u} #ι + Cardinal.lift.{0} #(Σ i, L.Functions i)
      ≤ max ℵ₀ #(Σ i, L.Functions i) + max ℵ₀ #(Σ i, L.Functions i) := add_le_add h1 h2
    _ = max ℵ₀ #(Σ i, L.Functions i) := Cardinal.add_eq_self (le_max_left _ _)
end


section

open Hull83 in
/-- **Uniform size of the sublanguage hull pieces (proved).** Every piece of
`subLangPieces ψ φ₀ hc hcoh σ hP₀` (the finite pieces of the template `X`/`Y` values) has at
most `max ℵ₀ #(Σ i, L₀.Functions i)` elements: the uniform bound `lam` of
`infra_83_template_list_data`. -/
theorem infra_83_subLangPieces_card {K : AbstractElementaryClass.{u}}
    {L₀ L : FirstOrder.Language.{u, u}} (ψ : L₀ →ᴸ L) (φ₀ : K.τ →ᴸ L₀)
    {P : ∀ (M : Type u) [L.Structure M], Prop} {r : ℕ}
    {c : (m : ℕ) → 0 < m → TpColorB L r m}
    (hc : ∀ (n : ℕ) (κ : Cardinal.{u}), Joint (TpSampleB P r) n c κ)
    (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
      c m' hm' = tpResB r f (c m hm))
    {r₁ : ℕ} (σ : Fin r₁ → Fin r) [NeZero r] [NeZero r₁] (hP₀ : SubHullStrong ψ φ₀ P) (k : ℕ) :
    #((subLangPieces ψ φ₀ hc hcoh σ hP₀).obj k).carrier ≤ max ℵ₀ #(Σ i, L₀.Functions i) :=
  @infra_83_hull_card_le_finite L₀ _ (ψ.reduct _) _ _ _
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **Template pair values with small pieces (proved).** `infra_83_pair_values` together with
the uniform piece bound `#(FY.obj k) ≤ ls K` (`infra_83_subLangPieces_card`,
`pairLangM2_functions_le`): with `ls K < μ` this is the `lam < μ` of
`infra_83_template_list_data` for `Y_I ≅ FY.limit I`. -/
theorem infra_83_pair_values_small (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (FX FY : EM83.FinPieces K) (η : EM83.PiecesHom FX FY)
      (b : ∀ (I : Type u) [LinearOrder I] [Nonempty I], Fin Pr.n → (FY.limit I).obj.carrier),
      (∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J] (f : I ↪o J)
        (i : Fin Pr.n), EM83.gEmMap (F := FY) f (b I i) = b J i) ∧
      (∀ (I : Type u) [LinearOrder I] [Nonempty I], K.Strong (η.limMap I)) ∧
      (∀ k, #(FY.obj k).carrier ≤ ls K) ∧
      ∃ (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I], #I ∈ P.eligible → SMObject K #I)
        (eX : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
          (FX.limit I).obj.carrier ≃[K.τ] (X I hI).model.carrier)
        (eY : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
          (FY.limit I).obj.carrier ≃[K.τ] (Y I hI).model.carrier)
        (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
          (X I hI).model.carrier ↪[K.τ] (Y I hI).model.carrier),
        (∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
          K.Strong (incl I hI) ∧ ∀ a, incl I hI (eX I hI a) = eY I hI (η.limMap I a)) ∧
        ∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J] (f : I ↪o J)
          (hI : #I ∈ P.eligible) (hJ : #J ∈ P.eligible),
          ∃ (onX : (X I hI).model.carrier ↪[K.τ] (X J hJ).model.carrier)
            (onY : (Y I hI).model.carrier ↪[K.τ] (Y J hJ).model.carrier),
            K.Strong onX ∧ K.Strong onY ∧
            (∀ a, onX (eX I hI a) = eX J hJ (EM83.gEmMap (F := FX) f a)) ∧
            (∀ b, onY (eY I hI b) = eY J hJ (EM83.gEmMap (F := FY) f b)) ∧
            (∀ x, onY (incl I hI x) = incl J hJ (onX x)) ∧
            ∀ i, onY (eY I hI (b I i)) = eY J hJ (b J i) := by
  obtain ⟨c, hc, hcoh, hYs, FX, ηXY, FL, ηYL, E, dX, -, hE, hstr, hnat, -, hXb, hYb, -⟩ :=
    infra_83_pairMS3_joint P Pr
  unfold ColimitData83 at hXb hYb
  obtain ⟨chX, hX', hidX, hcompX, mX, hvX, hmX, -, -, -, gX, -, -, -, hcX⟩ := hXb
  obtain ⟨chY, hY', hidY, hcompY, mY, hvY, hmY, -, -, -, gY, -, -, -, hcY⟩ := hYb
  have key : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible), _ :=
    fun I _ _ hI => infra_83_value_pair (J := OCol83.Col (OCol83.phiH hX' I) (OCol83.phiH_comp hX' hcompX I))
      (Z := OCol83.Col (OCol83.phiH hY' I) (OCol83.phiH_comp hY' hcompY I)) P hI rfl (gX I) (hcX I) (gY I) (hcY I) _ _
      (EM83.FinPieces.limit_spec _ I).1 (ηXY.limMap I) (hstr I).1 (mX I) (hmX I).2 (mY I) (hmY I).2
  choose X Y eX eY incl hincl using key
  obtain ⟨b, -, hb, -⟩ := infra_83_pairMS2_Y_marks_c P Pr c hc hcoh hYs
  refine ⟨_, _, ηXY, b, fun I J _ _ _ _ f i => hb I J f i, fun I _ _ => (hstr I).1,
    fun k => (infra_83_subLangPieces_card _ _ hc hcoh _ hYs k).trans
      (LS83.pairLangM2_functions_le P.E Pr.n), X, Y, eX, eY,
    incl, hincl, ?_⟩
  intro I J _ _ _ _ f hI hJ
  obtain ⟨onX, onY, h1, h2, h3, h4, h5⟩ := infra_83_value_arrow (X I hI).mem (Y I hI).mem (EM83.FinPieces.limit_spec _ J).1
    (EM83.FinPieces.limit_spec _ J).1 (ηXY.limMap I) (ηXY.limMap J) (eX I hI) (eY I hI)
    (eX J hJ) (eY J hJ) (incl I hI) (incl J hJ) (hincl I hI).2 (hincl J hJ).2
    (EM83.gEmMap f) (EM83.gEmMap f) (EM83.gEmMap_strong f) (EM83.gEmMap_strong f)
    (fun a => congrFun (congrArg (⇑) ((hnat f).1)) a)
  exact ⟨onX, onY, h1, h2, h3, h4, h5, fun i => (h4 _).trans (congrArg _ (hb I J f i))⟩
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Bounded-list data at an eligible level (proved).** At an eligible `#I`, a model
`N ≃ F.limit I` whose finite pieces have size `≤ ls K` carries an exhaustion `D n` of `I`
(`#(D n) < #I`) and monotone strong covering finite-support pieces of size `≤ ls K < #I`: every
input of `infra_83_dominated_of_bounded_lists_at` except the isolation of the nested lists
(with `infra_83_pair_values_small` this applies to the template `Y_I`). -/
theorem infra_83_eligible_list_data (P : SingleModelData K) (F : EM83.FinPieces K)
    (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) {N : Model K.τ}
    (eq : (F.limit I).obj.carrier ≃[K.τ] N.carrier) (hF : ∀ k, #(F.obj k).carrier ≤ ls K) :
    ∃ (D : ℕ → Set I) (Piece : Finset I → K.τ.Substructure N.carrier),
      ls K < #I ∧ Monotone D ∧ (∀ z, ∃ n, z ∈ D n) ∧ (∀ n, #(D n) < #I) ∧
      Monotone Piece ∧ (∀ J, #(Piece J) ≤ ls K) ∧
      (∀ J, K.Strong (M := subM83 (Piece J)) (N := N) (Piece J).subtype) ∧
      ∀ y, ∃ J, y ∈ Piece J := by
  obtain ⟨D, Piece, h1, h2, h3, h4, h5, h6, h7⟩ := infra_83_template_list_data F I eq rfl
    (P.aleph0_le hI) hI.1.working.countableCof hF
  exact ⟨D, Piece, P.ls_lt hI, h1, h2, h3, h4, h5, h6, h7⟩
end


section
variable {K : AbstractElementaryClass.{u}}

/-- **The template bundle of Lemma 8.3.** `X, Y, incl, mk` are the values `X_I ⊆ Y_I` and the marks
of the pair template `F^b = pairTemplate83 F_X F_Y η` built from one coherent choice of colors
`c, hc, hcoh, hY` (`infra_83_pairMS3_joint`), with `F_Y = yPieces83` the `Y`-pieces (finite, of
size `≤ ls K`, `Y_I ≅ F_Y.limit I`), `F_X` the `X`-sort pieces with the strong inclusion `η` whose
image is the `X`-sort set, and the colimit data of `F_X` and `F_Y`. The bundle exposes the
construction (not only the clauses of Definition 8.1) so that template-side facts about pieces of
`Y_I` can be proved for these values. -/
def Template83 (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      P.scheme.Object #I hI)
    (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
        (P.scheme.asSystem hI (Y I hI)))
    (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))) : Prop :=
  ∃ (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m)
    (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
      Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ)
    (hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
      c m' hm' = Hull83.tpResB 3 f (c m hm))
    (hY : Hull83.SubHullStrong (psiM P.E Pr.n)
      ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
      (fun N _ => pairMAdmittedS2 P.E Pr.n N))
    (FX : EM83.FinPieces K) (η : EM83.PiecesHom FX (yPieces83 P Pr hc hcoh hY))
    (dX : ∀ k, Fin (k + 1) → (FX.obj k).carrier)
    (eX : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v,
      (((pairTemplate83 FX (yPieces83 P Pr hc hcoh hY) η).present I).obj (Sum.inl v)).carrier ≃[K.τ]
        ((P.scheme.asSystem hI (X I hI)).obj v).carrier)
    (eY : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v,
      (((pairTemplate83 FX (yPieces83 P Pr hc hcoh hY) η).present I).obj (Sum.inr v)).carrier ≃[K.τ]
        ((P.scheme.asSystem hI (Y I hI)).obj v).carrier),
    (∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v x,
      (incl I hI).onVertex v (eX I hI v x) =
        eY I hI v (((pairTemplate83 FX (yPieces83 P Pr hc hcoh hY) η).present I).edge
          (show (oneVertexShape.{u}).doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x)) ∧
    (∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J] (f : I ↪o J)
      (hI : #I ∈ P.eligible) (hJ : #J ∈ P.eligible),
      ∃ (onX : SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hJ (X J hJ)))
        (onY : SystemArrow K oneVertexShape (P.scheme.asSystem hI (Y I hI))
          (P.scheme.asSystem hJ (Y J hJ))),
        SystemArrow.comp (incl I hI) onY = SystemArrow.comp onX (incl J hJ) ∧
        (∀ v x, onX.onVertex v (eX I hI v x) = eX J hJ v
          (((pairTemplate83 FX (yPieces83 P Pr hc hcoh hY) η).onOrder f).onVertex (Sum.inl v) x)) ∧
        (∀ v x, onY.onVertex v (eY I hI v x) = eY J hJ v
          (((pairTemplate83 FX (yPieces83 P Pr hc hcoh hY) η).onOrder f).onVertex (Sum.inr v) x)) ∧
        ∀ i, (⟨(mk I hI i).1, onY.onVertex (mk I hI i).1 (mk I hI i).2⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem hJ (Y J hJ))) = mk J hJ i) ∧
    (∀ k, #((yPieces83 P Pr hc hcoh hY).obj k).carrier ≤ ls K) ∧
    (∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      Nonempty (((yPieces83 P Pr hc hcoh hY).limit I).obj.carrier ≃[K.τ]
        (Y I hI).model.carrier)) ∧
    (∀ k y, y ∈ Set.range (η.app k) ↔ y ∈ xSortSet83 P Pr hc hcoh hY k) ∧
    (∀ k a, yPieceVal83 P Pr hc hcoh hY k (η.app k (dX k a)) = (Hull83.witB hc k).v (a, 0)) ∧
    ColimitData83 P FX dX ∧
    ColimitData83 P (yPieces83 P Pr hc hcoh hY)
      (fun _ a => Quotient.mk _ (FirstOrder.Language.Term.var (a, (1 : Fin 2))))

set_option maxHeartbeats 1600000 in
/-- **Template bundle with small pieces (proved).** `infra_83_pair_template_clauses` plus finite
pieces `FY = yPieces83` of size `≤ ls K` with `Y_I ≅ FY.limit I` at every eligible `#I` (which
feeds `infra_83_eligible_list_data` for the template `Y_I`), now packaged with the construction
(`Template83`: the colors, the `X`-sort pieces and the colimit data). -/
theorem infra_83_pair_template_clauses_small (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))),
      Template83 P Pr X Y incl mk := by
  obtain ⟨c, hc, hcoh, hYs, FX, ηXY, FL, ηYL, E, dX, hηr, hE, hstr, hnat, hvals, hXb, hYb, -⟩ :=
    infra_83_pairMS3_joint P Pr
  have hXb' := hXb
  have hYb' := hYb
  unfold ColimitData83 at hXb hYb
  obtain ⟨chX, hX', hidX, hcompX, mX, hvX, hmX, -, -, -, gX, -, -, -, hcX⟩ := hXb
  obtain ⟨chY, hY', hidY, hcompY, mY, hvY, hmY, -, -, -, gY, -, -, -, hcY⟩ := hYb
  have key : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible), _ :=
    fun I _ _ hI => infra_83_value_pair (J := OCol83.Col (OCol83.phiH hX' I) (OCol83.phiH_comp hX' hcompX I))
      (Z := OCol83.Col (OCol83.phiH hY' I) (OCol83.phiH_comp hY' hcompY I)) P hI rfl (gX I) (hcX I) (gY I) (hcY I) _ _
      (EM83.FinPieces.limit_spec _ I).1 (ηXY.limMap I) (hstr I).1 (mX I) (hmX I).2 (mY I) (hmY I).2
  choose X Y eX eY incl hincl using key
  obtain ⟨b, -, hb, -⟩ := infra_83_pairMS2_Y_marks_c P Pr c hc hcoh hYs
  refine ⟨X, Y, fun I _ _ hI => oneVertexArrow (incl I hI) (hincl I hI).1,
    fun I _ _ hI i => ⟨PUnit.unit, eY I hI (b I i)⟩, c, hc, hcoh, hYs, FX, ηXY, dX,
    fun I _ _ hI _ => eX I hI, fun I _ _ hI _ => eY I hI, fun I _ _ hI v x => (hincl I hI).2 x,
    ?_, fun k => (infra_83_subLangPieces_card _ _ hc hcoh _ hYs k).trans
      (LS83.pairLangM2_functions_le P.E Pr.n), fun I _ _ hI => ⟨eY I hI⟩, hηr, hvals, hXb', hYb'⟩
  intro I J _ _ _ _ f hI hJ
  obtain ⟨onX, onY, h1, h2, h3, h4, h5⟩ := infra_83_value_arrow (X I hI).mem (Y I hI).mem
    (EM83.FinPieces.limit_spec _ J).1 (EM83.FinPieces.limit_spec _ J).1 (ηXY.limMap I)
    (ηXY.limMap J) (eX I hI) (eY I hI) (eX J hJ) (eY J hJ) (incl I hI) (incl J hJ)
    (hincl I hI).2 (hincl J hJ).2 (EM83.gEmMap f) (EM83.gEmMap f) (EM83.gEmMap_strong f)
    (EM83.gEmMap_strong f) (fun a => congrFun (congrArg (⇑) ((hnat f).1)) a)
  have h6 : ∀ i, onY (eY I hI (b I i)) = eY J hJ (b J i) :=
    fun i => (h4 _).trans (congrArg _ (hb I J f i))
  refine ⟨oneVertexArrow onX h1, oneVertexArrow onY h2, ?_, fun v x => h3 x, fun v x => h4 x,
    fun i => Sigma.ext rfl (heq_of_eq (h6 i))⟩
  show SystemArrow.mk _ _ _ = SystemArrow.mk _ _ _
  congr 1
  funext v
  ext x
  exact h5 x
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 1600000 in
/-- **`full_single` from realization + isolation of the template's nested lists (proved
reduction).** The piece and exhaustion data are now supplied by the template
(`infra_83_pair_template_clauses_small`, `infra_83_eligible_list_data`): Lemma 8.3 follows
once, at each closed well-ordered level, the template mark realizes the prescription and, for
every exhaustion `D` of `I` and monotone strong covering finite-support pieces of `Y_I` of size
`≤ ls K`, the mark with each nested bounded-width list is isolated relative to the mark. -/
theorem infra_83_full_single_of_template_lists (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI)))
    (hT : Template83 P Pr X Y incl mk) :
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P),
          (∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hI.2.1 (X I hI.2.1)).idx,
            SameGaloisType (asTuple (incl I hI.2.1) trivial
              (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down))
              (Pr.assign hI.2.1 (X I hI.2.1)) realEq (Equiv.refl _)) ∧
          ∀ (D : ℕ → Set I) (Piece : Finset I → K.τ.Substructure (Y I hI.2.1).model.carrier),
            Monotone D → (∀ z, ∃ n, z ∈ D n) → (∀ n, #(D n) < #I) →
            Monotone Piece → (∀ J, #(Piece J) ≤ ls K) →
            (∀ J, K.Strong (M := subM83 (Piece J)) (N := (Y I hI.2.1).model) (Piece J).subtype) →
            (∀ y, ∃ J, y ∈ Piece J) →
            ∀ n, IsRelativelyIsolated (uIdx := ULift.{u} (Fin Pr.n))
              (cIdx := nestedList83 D (fun J => (Piece J : Set (Y I hI.2.1).model.carrier)) n)
              (asTuple (incl I hI.2.1) trivial
                (seqJoint (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down)
                  (fun k => (Y I hI.2.1).occ k.1)))
              (Equiv.refl _)) →
      Lemma83Conclusion P.scheme Pr := by
  intro hS
  obtain ⟨c, hc, hcoh, hY, FX, η, dX, eX, eY, hincl, harr, hsm, heY, -⟩ := hT
  refine infra_83_conclusion_of_marked_values_idx P Pr
    (pairTemplate83 FX (yPieces83 P Pr hc hcoh hY) η) X Y eX eY incl mk hincl harr _
    (infra_83_closed_tail P) (fun I _ _ _ hI => ?_)
  obtain ⟨⟨realEq, hr⟩, hIso⟩ := hS I hI
  obtain ⟨e⟩ := heY I hI.2.1
  obtain ⟨D, Piece, hlam, hDm, hDc, hDk, hPm, hPk, hPS, hPc⟩ :=
    infra_83_eligible_list_data P (yPieces83 P Pr hc hcoh hY) I hI.2.1 e hsm
  exact ⟨ULift.{u} (Fin Pr.n), Equiv.refl _, realEq, hr,
    infra_83_dominated_of_bounded_lists_at P hI (incl I hI.2.1) _ hlam D hDm hDc hDk Piece hPm
      hPk hPS hPc (hIso D Piece hDm hDc hDk hPm hPk hPS hPc)⟩
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 3200000 in
/-- **`full_single` from realization + sample matches of the template's nested lists (proved
reduction).** The isolation hypothesis of `infra_83_full_single_of_template_lists` is discharged
by `infra_83_isolation_of_matched_tuple` (Lemma 7.6 mixed through approximate retractions):
it suffices that, for every template piece system and every `n`, the mark with the nested
bounded-width list `nestedList83 D Piece n` is matched into an actual sample pair `A ≤ U` at a
closed level `l ≥ #I`: an arrow `toA : X_I → A`, `#I` retractions `U → A` almost fixing `A`,
a tuple `dU` of `U` with retraction images in `toA[X_I]`, the same Galois type over `X_I` along
`toA`, and `tp(dU/A)` isolated relative to its mark part (paper, proof of Lemma 8.3). -/
theorem infra_83_full_single_of_template_list_matches (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI)))
    (hT : Template83 P Pr X Y incl mk) :
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P),
          (∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hI.2.1 (X I hI.2.1)).idx,
            SameGaloisType (asTuple (incl I hI.2.1) trivial
              (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down))
              (Pr.assign hI.2.1 (X I hI.2.1)) realEq (Equiv.refl _)) ∧
          ∀ (D : ℕ → Set I) (Piece : Finset I → K.τ.Substructure (Y I hI.2.1).model.carrier),
            Monotone D → (∀ z, ∃ n, z ∈ D n) → (∀ n, #(D n) < #I) →
            Monotone Piece → (∀ J, #(Piece J) ≤ ls K) →
            (∀ J, K.Strong (M := subM83 (Piece J)) (N := (Y I hI.2.1).model) (Piece J).subtype) →
            (∀ y, ∃ J, y ∈ Piece J) →
            ∀ n, ∃ (l : Cardinal.{u}) (hlC : l ∈ infra_615_closed P) (_ : l ∈ infra_78_closedTail P)
              (_ : #I ≤ l) (A U : P.scheme.Object l hlC.1)
              (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 (X I hI.2.1))
                (P.scheme.asSystem hlC.1 A))
              (htoA : P.scheme.permitted (X := X I hI.2.1) (Y := A) toA)
              (inclS : SystemArrow K oneVertexShape (P.scheme.asSystem hlC.1 A)
                (P.scheme.asSystem hlC.1 U))
              (hinclS : P.scheme.permitted (X := A) (Y := U) inclS)
              (ι : Type u) (r : ι → SystemArrow K oneVertexShape
                (P.scheme.asSystem hlC.1 U) (P.scheme.asSystem hlC.1 A))
              (_ : #ι = #I)
              (_ : ∀ a : Occurrence K oneVertexShape (P.scheme.asSystem hlC.1 A),
                Finite {i : ι // (r i).onVertex a.1 (inclS.onVertex a.1 a.2) ≠ a.2})
              (dU : ULift.{u} (Fin Pr.n) ⊕
                  nestedList83 D (fun J => (Piece J : Set (Y I hI.2.1).model.carrier)) n →
                Occurrence K oneVertexShape (P.scheme.asSystem hlC.1 U)),
              (∀ i s, ∃ y, toA.onVertex (dU s).1 y = (r i).onVertex (dU s).1 (dU s).2) ∧
              SameGaloisType (asTuple (incl I hI.2.1) trivial
                  (seqJoint (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down)
                    (fun k => (Y I hI.2.1).occ k.1)))
                ((asTuple inclS hinclS dU).restrict toA htoA) (Equiv.refl _) (Equiv.refl _) ∧
              IsRelativelyIsolated (uIdx := ULift.{u} (Fin Pr.n))
                (cIdx := nestedList83 D (fun J => (Piece J : Set (Y I hI.2.1).model.carrier)) n)
                (asTuple inclS hinclS dU) (Equiv.refl _)) →
      Lemma83Conclusion P.scheme Pr := by
  intro hS
  refine infra_83_full_single_of_template_lists P Pr X Y incl mk hT (fun I _ _ _ hI => ⟨(hS I hI).1, ?_⟩)
  intro D Piece hDm hDc hDk hPm hPk hPS hPc n
  obtain ⟨l, hlC, hlT, hνl, A, U, toA, htoA, inclS, hinclS, ι, r, hιcard, halmost, dU, himg,
    hExt, hIso⟩ := (hS I hI).2 D Piece hDm hDc hDk hPm hPk hPS hPc n
  have hν0 : ℵ₀ ≤ #I := P.aleph0_le hI.2.1
  obtain ⟨hcard, -, -⟩ := infra_83_nested_lists (P.aleph0_lt hI.2.1) (P.ls_lt hI.2.1) D hDm hDc
    hDk (fun J => (Piece J : Set (Y I hI.2.1).model.carrier)) hPk
  have hd : #(ULift.{u} (Fin Pr.n) ⊕
      nestedList83 D (fun J => (Piece J : Set (Y I hI.2.1).model.carrier)) n) < #I := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hν0 ((Cardinal.lt_aleph0_of_finite _).trans_le hν0) (hcard n)
  exact infra_83_isolation_of_matched_tuple P hI.2 hlC hI.1 hlT hνl A U (X I hI.2.1) (Y I hI.2.1)
    toA htoA inclS hinclS (incl I hI.2.1) trivial r hιcard halmost _ dU hd himg hExt hIso
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 3200000 in
/-- **A matched-tuple datum from one piece arrow (proved).** For one tuple `c` of `Y'`
(`#c < ν`), piece-arrow data into a marked sample pair `N` (as in
`infra_83_marked_of_piece_arrows`: a piece `Y_u` over `X'` holding a preimage `d` of `(b, c)`,
`h : Y_u → N.Y` over `toA`, mark part to `N.b ∘ τ`, at least `ν` good Cor 6.16 indices) give
the matched-tuple datum of `infra_83_isolation_of_matched_tuple` for `(b, c)`: retained
retractions, retraction images in `toA[X']`, the Galois type along `toA`, and the sample's
isolation (`N` all-dominated). -/
theorem infra_83_tuple_match_of_piece_arrow (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) {ν : Cardinal.{u}}
    (hνC : ν ∈ infra_615_closed P)
    {X' Y' : P.scheme.Object ν hνC.1}
    (incl' : SystemArrow K oneVertexShape (P.scheme.asSystem hνC.1 X')
      (P.scheme.asSystem hνC.1 Y'))
    {bIdx : Type u} [Finite bIdx]
    (b : bIdx → Occurrence K oneVertexShape (P.scheme.asSystem hνC.1 Y'))
    {cIdx : Type u} (c : cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hνC.1 Y'))
    (hc : #cIdx < ν)
    (N : MarkedPair K oneVertexShape P.scheme Pr) (hlC : N.μ ∈ infra_615_closed P)
    (hνl : ν ≤ N.μ)
    (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hνC.1 X')
      (P.scheme.asSystem hlC.1 N.X))
    (R : ApproximateRetraction K oneVertexShape P.scheme N.hμ N.X N.Y N.incl)
    (τ : bIdx ≃ N.bIdx) (Yu : P.scheme.Object ν hνC.1)
    (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hνC.1 X')
      (P.scheme.asSystem hνC.1 Yu))
    (j : SystemArrow K oneVertexShape (P.scheme.asSystem hνC.1 Yu)
      (P.scheme.asSystem hνC.1 Y'))
    (h : SystemArrow K oneVertexShape (P.scheme.asSystem hνC.1 Yu)
      (P.scheme.asSystem hlC.1 N.Y))
    (d : bIdx ⊕ cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hνC.1 Yu))
    (hj : SystemArrow.comp inclu j = incl')
    (hh : SystemArrow.comp inclu h = SystemArrow.comp toA N.incl)
    (hjd : ∀ s, j.mapOcc (d s) = seqJoint b c s)
    (hb : ∀ a, h.mapOcc (d (Sum.inl a)) = N.b (τ a))
    (hcount : ν ≤ #{i : R.index // ∀ s, ∃ y, toA.onVertex (d s).1 y =
          (R.retr i).onVertex (d s).1 (h.onVertex (d s).1 (d s).2)}) :
    ∃ (ι : Type u) (r : ι → SystemArrow K oneVertexShape
        (P.scheme.asSystem hlC.1 N.Y) (P.scheme.asSystem hlC.1 N.X))
      (_ : #ι = ν)
      (_ : ∀ a : Occurrence K oneVertexShape (P.scheme.asSystem hlC.1 N.X),
        Finite {i : ι // (r i).onVertex a.1 (N.incl.onVertex a.1 a.2) ≠ a.2})
      (dU : bIdx ⊕ cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hlC.1 N.Y)),
      (∀ i s, ∃ y, toA.onVertex (dU s).1 y = (r i).onVertex (dU s).1 (dU s).2) ∧
      SameGaloisType (asTuple incl' trivial (seqJoint b c))
        ((asTuple N.incl trivial dU).restrict toA trivial) (Equiv.refl _) (Equiv.refl _) ∧
      IsRelativelyIsolated (uIdx := bIdx) (cIdx := cIdx) (asTuple N.incl trivial dU)
        (Equiv.refl _) := by
  let cU : cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hlC.1 N.Y) :=
    fun k => h.mapOcc (d (Sum.inr k))
  have hx : seqJoint (fun a => N.b (τ a)) cU = fun s => h.mapOcc (d s) := by
    funext s
    rcases s with a | k
    · exact (hb a).symm
    · rfl
  have hy : seqJoint b c = fun s => j.mapOcc (d s) := by
    funext s
    exact (hjd s).symm
  have hd : #(bIdx ⊕ cIdx) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (P.aleph0_le hνC.1)
      ((Cardinal.lt_aleph0_of_finite bIdx).trans_le (P.aleph0_le hνC.1)) hc
  obtain ⟨S, hS, hSg⟩ := infra_83_pick_retained _ hcount
  have hIso := infra_82_isolated_reindex_mark N.incl τ N.b cU
    (N.dominated cIdx cU (hc.trans_le hνl))
  refine ⟨S, fun i => R.retr i.1, hS, fun a => ?_, seqJoint (fun a => N.b (τ a)) cU,
    fun i s => ?_, ?_, hIso⟩
  · haveI := R.almost_id a
    exact Finite.of_injective (β := {i : R.index // (R.retr i).onVertex a.1
      (N.incl.onVertex a.1 a.2) ≠ a.2}) (fun i => ⟨i.1.1, i.2⟩)
      (fun x y h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :)))
  · rw [hx]
    exact hSg i.1 i.2 s
  · rw [hx, hy]
    exact infra_83_sgt_of_piece_arrow P inclu incl' j hj toA N.incl h hh d hd
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 3200000 in
/-- **`full_single` from realization + piece arrows for the template's nested lists (proved
reduction; `infra_83_dominated_of_list_piece_arrows`).** As
`infra_83_full_single_of_template_list_matches`, with each list match supplied by piece-arrow
data into a marked sample pair (`infra_83_tuple_match_of_piece_arrow`): for every template piece
system and `n`, a piece `Y_u` of `Y_I` over `X_I` holding a preimage `d` of
`(mk_I, nestedList n)`, an arrow `h : Y_u → N.Y` over `toA : X_I → N.X` carrying the mark part to
`N.b ∘ τ`, and at least `#I` Cor 6.16 indices whose retractions send `h(d)` into `toA[X_I]`. -/
theorem infra_83_full_single_of_template_list_piece_arrows (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI)))
    (hT : Template83 P Pr X Y incl mk) :
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P),
          (∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hI.2.1 (X I hI.2.1)).idx,
            SameGaloisType (asTuple (incl I hI.2.1) trivial
              (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down))
              (Pr.assign hI.2.1 (X I hI.2.1)) realEq (Equiv.refl _)) ∧
          ∀ (D : ℕ → Set I) (Piece : Finset I → K.τ.Substructure (Y I hI.2.1).model.carrier),
            Monotone D → (∀ z, ∃ n, z ∈ D n) → (∀ n, #(D n) < #I) →
            Monotone Piece → (∀ J, #(Piece J) ≤ ls K) →
            (∀ J, K.Strong (M := subM83 (Piece J)) (N := (Y I hI.2.1).model) (Piece J).subtype) →
            (∀ y, ∃ J, y ∈ Piece J) →
            ∀ n, ∃ (N : MarkedPair K oneVertexShape P.scheme Pr) (hlC : N.μ ∈ infra_615_closed P)
              (_ : N.μ ∈ infra_78_closedTail P) (_ : #I ≤ N.μ)
              (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 (X I hI.2.1))
                (P.scheme.asSystem hlC.1 N.X))
              (R : ApproximateRetraction K oneVertexShape P.scheme N.hμ N.X N.Y N.incl)
              (τ : ULift.{u} (Fin Pr.n) ≃ N.bIdx) (Yu : P.scheme.Object #I hI.2.1)
              (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 (X I hI.2.1))
                (P.scheme.asSystem hI.2.1 Yu))
              (j : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 Yu)
                (P.scheme.asSystem hI.2.1 (Y I hI.2.1)))
              (h : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 Yu)
                (P.scheme.asSystem hlC.1 N.Y))
              (d : ULift.{u} (Fin Pr.n) ⊕
                  nestedList83 D (fun J => (Piece J : Set (Y I hI.2.1).model.carrier)) n →
                Occurrence K oneVertexShape (P.scheme.asSystem hI.2.1 Yu)),
              SystemArrow.comp inclu j = incl I hI.2.1 ∧
              SystemArrow.comp inclu h = SystemArrow.comp toA N.incl ∧
              (∀ s, j.mapOcc (d s) = seqJoint
                (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down)
                (fun k => (Y I hI.2.1).occ k.1) s) ∧
              (∀ a, h.mapOcc (d (Sum.inl a)) = N.b (τ a)) ∧
              #I ≤ #{i : R.index // ∀ s, ∃ y, toA.onVertex (d s).1 y =
                (R.retr i).onVertex (d s).1 (h.onVertex (d s).1 (d s).2)}) →
      Lemma83Conclusion P.scheme Pr := by
  intro hS
  refine infra_83_full_single_of_template_list_matches P Pr X Y incl mk hT (fun I _ _ _ hI => ⟨(hS I hI).1, ?_⟩)
  intro D Piece hDm hDc hDk hPm hPk hPS hPc n
  obtain ⟨N, hlC, hlT, hνl, toA, R, τ, Yu, inclu, j, h, d, hj, hh, hjd, hb, hcount⟩ :=
    (hS I hI).2 D Piece hDm hDc hDk hPm hPk hPS hPc n
  obtain ⟨hcard, -, -⟩ := infra_83_nested_lists (P.aleph0_lt hI.2.1) (P.ls_lt hI.2.1) D hDm hDc
    hDk (fun J => (Piece J : Set (Y I hI.2.1).model.carrier)) hPk
  obtain ⟨ι, r, hι, hal, dU, himg, hExt, hIso⟩ := infra_83_tuple_match_of_piece_arrow P Pr hI.2
    (incl I hI.2.1) (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down)
    (fun k : nestedList83 D (fun J => (Piece J : Set (Y I hI.2.1).model.carrier)) n =>
      (Y I hI.2.1).occ k.1) (hcard n) N hlC hνl toA R τ Yu inclu j h d hj hh hjd hb hcount
  exact ⟨N.μ, hlC, hlT, hνl, N.X, N.Y, toA, trivial, N.incl, trivial, ι, r, hι, hal, dU, himg,
    hExt, hIso⟩
end


section
variable {K : AbstractElementaryClass.{u}}
open FirstOrder.Language

set_option maxHeartbeats 6400000 in
/-- **Template-side piece data for the nested lists (the content of `infra_83_bounded_list_match`).**
The hypothesis of `infra_83_full_single_of_template_list_piece_data`, named: for every template
bundle, a realization of the template mark at closed tail levels together with, for each piece system
and nested-list index `n`, a marked sample pair `N` and the template-side piece data of the nested
list `(mk_I, nestedList n)` (piece `X_I ≤ Y_u ≤ Y_I`, strong maps `ψ`, `gY`, the pair-language
reading `mY` with `ret` read as `G`, the sort intersection, and the mark reading). -/
def ListPieceData83 (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))) : Prop :=
      ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P),
          (∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hI.2.1 (X I hI.2.1)).idx,
            SameGaloisType (asTuple (incl I hI.2.1) trivial
              (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down))
              (Pr.assign hI.2.1 (X I hI.2.1)) realEq (Equiv.refl _)) ∧
          ∀ (D : ℕ → Set I) (Piece : Finset I → K.τ.Substructure (Y I hI.2.1).model.carrier),
            Monotone D → (∀ z, ∃ n, z ∈ D n) → (∀ n, #(D n) < #I) →
            Monotone Piece → (∀ J, #(Piece J) ≤ ls K) →
            (∀ J, K.Strong (M := subM83 (Piece J)) (N := (Y I hI.2.1).model) (Piece J).subtype) →
            (∀ y, ∃ J, y ∈ Piece J) →
            ∀ n, ∃ (N : MarkedPair K oneVertexShape P.scheme Pr) (hlC : N.μ ∈ infra_615_closed P)
              (_ : N.μ ∈ infra_78_closedTail P) (_ : #I ≤ N.μ)
              (J Jp J0 : Type u) (_ : LinearOrder J) (_ : Nonempty J) (_ : LinearOrder Jp)
              (_ : Nonempty Jp) (_ : LinearOrder J0) (_ : Nonempty J0) (emb : J ↪o Jp)
              (eX : Language.Embedding K.τ (P.E.obj J).carrier
                ((P.scheme.asSystem N.hμ N.X).obj PUnit.unit).carrier)
              (F : Language.Embedding K.τ ((P.scheme.asSystem N.hμ N.Y).obj PUnit.unit).carrier
                (P.E.obj Jp).carrier)
              (R : ApproximateRetraction K oneVertexShape P.scheme N.hμ N.X N.Y N.incl)
              (code : R.index → (P.E.obj J).carrier)
              (G : (P.E.obj Jp).carrier → (P.E.obj Jp).carrier → (P.E.obj Jp).carrier)
              (Yu : P.scheme.Object #I hI.2.1)
              (ψ : Language.Embedding K.τ
                ((P.scheme.asSystem hI.2.1 (X I hI.2.1)).obj PUnit.unit).carrier
                (P.E.obj J0).carrier) (e0 : J0 ↪o J)
              (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 (X I hI.2.1))
                (P.scheme.asSystem hI.2.1 Yu))
              (j : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 Yu)
                (P.scheme.asSystem hI.2.1 (Y I hI.2.1)))
              (gY : Language.Embedding K.τ ((P.scheme.asSystem hI.2.1 Yu).obj PUnit.unit).carrier
                (P.E.obj Jp).carrier)
              (L₀ : FirstOrder.Language.{u, u})
              (_ : L₀.Structure ((P.scheme.asSystem hI.2.1 Yu).obj PUnit.unit).carrier)
              (_ : L₀.Structure (P.E.obj Jp).carrier)
              (mY : ((P.scheme.asSystem hI.2.1 Yu).obj PUnit.unit).carrier ↪[L₀]
                (P.E.obj Jp).carrier)
              (ret : L₀.Functions 2)
              (m : Fin Pr.n → ((P.scheme.asSystem hI.2.1 Yu).obj PUnit.unit).carrier)
              (d : ULift.{u} (Fin Pr.n) ⊕
                  nestedList83 D (fun J => (Piece J : Set (Y I hI.2.1).model.carrier)) n →
                Occurrence K oneVertexShape (P.scheme.asSystem hI.2.1 Yu)),
              Function.Surjective eX ∧ K.Strong eX ∧ K.Strong F ∧
              (∀ x, F (N.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x) ∧
              Function.Bijective code ∧
              (∀ i y, G (P.E.map emb (code i)) (F y) =
                F (N.incl.onVertex PUnit.unit ((R.retr i).onVertex PUnit.unit y))) ∧
              K.Strong ψ ∧ K.Strong gY ∧ (∀ x, gY x ∈ Set.range F) ∧
              (∀ x, gY (inclu.onVertex PUnit.unit x) = P.E.map emb (P.E.map e0 (ψ x))) ∧
              (∀ y, mY y = gY y) ∧ (∀ a b, Structure.funMap ret ![a, b] = G a b) ∧
              (∀ (x' : ((P.scheme.asSystem hI.2.1 Yu).obj PUnit.unit).carrier)
                (z : ((P.scheme.asSystem N.hμ N.X).obj PUnit.unit).carrier),
                gY x' = F (N.incl.onVertex PUnit.unit z) →
                  ∃ y, x' = inclu.onVertex PUnit.unit y) ∧
              (∀ k, gY (m k) = F (markY N k)) ∧
              SystemArrow.comp inclu j = incl I hI.2.1 ∧
              (∀ s, j.mapOcc (d s) = seqJoint
                (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down)
                (fun k => (Y I hI.2.1).occ k.1) s) ∧
              (∀ a, d (Sum.inl a) = ⟨PUnit.unit, m a.down⟩)

/-- **`full_single` from realization + template-side piece data for the nested lists (proved
reduction).** As `infra_83_full_single_of_template_list_piece_arrows`, with each piece arrow
supplied by `infra_83_one_match_of_piece` from template-side piece data (as in
`infra_83_marked_of_piece_data`, now for `c = nestedList n`): a marked sample pair `N` at a closed
level `≥ #I` with strong surjective `eX : F(J) → N.X`, strong `F : N.Y → F(Jp)` over `emb`, a
Cor 6.16 family with bijective codes evaluated by `G`; a piece `X_I ≤ Y_u ≤ Y_I` holding a
preimage `d` of `(mk_I, nestedList n)` whose mark part is at positions `m`; strong
`ψ : X_I → F(J₀)` with `e₀ : J₀ ↪o J`; strong `gY : Y_u → F(Jp)` inside `F[N.Y]` agreeing with
`F(emb) ∘ F(e₀) ∘ ψ` on `X_I`; an `L₀`-reading `mY` of `gY` with `ret` read as `G`; the sort
intersection; and `gY ∘ m = F ∘ markY`. -/
theorem infra_83_full_single_of_template_list_piece_data (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI)))
    (hT : Template83 P Pr X Y incl mk) :
      ListPieceData83 P Pr X Y incl mk →
      Lemma83Conclusion P.scheme Pr := by
  intro hS
  unfold ListPieceData83 at hS
  refine infra_83_full_single_of_template_list_piece_arrows P Pr X Y incl mk hT (fun I _ _ _ hI => ⟨(hS I hI).1, ?_⟩)
  intro D Piece hDm hDc hDk hPm hPk hPS hPc n
  obtain ⟨N, hlC, hlT, hνl, J, Jp, J0, i1, i2, i3, i4, i5, i6, emb, eX, F, R, code, G, Yu, ψ, e0,
    inclu, j, gY, L₀, s1, s2, mY, ret, m, d, hsurj, hsX, hsF, hF, hcode, hev, hψ, hgY, hr, hX,
    hmY, hret, hmeet, hm, hj, hjd, hdm⟩ := (hS I hI).2 D Piece hDm hDc hDk hPm hPk hPS hPc n
  obtain ⟨toA, h, τ, hsq, hτ, hcount⟩ := infra_83_one_match_of_piece P emb eX F hsurj hsX hsF hF
    R code hcode G hev ψ hψ e0 inclu gY hgY hr hX mY hmY ret hret hmeet m hm
  refine ⟨N, hlC, hlT, hνl, toA, R, τ, Yu, inclu, j, h, d, hj, hsq, hjd, fun a => ?_, hcount d⟩
  rw [hdm]
  exact hτ a
end

section
variable {K : AbstractElementaryClass.{u}}

/-- **Lemma 8.3, bounded lists (open; the only remaining sorry of the Lemma 8.3 chain).** Paper
(proof of Lemma 8.3, "Bounded horizontal arity" and "Removing the arity restriction"): for the
template bundle of `infra_83_pair_template_clauses_small`, the nested lists of a piece system of
`Y_I` over `X_I` carry template-side piece data matched into a marked sample pair
(`ListPieceData83`): the piece `X_I ≤ Y_u ≤ Y_I`, the strong maps `ψ`, `gY`, the pair-language
reading of the piece, the sort intersection and the mark reading. -/
theorem infra_83_bounded_list_match (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
    (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
        (P.scheme.asSystem hI (Y I hI)))
    (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI)))
    (hT : Template83 P Pr X Y incl mk) : ListPieceData83 P Pr X Y incl mk := by
  sorry

/-- **Lemma 8.3 for the Prop 5.6 scheme, faithful form.** The restated `Lemma83Conclusion`
(matching the English: the template values are the marked pairs, edge and marks included; order
embeddings give the marked arrows `F^b(f)`; every marked pair is isomorphic as a marked pair to the
value of its size) for `W := P.scheme`. English (Lemma 8.3): "There is a fixed set-sized finitary
term template F^b such that, on a further class of sufficiently closed eligible levels, its values
on well-orders are objects of C^b. Order embeddings give the componentwise arrows of Definition 8.1,
also between such levels. Every marked pair at a level is isomorphic to a value of this template of
that size." Proved from the template bundle (`infra_83_pair_template_clauses_small`) and the
bounded-list piece data (`infra_83_bounded_list_match`) via
`infra_83_full_single_of_template_list_piece_data`. -/
theorem infra_83_lemma_8_3_full_single (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    Lemma83Conclusion P.scheme Pr := by
  obtain ⟨X, Y, incl, mk, hT⟩ := infra_83_pair_template_clauses_small P Pr
  exact infra_83_full_single_of_template_list_piece_data P Pr X Y incl mk hT
    (infra_83_bounded_list_match P Pr X Y incl mk hT)
end

end AEC
