module

public import AEC.Section8.Lemma83Isolation
public import AEC.Section8.Lemma83TupleDominated
public import AEC.Section8.Lemma83SampleLike
public import AEC.Section8.Lemma83MarkValues
public import AEC.Section8.Lemma83SampleData
public import AEC.Section8.Lemma83Stage3L
public import AEC.Section8.Lemma83TopOrder
public import AEC.Section8.NestedLists83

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

end


section
variable {K : AbstractElementaryClass.{u}}

/-- **Galois-type match from a cospan of a piece (proved).** Paper (Lemma 8.3 proof): "F of that order
map embeds `X_H` into `X`, identifying `u` with `u*`". The piece `Y_u` of `Y_I` over `X_I` and the sample's
`U` both map into one scheme object `top` (here, an object above `F(Jp)`, `infra_83_top_of_order`): `f1 :
Y_u → top`, `f2 : U → top`, agreeing on `X_I` (`inclu ; f1 = toA ; incl ; f2`) and identifying the tested
tuple `d` of the piece with a tuple `u` of `U` (`f1 d = f2 u`). Then `tp(j(d)/X_I)` in `Y_I` equals the
restriction along `toA` of `tp(u/A)`. No arrow `Y_u → U` is needed (and none is claimed by the paper): this
replaces `infra_83_sgt_of_piece_arrow`, whose arrow `h` forced the over-strong range clause
`gY[Y_u] ⊆ F[M.Y]`. -/
theorem infra_83_sgt_of_piece_cospan (P : SingleModelData K) {ν l ρ : Cardinal.{u}}
    {hν : ν ∈ P.eligible} {hl : l ∈ P.eligible} {hρ : ρ ∈ P.eligible}
    {X Yu YI : P.scheme.Object ν hν} {A U : P.scheme.Object l hl} {top : P.scheme.Object ρ hρ}
    (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hν X) (P.scheme.asSystem hν Yu))
    (inclI : SystemArrow K oneVertexShape (P.scheme.asSystem hν X) (P.scheme.asSystem hν YI))
    (j : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu) (P.scheme.asSystem hν YI))
    (hj : SystemArrow.comp inclu j = inclI)
    (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hν X) (P.scheme.asSystem hl A))
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hl A) (P.scheme.asSystem hl U))
    (f1 : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu) (P.scheme.asSystem hρ top))
    (f2 : SystemArrow K oneVertexShape (P.scheme.asSystem hl U) (P.scheme.asSystem hρ top))
    (hh : SystemArrow.comp inclu f1 = SystemArrow.comp (SystemArrow.comp toA incl) f2)
    {idx : Type u} (d : idx → Occurrence K oneVertexShape (P.scheme.asSystem hν Yu))
    (u : idx → Occurrence K oneVertexShape (P.scheme.asSystem hl U))
    (hdu : ∀ k, f1.mapOcc (d k) = f2.mapOcc (u k))
    (hd : #idx < ν) :
    SameGaloisType (asTuple inclI trivial (fun k => j.mapOcc (d k)))
      ((asTuple incl trivial u).restrict toA trivial)
      (Equiv.refl _) (Equiv.refl _) := by
  have h12 : SameGaloisType (asTuple inclu trivial d)
      ((asTuple incl trivial u).restrict toA trivial)
      (Equiv.refl _) (Equiv.refl _) :=
    ⟨ρ, hρ, top, f1, f2, trivial, trivial,
      fun v => congrArg (fun φ : SystemArrow K oneVertexShape _ _ => φ.onVertex v) hh,
      fun k => hdu k⟩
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
end


section
variable {K : AbstractElementaryClass.{u}}

set_option maxHeartbeats 3200000 in
end


section
variable {K : AbstractElementaryClass.{u}}
open FirstOrder.Language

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

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}

end


section
variable {K : AbstractElementaryClass.{u}}
open FirstOrder.Language

set_option maxHeartbeats 3200000 in
/-- **One bounded-list match from template-side piece data (proved assembly).** In ret-sample data
(strong bijective `eX : F(J) → X`, strong `F : Y → F(Jp)` with `F ∘ incl ∘ eX = F(emb)`, a Cor 6.16
family `R` with bijective codes and evaluation `G`), suppose the template piece `X' ≤ Y_u` comes
with: a strong `ψ : X' → F(J₀)` and `e₀ : J₀ ↪o J`; a strong `gY : Y_u → F(Jp)` inside `F[M.Y]`
agreeing on `X'` with `F(emb) ∘ F(e₀) ∘ ψ`; mark positions `m` read as the sample marks; and, for the
**bounded** tuple `d` only, `ν` evaluation codes `code i` read in `gY[X']` whose `G`-translates of
every entry `gY (d s)` again lie in `gY[X']` (`hcnt`: the images of the tested tuple under the
selected retractions, whose representing positions were matched). Paper (Lemma 8.3, "Bounded
horizontal arity"): "Only images of the tested tuple have been placed in `X_H`; closure of the
entire small upper object under these retractions is neither claimed nor needed here." Then there
are `toA`, `h` and `τ` with the square, the mark clause and the count clause of
`infra_83_marked_of_piece_arrows` for `d`. -/
theorem infra_83_one_match_of_piece (P : SingleModelData K)
    {Pr : StationaryPrescription K oneVertexShape P.scheme} {M : MarkedPair K oneVertexShape P.scheme Pr}
    {J Jp J0 : Type u} [LinearOrder J] [Nonempty J] [LinearOrder Jp] [Nonempty Jp]
    [LinearOrder J0] [Nonempty J0] (emb : J ↪o Jp)
    (eX : Language.Embedding K.τ (P.E.obj J).carrier
      ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier)
    (F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
      (P.E.obj Jp).carrier)
    (hsX : K.Strong eX) (hsF : K.Strong F)
    (hF : ∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x)
    (R : ApproximateRetraction K oneVertexShape P.scheme M.hμ M.X M.Y M.incl)
    (code : R.index → (P.E.obj J).carrier)
    (G : (P.E.obj Jp).carrier → (P.E.obj Jp).carrier → (P.E.obj Jp).carrier)
    (heval : ∀ i y, G (P.E.map emb (code i)) (F y) =
      F (M.incl.onVertex PUnit.unit ((R.retr i).onVertex PUnit.unit y)))
    {ν : Cardinal.{u}} {hν : ν ∈ P.eligible} {X' Yu : P.scheme.Object ν hν}
    (ψ : Language.Embedding K.τ ((P.scheme.asSystem hν X').obj PUnit.unit).carrier
      (P.E.obj J0).carrier) (hψ : K.Strong ψ) (e0 : J0 ↪o J)
    (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hν X') (P.scheme.asSystem hν Yu))
    (gY : Language.Embedding K.τ ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier
      (P.E.obj Jp).carrier) (hgY : K.Strong gY)
    (hX : ∀ x, gY (inclu.onVertex PUnit.unit x) = P.E.map emb (P.E.map e0 (ψ x)))
    (m : Fin Pr.n → ((P.scheme.asSystem hν Yu).obj PUnit.unit).carrier)
    (hm : ∀ k, gY (m k) = F (markY M k))
    {cIdx : Type u} (d : ULift.{u} (Fin Pr.n) ⊕ cIdx →
      Occurrence K oneVertexShape (P.scheme.asSystem hν Yu))
    (hdm : ∀ a : ULift.{u} (Fin Pr.n), d (Sum.inl a) = ⟨PUnit.unit, m a.down⟩)
    (hr : ∀ s, gY (d s).2 ∈ Set.range F)
    (hcnt : ν ≤ #{i : R.index // ∀ s, ∃ y, gY (inclu.onVertex PUnit.unit y) =
      G (P.E.map emb (code i)) (gY (d s).2)}) :
    ∃ (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hν X')
        (P.scheme.asSystem M.hμ M.X))
      (τ : ULift.{u} (Fin Pr.n) ≃ M.bIdx)
      (ρ : Cardinal.{u}) (hρ : ρ ∈ P.eligible) (top : P.scheme.Object ρ hρ)
      (f1 : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu) (P.scheme.asSystem hρ top))
      (f2 : SystemArrow K oneVertexShape (P.scheme.asSystem M.hμ M.Y) (P.scheme.asSystem hρ top))
      (u : ULift.{u} (Fin Pr.n) ⊕ cIdx →
        Occurrence K oneVertexShape (P.scheme.asSystem M.hμ M.Y)),
      SystemArrow.comp inclu f1 = SystemArrow.comp (SystemArrow.comp toA M.incl) f2 ∧
      (∀ s, f1.mapOcc (d s) = f2.mapOcc (u s)) ∧
      (∀ a : ULift.{u} (Fin Pr.n), u (Sum.inl a) = M.b (τ a)) ∧
      ν ≤ #{i : R.index // ∀ s, ∃ y, toA.onVertex (u s).1 y =
        (R.retr i).onVertex (u s).1 (u s).2} := by
  obtain ⟨toA, htoA⟩ := infra_83_toA_arrow P X' emb eX F hsX hF ψ hψ e0
  obtain ⟨ρ, hρ, top, φ, hφ⟩ := infra_83_top_of_order P Jp
  choose us hus using hr
  let f1 : SystemArrow K oneVertexShape (P.scheme.asSystem hν Yu) (P.scheme.asSystem hρ top) :=
    ⟨fun _ => φ.comp gY, fun _ => K.strong_trans _ _ hgY hφ, fun h => h.elim⟩
  let f2 : SystemArrow K oneVertexShape (P.scheme.asSystem M.hμ M.Y) (P.scheme.asSystem hρ top) :=
    ⟨fun _ => φ.comp F, fun _ => K.strong_trans _ _ hsF hφ, fun h => h.elim⟩
  have hFi : Function.Injective (fun z => F (M.incl.onVertex PUnit.unit z)) :=
    F.injective.comp (M.incl.onVertex PUnit.unit).injective
  have hsq : ∀ x, F (M.incl.onVertex PUnit.unit (toA.onVertex PUnit.unit x)) =
      gY (inclu.onVertex PUnit.unit x) := fun x => (htoA x).trans (hX x).symm
  refine ⟨toA, Equiv.ulift.trans ((Pr.arity M.hμ M.X).symm.trans M.realEq.symm), ρ, hρ, top, f1, f2,
    fun s => ⟨(d s).1, us s⟩, ?_, fun s => ?_, fun a => ?_, ?_⟩
  · apply SystemArrow.ext
    intro v
    cases v
    ext x
    exact congrArg φ (hsq x).symm
  · show (⟨(d s).1, φ (gY (d s).2)⟩ : Occurrence K oneVertexShape (P.scheme.asSystem hρ top)) =
      ⟨(d s).1, φ (F (us s))⟩
    rw [hus]
  · have h1 : F (us (Sum.inl a)) = F (markY M a.down) := by
      rw [hus, hdm, hm]
    apply Sigma.ext
    · exact Subsingleton.elim _ _
    · exact heq_of_eq (F.injective h1)
  · refine hcnt.trans (Cardinal.mk_subtype_mono fun i hi s => ?_)
    obtain ⟨y, hy⟩ := hi s
    refine ⟨y, hFi ?_⟩
    show F (M.incl.onVertex PUnit.unit (toA.onVertex PUnit.unit y)) =
      F (M.incl.onVertex PUnit.unit ((R.retr i).onVertex PUnit.unit (us s)))
    rw [hsq, hy, ← heval, hus]
end


section
open FirstOrder.Language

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
open FirstOrder.Language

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
`Y_u` with `j(d) = w`: the piece and preimage clauses of `infra_83_one_match_of_piece`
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
`d (inl a) = ⟨*, m a⟩`: the clause `hdm` of `infra_83_one_match_of_piece`. -/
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

/-- **Piece, preimage and mark positions for one bounded list (proved).** For `incl' : X' → Y'` at
level `ν`, a mark `b` indexed by `Fin n` and a bounded `c` (`#cIdx < ν`), there are a piece
`X' ≤ Y_u ≤ Y'`, a preimage `d` of `(b, c)` in `Y_u` and mark positions `m` with
`d (inl a) = ⟨*, m a⟩`: the clauses `hj`, `hjd`, `hdm` of `infra_83_one_match_of_piece`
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

theorem infra_83_equivRange_symm_self {τ : Tau.{u}} {A M : Model τ}
    (f : Language.Embedding τ A.carrier M.carrier) (p : f.toHom.range) (y : A.carrier)
    (hp : (p : M.carrier) = f y) :
    f.equivRange.symm p = y := by
  have : p = f.equivRange y := Subtype.ext (hp.trans (f.equivRange_apply y).symm)
  rw [this]
  exact f.equivRange.left_inv y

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
      (∀ y, ∃ J, y ∈ Piece J) ∧ ∀ J y, y ∈ Piece J → ∃ y', e J y' = y := by
  let R : Finset Z → K.τ.Substructure M.carrier := fun J => (e J).toHom.range
  have hmemR : ∀ J, K.Mem (subM83 (R J)) := fun J =>
    K.iso_closed (M := A J) (N := subM83 (R J)) ⟨(e J).equivRange⟩ (hA J)
  have hsubR : ∀ J, (R J).subtype = (e J).comp (e J).equivRange.symm.toEmbedding := by
    intro J
    ext ⟨x, y, rfl⟩
    simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding]
    rw [infra_83_equivRange_symm_self (e J) _ y rfl]
    rfl
  refine ⟨R, fun J J' h => ?_, fun J => ?_, fun J => ?_, fun x => ?_, fun J y hy => ?_⟩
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
  · obtain ⟨y', hy'⟩ := hy
    exact ⟨y', hy'⟩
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
      (∀ y, ∃ J, y ∈ Piece J) ∧
      ∀ J y, y ∈ Piece J → ∃ s : (F.system I).ι, s.1.card ≤ J.card + 1 ∧
        ∃ x, (F.limit I).canon s x = y := by
  classical
  let i0 : I := Classical.choice ‹Nonempty I›
  let sJ : Finset I → (F.system I).ι := fun J => ⟨insert i0 J, Finset.insert_nonempty _ _⟩
  have hL := F.limit_spec I
  suffices H : ∃ Piece : Finset I → K.τ.Substructure (F.limit I).obj.carrier,
      Monotone Piece ∧ (∀ J, #(Piece J) ≤ lam) ∧
      (∀ J, K.Strong (M := subM83 (Piece J)) (N := (F.limit I).obj) (Piece J).subtype) ∧
      (∀ y, ∃ J, y ∈ Piece J) ∧ ∀ J y, y ∈ Piece J → ∃ y', (F.limit I).canon (sJ J) y' = y by
    obtain ⟨Piece, h1, h2, h3, h4, h5⟩ := H
    exact ⟨Piece, h1, h2, h3, h4, fun J y hy => by
      obtain ⟨y', hy'⟩ := h5 J y hy
      exact ⟨sJ J, Finset.card_insert_le _ _, y', hy'⟩⟩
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
      (∀ y, ∃ J, y ∈ Piece' J) ∧ ∀ J y, y ∈ Piece' J → eq.symm y ∈ Piece J := by
  classical
  obtain ⟨J0⟩ : Nonempty (Finset Z) := ⟨∅⟩
  have hMm : K.Mem M := K.strong_mem_cod _ (hPS J0)
  suffices H : ∃ Piece' : Finset Z → K.τ.Substructure N.carrier,
      Monotone Piece' ∧ (∀ J, #(Piece' J) ≤ lam) ∧
      (∀ J, K.Strong (M := subM83 (Piece' J)) (N := N) (Piece' J).subtype) ∧
      (∀ y, ∃ J, y ∈ Piece' J) ∧ ∀ J y, y ∈ Piece' J → ∃ y' : ↥(Piece J),
        (eq.toEmbedding.comp (Piece J).subtype) y' = y by
    obtain ⟨Piece', h1, h2, h3, h4, h5⟩ := H
    refine ⟨Piece', h1, h2, h3, h4, fun J y hy => ?_⟩
    obtain ⟨y', hy'⟩ := h5 J y hy
    have : eq y'.1 = y := hy'
    rw [← this, Language.Equiv.symm_apply_apply]
    exact y'.2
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
      (∀ y, ∃ J, y ∈ Piece J) ∧
      ∀ J y, y ∈ Piece J → ∃ s : (F.system I).ι, s.1.card ≤ J.card + 1 ∧
        ∃ x, eq ((F.limit I).canon s x) = y := by
  obtain ⟨D, hDk, hDs, hDc⟩ := exists_countable_set_exhaustion (X := I) hI hμ hcof
  obtain ⟨P0, hm, hk, hs, hc, hsup⟩ := infra_83_finPieces_pieces F I hF
  obtain ⟨P1, hm', hk', hs', hc', hsup'⟩ := infra_83_pieces_transport eq P0 hm hk hs hc
  refine ⟨D, P1, monotone_nat_of_le_succ hDs, hDc, hDk, hm', hk', hs', hc', fun J y hy => ?_⟩
  obtain ⟨s, hs, x, hx⟩ := hsup J _ (hsup' J y hy)
  exact ⟨s, hs, x, by rw [hx, Language.Equiv.apply_symm_apply]⟩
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
      (∀ y, ∃ J, y ∈ Piece J) ∧
      ∀ J y, y ∈ Piece J → ∃ s : (F.system I).ι, s.1.card ≤ J.card + 1 ∧
        ∃ x, eq ((F.limit I).canon s x) = y := by
  obtain ⟨D, Piece, h1, h2, h3, h4, h5, h6, h7, h8⟩ := infra_83_template_list_data F I eq rfl
    (P.aleph0_le hI) hI.1.working.countableCof hF
  exact ⟨D, Piece, P.ls_lt hI, h1, h2, h3, h4, h5, h6, h7, h8⟩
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
structure Template83Data (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      P.scheme.Object #I hI)
    (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
        (P.scheme.asSystem hI (Y I hI)))
    (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))) : Type (u + 1) where
  c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m
  hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
      Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ
  hcoh : ∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
      c m' hm' = Hull83.tpResB 3 f (c m hm)
  hY : Hull83.SubHullStrong (psiM P.E Pr.n)
      ((chiM P.E Pr.n).comp ((LS83.pairInlR P.E).comp (LS83.lsInl K)))
      (fun N _ => pairMAdmittedS2 P.E Pr.n N)
  FX : EM83.FinPieces K
  η : EM83.PiecesHom FX (yPieces83 P Pr hc hcoh hY)
  dX : ∀ k, Fin (k + 1) → (FX.obj k).carrier
  eX : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v,
      (((pairTemplate83 FX (yPieces83 P Pr hc hcoh hY) η).present I).obj (Sum.inl v)).carrier ≃[K.τ]
        ((P.scheme.asSystem hI (X I hI)).obj v).carrier
  eY : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v,
      (((pairTemplate83 FX (yPieces83 P Pr hc hcoh hY) η).present I).obj (Sum.inr v)).carrier ≃[K.τ]
        ((P.scheme.asSystem hI (Y I hI)).obj v).carrier
  hincl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v x,
      (incl I hI).onVertex v (eX I hI v x) =
        eY I hI v (((pairTemplate83 FX (yPieces83 P Pr hc hcoh hY) η).present I).edge
          (show (oneVertexShape.{u}).doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x)
  harr : ∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J] (f : I ↪o J)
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
          Occurrence K oneVertexShape (P.scheme.asSystem hJ (Y J hJ))) = mk J hJ i
  hsm : ∀ k, #((yPieces83 P Pr hc hcoh hY).obj k).carrier ≤ ls K
  heY : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      Nonempty (((yPieces83 P Pr hc hcoh hY).limit I).obj.carrier ≃[K.τ]
        (Y I hI).model.carrier)
  hηr : ∀ k y, y ∈ Set.range (η.app k) ↔ y ∈ xSortSet83 P Pr hc hcoh hY k
  hvals : ∀ k a, yPieceVal83 P Pr hc hcoh hY k (η.app k (dX k a)) = (Hull83.witB hc k).v (a, 0)
  hXb : ColimitData83 P FX dX
  hYb : ColimitData83 P (yPieces83 P Pr hc hcoh hY)
      (fun _ a => Quotient.mk _ (FirstOrder.Language.Term.var (a, (1 : Fin 2))))
  hc3 : (∀ (n : ℕ) (κ : Cardinal.{u}),
      Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS3 P Pr N) 3) n c κ) ∧
      S3JointDemand P Pr c
  /-- The full-language hull of an `S2` witness is strong over `τ` (the `L`-pieces `L_k`). -/
  hL : Hull83.HullStrong ((psiM P.E Pr.n).comp ((chiM P.E Pr.n).comp
      ((LS83.pairInlR P.E).comp (LS83.lsInl K)))) (fun N _ => pairMAdmittedS2 P.E Pr.n N)
  /-- Colimit data of the `L`-pieces (paper: `L_H = F(J_H + W_H)`), coordinates `(a, 2)`. -/
  hLb : Nonempty (LColimit83 P Pr hc hcoh hL)
  /-- The base slots are chart points: slot `i` of every bundle satisfies the chart formula
  `θ_i` (slot 0 an `X`-chart point, slot 1 a `Y`-chart point). -/
  hθ : ∀ (m : ℕ) (hm : 0 < m) (a : Fin m) (i : Fin 3),
      (thetaM P.E Pr.n i).relabel (fun _ => (a, i)) ∈ c m hm
  /-- The base slots are increasing in the chart orders: `a < b` gives `ρ_i(a, b)`. -/
  hρ : ∀ (m : ℕ) (hm : 0 < m) (a b : Fin m), a < b → ∀ i : Fin 3,
      (rhoM P.E Pr.n i).relabel ![(a, i), (b, i)] ∈ c m hm
  /-- **The template mark is the class of the mark constants** (paper: the mark of the template is
  the designated term of the mark language): at every support `s` it is the `eY`-value of the
  canonical image of the mark constant `i` of the `Y`-piece at `s`. -/
  hmk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) (i : Fin Pr.n)
      (s : ((yPieces83 P Pr hc hcoh hY).system I).ι),
      mk I hI i = ⟨PUnit.unit, eY I hI PUnit.unit (((yPieces83 P Pr hc hcoh hY).limit I).canon s
        (pairMS2_markY P Pr c hc hcoh hY _ i))⟩

/-- **The template bundle of Lemma 8.3 (existence).** At least one `Template83Data` for the values
`X, Y, incl, mk`. -/
def Template83 (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      P.scheme.Object #I hI)
    (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
        (P.scheme.asSystem hI (Y I hI)))
    (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))) : Prop :=
  Nonempty (Template83Data P Pr X Y incl mk)

/-- **The pieces of a nested list have bounded horizontal arity.** Paper (proof of Lemma 8.3,
"Bounded horizontal arity" and "Removing the arity restriction"): the nested bounded lists are
chosen so that "at each step every entry uses at most a fixed finite number of horizontal indices":
every element of `Piece J` is the value, under the template identification `eY` of `Y_I` with
`F_Y.limit I`, of an element of the finite-support copy of some `s ⊆ I` with
`|s| ≤ |J| + 1` (`J` and the base point of `infra_83_finPieces_pieces`). Without this clause the
width of the entries of `nestedList83 D Piece n` is not bounded by a function of `n`, and the
sample of the matching argument cannot be chosen at a fixed arity. -/
def PieceSupport83 {P : SingleModelData K} {Pr : StationaryPrescription K oneVertexShape P.scheme}
    {X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      P.scheme.Object #I hI}
    {incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
        (P.scheme.asSystem hI (Y I hI))}
    {mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))}
    (T : Template83Data P Pr X Y incl mk) (I : Type u) [LinearOrder I] [Nonempty I]
    (hI : #I ∈ P.eligible) (Piece : Finset I → K.τ.Substructure (Y I hI).model.carrier) : Prop :=
  ∀ (J : Finset I) (y : (Y I hI).model.carrier), y ∈ Piece J →
    ∃ s : ((yPieces83 P Pr T.hc T.hcoh T.hY).system I).ι, s.1.card ≤ J.card + 1 ∧
      ∃ x, (T.eY I hI PUnit.unit : _ ≃[K.τ] (Y I hI).model.carrier)
        (((yPieces83 P Pr T.hc T.hcoh T.hY).limit I).canon s x) = y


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
  obtain ⟨c, hc, hcoh, hYs, FX, ηXY, FL, ηYL, E, dX, hθ, hρ, hηr, hE, hstr, hnat, hvals, hXb, hYb, hc3⟩ :=
    infra_83_pairMS3_joint P Pr
  have hXb' := hXb
  have hYb' := hYb
  have hLs : Hull83.HullStrong ((psiM P.E Pr.n).comp ((chiM P.E Pr.n).comp
      ((LS83.pairInlR P.E).comp (LS83.lsInl K)))) (fun N _ => pairMAdmittedS2 P.E Pr.n N) :=
    fun M _ hM => pairM_hullStrong P.E Pr.n M hM.1.1
  unfold ColimitData83 at hXb hYb
  obtain ⟨chX, hX', hidX, hcompX, ⟨mX, hvX, hmX, -, -, -, gX, -, -, -, hcX, -⟩⟩ := hXb
  obtain ⟨chY, hY', hidY, hcompY, ⟨mY, hvY, hmY, -, -, -, gY, -, -, -, hcY, -⟩⟩ := hYb
  have key : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible), _ :=
    fun I _ _ hI => infra_83_value_pair (J := OCol83.Col (OCol83.phiH hX' I) (OCol83.phiH_comp hX' hcompX I))
      (Z := OCol83.Col (OCol83.phiH hY' I) (OCol83.phiH_comp hY' hcompY I)) P hI rfl (gX I) (hcX I) (gY I) (hcY I) _ _
      (EM83.FinPieces.limit_spec _ I).1 (ηXY.limMap I) (hstr I).1 (mX I) (hmX I).2 (mY I) (hmY I).2
  choose X Y eX eY incl hincl using key
  obtain ⟨b, hbc, hb, -⟩ := infra_83_pairMS2_Y_marks_c P Pr c hc hcoh hYs
  refine ⟨X, Y, fun I _ _ hI => oneVertexArrow (incl I hI) (hincl I hI).1,
    fun I _ _ hI i => ⟨PUnit.unit, eY I hI (b I i)⟩, ⟨⟨c, hc, hcoh, hYs, FX, ηXY, dX,
    fun I _ _ hI _ => eX I hI, fun I _ _ hI _ => eY I hI, fun I _ _ hI v x => (hincl I hI).2 x,
    ?_, fun k => (infra_83_subLangPieces_card _ _ hc hcoh _ hYs k).trans
      (LS83.pairLangM2_functions_le P.E Pr.n), fun I _ _ hI => ⟨eY I hI⟩, hηr, hvals, hXb', hYb', hc3,
    hLs, infra_83_L_colimit_dataT P Pr hc hcoh hLs hθ hρ, hθ, hρ,
    fun I _ _ hI i s => by rw [hbc I s i]; rfl⟩⟩⟩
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
    (T : Template83Data P Pr X Y incl mk) :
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
            (∀ y, ∃ J, y ∈ Piece J) → PieceSupport83 T I hI.2.1 Piece →
            ∀ n, IsRelativelyIsolated (uIdx := ULift.{u} (Fin Pr.n))
              (cIdx := nestedList83 D (fun J => (Piece J : Set (Y I hI.2.1).model.carrier)) n)
              (asTuple (incl I hI.2.1) trivial
                (seqJoint (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down)
                  (fun k => (Y I hI.2.1).occ k.1)))
              (Equiv.refl _)) →
      Lemma83ConclusionIn P.scheme Pr (infra_615_closed P) := by
  intro hS
  refine infra_83_conclusion_of_marked_values_idx P Pr
    (pairTemplate83 T.FX (yPieces83 P Pr T.hc T.hcoh T.hY) T.η) X Y T.eX T.eY incl mk T.hincl T.harr _
    (infra_83_closed_tail P) (fun I _ _ _ hI => ?_)
  obtain ⟨⟨realEq, hr⟩, hIso⟩ := hS I hI
  obtain ⟨D, Piece, hlam, hDm, hDc, hDk, hPm, hPk, hPS, hPc, hPsup⟩ :=
    infra_83_eligible_list_data P (yPieces83 P Pr T.hc T.hcoh T.hY) I hI.2.1
      (T.eY I hI.2.1 PUnit.unit) T.hsm
  exact ⟨ULift.{u} (Fin Pr.n), Equiv.refl _, realEq, hr,
    infra_83_dominated_of_bounded_lists_at P hI (incl I hI.2.1) _ hlam D hDm hDc hDk Piece hPm
      hPk hPS hPc (hIso D Piece hDm hDc hDk hPm hPk hPS hPc hPsup)⟩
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
    (T : Template83Data P Pr X Y incl mk) :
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
            (∀ y, ∃ J, y ∈ Piece J) → PieceSupport83 T I hI.2.1 Piece →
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
      Lemma83ConclusionIn P.scheme Pr (infra_615_closed P) := by
  intro hS
  refine infra_83_full_single_of_template_lists P Pr X Y incl mk T (fun I _ _ _ hI => ⟨(hS I hI).1, ?_⟩)
  intro D Piece hDm hDc hDk hPm hPk hPS hPc hPsup n
  obtain ⟨l, hlC, hlT, hνl, A, U, toA, htoA, inclS, hinclS, ι, r, hιcard, halmost, dU, himg,
    hExt, hIso⟩ := (hS I hI).2 D Piece hDm hDc hDk hPm hPk hPS hPc hPsup n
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
    {ρ : Cardinal.{u}} {hρ : ρ ∈ P.eligible} {top : P.scheme.Object ρ hρ}
    (f1 : SystemArrow K oneVertexShape (P.scheme.asSystem hνC.1 Yu) (P.scheme.asSystem hρ top))
    (f2 : SystemArrow K oneVertexShape (P.scheme.asSystem hlC.1 N.Y) (P.scheme.asSystem hρ top))
    (u : bIdx ⊕ cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hlC.1 N.Y))
    (d : bIdx ⊕ cIdx → Occurrence K oneVertexShape (P.scheme.asSystem hνC.1 Yu))
    (hj : SystemArrow.comp inclu j = incl')
    (hh : SystemArrow.comp inclu f1 = SystemArrow.comp (SystemArrow.comp toA N.incl) f2)
    (hjd : ∀ s, j.mapOcc (d s) = seqJoint b c s)
    (hdu : ∀ s, f1.mapOcc (d s) = f2.mapOcc (u s))
    (hb : ∀ a, u (Sum.inl a) = N.b (τ a))
    (hcount : ν ≤ #{i : R.index // ∀ s, ∃ y, toA.onVertex (u s).1 y =
          (R.retr i).onVertex (u s).1 (u s).2}) :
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
    fun k => u (Sum.inr k)
  have hx : seqJoint (fun a => N.b (τ a)) cU = u := by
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
    exact infra_83_sgt_of_piece_cospan P inclu incl' j hj toA N.incl f1 f2 hh d u hdu hd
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
    (T : Template83Data P Pr X Y incl mk) :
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
            (∀ y, ∃ J, y ∈ Piece J) → PieceSupport83 T I hI.2.1 Piece →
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
              (ρ : Cardinal.{u}) (hρ : ρ ∈ P.eligible) (top : P.scheme.Object ρ hρ)
              (f1 : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 Yu)
                (P.scheme.asSystem hρ top))
              (f2 : SystemArrow K oneVertexShape (P.scheme.asSystem hlC.1 N.Y)
                (P.scheme.asSystem hρ top))
              (u : ULift.{u} (Fin Pr.n) ⊕
                  nestedList83 D (fun J => (Piece J : Set (Y I hI.2.1).model.carrier)) n →
                Occurrence K oneVertexShape (P.scheme.asSystem hlC.1 N.Y))
              (d : ULift.{u} (Fin Pr.n) ⊕
                  nestedList83 D (fun J => (Piece J : Set (Y I hI.2.1).model.carrier)) n →
                Occurrence K oneVertexShape (P.scheme.asSystem hI.2.1 Yu)),
              SystemArrow.comp inclu j = incl I hI.2.1 ∧
              SystemArrow.comp inclu f1 = SystemArrow.comp (SystemArrow.comp toA N.incl) f2 ∧
              (∀ s, j.mapOcc (d s) = seqJoint
                (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down)
                (fun k => (Y I hI.2.1).occ k.1) s) ∧
              (∀ s, f1.mapOcc (d s) = f2.mapOcc (u s)) ∧
              (∀ a, u (Sum.inl a) = N.b (τ a)) ∧
              #I ≤ #{i : R.index // ∀ s, ∃ y, toA.onVertex (u s).1 y =
                (R.retr i).onVertex (u s).1 (u s).2}) →
      Lemma83ConclusionIn P.scheme Pr (infra_615_closed P) := by
  intro hS
  refine infra_83_full_single_of_template_list_matches P Pr X Y incl mk T (fun I _ _ _ hI => ⟨(hS I hI).1, ?_⟩)
  intro D Piece hDm hDc hDk hPm hPk hPS hPc hPsup n
  obtain ⟨N, hlC, hlT, hνl, toA, R, τ, Yu, inclu, j, ρ, hρ, top, f1, f2, u, d, hj, hh, hjd, hdu, hb, hcount⟩ :=
    (hS I hI).2 D Piece hDm hDc hDk hPm hPk hPS hPc hPsup n
  obtain ⟨hcard, -, -⟩ := infra_83_nested_lists (P.aleph0_lt hI.2.1) (P.ls_lt hI.2.1) D hDm hDc
    hDk (fun J => (Piece J : Set (Y I hI.2.1).model.carrier)) hPk
  obtain ⟨ι, r, hι, hal, dU, himg, hExt, hIso⟩ := infra_83_tuple_match_of_piece_arrow P Pr hI.2
    (incl I hI.2.1) (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down)
    (fun k : nestedList83 D (fun J => (Piece J : Set (Y I hI.2.1).model.carrier)) n =>
      (Y I hI.2.1).occ k.1) (hcard n) N hlC hνl toA R τ Yu inclu j f1 f2 u d hj hh hjd hdu hb hcount
  exact ⟨N.μ, hlC, hlT, hνl, N.X, N.Y, toA, trivial, N.incl, trivial, ι, r, hι, hal, dU, himg,
    hExt, hIso⟩
end


section
variable {K : AbstractElementaryClass.{u}}
open FirstOrder.Language

set_option maxHeartbeats 6400000 in
/-- **The template-side piece data of one nested list.** For a closed well-ordered level `I`, an
exhaustion `D`, pieces `Piece` and `n`: a marked sample pair `N` and the template-side piece data
of the nested list `(mk_I, nestedList n)` (see `ListPieceData83`). -/
def ListPieceTail83 (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI)))
    (I : Type u) [LinearOrder I] [Nonempty I]
    (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P) (D : ℕ → Set I)
    (Piece : Finset I → K.τ.Substructure (Y I hI.2.1).model.carrier) (n : ℕ) : Prop :=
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
              (ψ : Language.Embedding K.τ
                ((P.scheme.asSystem hI.2.1 (X I hI.2.1)).obj PUnit.unit).carrier
                (P.E.obj J0).carrier) (e0 : J0 ↪o J)
              (inclu : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 (X I hI.2.1))
                (P.scheme.asSystem hI.2.1 Yu))
              (j : SystemArrow K oneVertexShape (P.scheme.asSystem hI.2.1 Yu)
                (P.scheme.asSystem hI.2.1 (Y I hI.2.1)))
              (gY : Language.Embedding K.τ ((P.scheme.asSystem hI.2.1 Yu).obj PUnit.unit).carrier
                (P.E.obj Jp).carrier)
              (m : Fin Pr.n → ((P.scheme.asSystem hI.2.1 Yu).obj PUnit.unit).carrier)
              (d : ULift.{u} (Fin Pr.n) ⊕
                  nestedList83 D (fun J => (Piece J : Set (Y I hI.2.1).model.carrier)) n →
                Occurrence K oneVertexShape (P.scheme.asSystem hI.2.1 Yu)),
              K.Strong eX ∧ K.Strong F ∧
              (∀ x, F (N.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x) ∧
              (∀ i y, G (P.E.map emb (code i)) (F y) =
                F (N.incl.onVertex PUnit.unit ((R.retr i).onVertex PUnit.unit y))) ∧
              K.Strong ψ ∧ K.Strong gY ∧ (∀ s, gY (d s).2 ∈ Set.range F) ∧
              (∀ x, gY (inclu.onVertex PUnit.unit x) = P.E.map emb (P.E.map e0 (ψ x))) ∧
              #I ≤ #{i : R.index // ∀ s, ∃ y, gY (inclu.onVertex PUnit.unit y) =
                G (P.E.map emb (code i)) (gY (d s).2)} ∧
              (∀ k, gY (m k) = F (markY N k)) ∧
              SystemArrow.comp inclu j = incl I hI.2.1 ∧
              (∀ s, j.mapOcc (d s) = seqJoint
                (fun a : ULift.{u} (Fin Pr.n) => mk I hI.2.1 a.down)
                (fun k => (Y I hI.2.1).occ k.1) s) ∧
              (∀ a, d (Sum.inl a) = ⟨PUnit.unit, m a.down⟩)

set_option maxHeartbeats 6400000 in
/-- **Template-side piece data for the nested lists (the content of `infra_83_bounded_list_match`).**
The hypothesis of `infra_83_full_single_of_template_list_piece_data`, named: for every template
bundle, a realization of the template mark at closed tail levels together with, for each piece system
and nested-list index `n`, a marked sample pair `N` and the template-side piece data of the nested
list `(mk_I, nestedList n)`: the piece `X_I ≤ Y_u ≤ Y_I`, the strong maps `ψ` (`X_I ≅ F(J₀)`),
`e₀ : J₀ ↪o J` and `gY` (agreeing with `F(emb) ∘ F(e₀) ∘ ψ` on `X_I`, inside `F[N.Y]`), the mark
reading `gY ∘ m = F ∘ markY`, and the **bounded** retraction count `hcnt`: at least `#I` codes of
the Cor 6.16 family whose evaluation `G` sends every entry `gY(d s)` of the tested list into `gY[X_I]`.
Paper (Lemma 8.3, "Bounded horizontal arity"): the images of the tested tuple under the selected
retractions lie in the embedded `X_H`; "closure of the entire small upper object under these
retractions is neither claimed nor needed here", so no clause quantifies over all of `Y_u`. -/
def ListPieceData83 (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI)))
      (T : Template83Data P Pr X Y incl mk) : Prop :=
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
            (∀ y, ∃ J, y ∈ Piece J) → PieceSupport83 T I hI.2.1 Piece →
            ∀ n, ListPieceTail83 P Pr X Y incl mk I hI D Piece n

/-- **`full_single` from realization + template-side piece data for the nested lists (proved
reduction).** As `infra_83_full_single_of_template_list_piece_arrows`, with each piece arrow
supplied by `infra_83_one_match_of_piece` from template-side piece data (as in
`infra_83_one_match_of_piece`, now for `c = nestedList n`): a marked sample pair `N` at a closed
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
    (T : Template83Data P Pr X Y incl mk) :
      ListPieceData83 P Pr X Y incl mk T →
      Lemma83ConclusionIn P.scheme Pr (infra_615_closed P) := by
  intro hS
  unfold ListPieceData83 at hS
  refine infra_83_full_single_of_template_list_piece_arrows P Pr X Y incl mk T (fun I _ _ _ hI => ⟨(hS I hI).1, ?_⟩)
  intro D Piece hDm hDc hDk hPm hPk hPS hPc hPsup n
  obtain ⟨N, hlC, hlT, hνl, J, Jp, J0, i1, i2, i3, i4, i5, i6, emb, eX, F, R, code, G, Yu, ψ, e0,
    inclu, j, gY, m, d, hsX, hsF, hF, hev, hψ, hgY, hr, hX, hcnt, hm, hj, hjd, hdm⟩ :=
    (hS I hI).2 D Piece hDm hDc hDk hPm hPk hPS hPc hPsup n
  obtain ⟨toA, τ, ρ, hρ, top, f1, f2, u, hsq, hdu, hτ, hcount⟩ := infra_83_one_match_of_piece P emb
    eX F hsX hsF hF R code G hev ψ hψ e0 inclu gY hgY hX m hm d hdm hr hcnt
  exact ⟨N, hlC, hlT, hνl, toA, R, τ, Yu, inclu, j, ρ, hρ, top, f1, f2, u, d, hj, hsq, hjd, hdu, hτ,
    hcount⟩
end

end AEC
