module

public import AEC.Section8.XSortPieces83
public import AEC.Section8.MarkedPairTransport
public import AEC.Section8.Lemma83Single
public import AEC.Section8.Results

@[expose] public section

/-!
# Lemma 8.3 (P.scheme): assembly of the faithful conclusion from marked template values

`infra_83_conclusion_of_marked_values`: a pair template `F^b` on the doubled one-vertex shape with
values `X_I ≤ Y_I` (presentations `eX`, `eY`, edge = inclusion), mark occurrences `mk_I`, and
order embeddings acting by commuting arrows `F^b(f)` that preserve the marks (exactly the data of
`infra_83_pair_template_clauses`) gives the faithful `Lemma83Conclusion` on any tail `T` of
eligible levels on which the values (on well-orders) are marked pairs (the mark realizes the prescribed type
under some identification `realEq` of positions, and `Y_I` is all-dominated over `X_I + mk_I`). Clause (3) is
`infra_83_clause3_single`. So `infra_83_lemma_8_3_full_single` reduces to the marked-pair
property of the template values (`infra_83_bounded_arity_free`, `infra_83_all_dominated`).
-/

universe u

open Cardinal FirstOrder
namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- **Assembly of faithful Lemma 8.3 from marked template values (proved).** -/
theorem infra_83_conclusion_of_marked_values (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (F : TermTemplate K oneVertexShape.{u}.doubled)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      P.scheme.Object #I hI)
    (eX : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v,
      ((F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
        ((P.scheme.asSystem hI (X I hI)).obj v).carrier)
    (eY : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v,
      ((F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
        ((P.scheme.asSystem hI (Y I hI)).obj v).carrier)
    (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
        (P.scheme.asSystem hI (Y I hI)))
    (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI)))
    (hincl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v x,
      (incl I hI).onVertex v (eX I hI v x) =
        eY I hI v ((F.present I).edge
          (show (oneVertexShape.{u}).doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x))
    (harr : ∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J]
      (f : I ↪o J) (hI : #I ∈ P.eligible) (hJ : #J ∈ P.eligible),
      ∃ (onX : SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hJ (X J hJ)))
        (onY : SystemArrow K oneVertexShape (P.scheme.asSystem hI (Y I hI))
          (P.scheme.asSystem hJ (Y J hJ))),
        SystemArrow.comp (incl I hI) onY = SystemArrow.comp onX (incl J hJ) ∧
        (∀ v x, onX.onVertex v (eX I hI v x) =
          eX J hJ v ((F.onOrder f).onVertex (Sum.inl v) x)) ∧
        (∀ v x, onY.onVertex v (eY I hI v x) =
          eY J hJ v ((F.onOrder f).onVertex (Sum.inr v) x)) ∧
        ∀ i, (⟨(mk I hI i).1, onY.onVertex (mk I hI i).1 (mk I hI i).2⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem hJ (Y J hJ))) = mk J hJ i)
    (T : Set Cardinal.{u}) (hT : Tail P.scheme.eligible T)
    (hmark : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
      ∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign (Tail.mem hT hI) (X I (Tail.mem hT hI))).idx,
      SameGaloisType (asTuple (incl I (Tail.mem hT hI)) trivial
            (fun j : ULift.{u} (Fin Pr.n) => mk I (Tail.mem hT hI) j.down))
          (Pr.assign (Tail.mem hT hI) (X I (Tail.mem hT hI))) realEq (Equiv.refl _) ∧
        AllDominated (incl I (Tail.mem hT hI)) trivial (ULift.{u} (Fin Pr.n))
          (fun j => mk I (Tail.mem hT hI) j.down))
    (hTR : T ⊆ infra_615_closed P := by exact fun _ h => h.2) :
    Lemma83ConclusionIn P.scheme Pr (infra_615_closed P) := by
  let val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
      #I ∈ T → MarkedPair K oneVertexShape P.scheme Pr := fun I _ _ _ hI =>
    ⟨#I, Tail.mem hT hI, X I (Tail.mem hT hI), Y I (Tail.mem hT hI), incl I (Tail.mem hT hI),
      trivial, ULift.{u} (Fin Pr.n), fun j => mk I (Tail.mem hT hI) j.down,
      (hmark I hI).choose, (hmark I hI).choose_spec.1, (hmark I hI).choose_spec.2⟩
  refine ⟨F, T, hT, val, fun I _ _ _ hI => eX I (Tail.mem hT hI),
    fun I _ _ _ hI => eY I (Tail.mem hT hI), hTR,
    fun I _ _ _ hI => ⟨rfl, fun v x => hincl I (Tail.mem hT hI) v x,
      fun _ _ h => h.elim, fun _ _ h => h.elim⟩,
    fun I J _ _ _ _ _ _ f hI hJ => ?_,
    infra_83_clause3_single P Pr T val (fun _ _ _ _ _ => rfl)⟩
  obtain ⟨onX, onY, hc, hX, hY, hm⟩ := harr I J f (Tail.mem hT hI) (Tail.mem hT hJ)
  exact ⟨⟨onX, onY, trivial, trivial, hc, Equiv.refl _, fun j => hm j.down⟩, hX, hY⟩

/-- **Assembly, prescribed-index form (proved).** As `infra_83_conclusion_of_marked_values`,
but the marks of the value at `I` are indexed by the prescribed tuple's coordinates
`(Pr.assign X_I).idx` (through `Pr.arity`), with `realEq = id` — the indexing of the
Lemma 8.2 (1) marked pairs (`infra_82_marked_pair_exists`), so the values can be compared with
them by `infra_83_marked_of_sub` without reindexing. -/
theorem infra_83_conclusion_of_marked_values_assign (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (F : TermTemplate K oneVertexShape.{u}.doubled)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      P.scheme.Object #I hI)
    (eX : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v,
      ((F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
        ((P.scheme.asSystem hI (X I hI)).obj v).carrier)
    (eY : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v,
      ((F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
        ((P.scheme.asSystem hI (Y I hI)).obj v).carrier)
    (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
        (P.scheme.asSystem hI (Y I hI)))
    (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI)))
    (hincl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v x,
      (incl I hI).onVertex v (eX I hI v x) =
        eY I hI v ((F.present I).edge
          (show (oneVertexShape.{u}).doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x))
    (harr : ∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J]
      (f : I ↪o J) (hI : #I ∈ P.eligible) (hJ : #J ∈ P.eligible),
      ∃ (onX : SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hJ (X J hJ)))
        (onY : SystemArrow K oneVertexShape (P.scheme.asSystem hI (Y I hI))
          (P.scheme.asSystem hJ (Y J hJ))),
        SystemArrow.comp (incl I hI) onY = SystemArrow.comp onX (incl J hJ) ∧
        (∀ v x, onX.onVertex v (eX I hI v x) =
          eX J hJ v ((F.onOrder f).onVertex (Sum.inl v) x)) ∧
        (∀ v x, onY.onVertex v (eY I hI v x) =
          eY J hJ v ((F.onOrder f).onVertex (Sum.inr v) x)) ∧
        ∀ i, (⟨(mk I hI i).1, onY.onVertex (mk I hI i).1 (mk I hI i).2⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem hJ (Y J hJ))) = mk J hJ i)
    (T : Set Cardinal.{u}) (hT : Tail P.scheme.eligible T)
    (hmark : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ T),
      SameGaloisType (asTuple (incl I (Tail.mem hT hI)) trivial
            (fun j => mk I (Tail.mem hT hI) (Pr.arity (Tail.mem hT hI) (X I (Tail.mem hT hI)) j)))
          (Pr.assign (Tail.mem hT hI) (X I (Tail.mem hT hI))) (Equiv.refl _) (Equiv.refl _) ∧
        AllDominated (incl I (Tail.mem hT hI)) trivial
          (Pr.assign (Tail.mem hT hI) (X I (Tail.mem hT hI))).idx
          (fun j => mk I (Tail.mem hT hI) (Pr.arity (Tail.mem hT hI) (X I (Tail.mem hT hI)) j)))
    (hTR : T ⊆ infra_615_closed P := by exact fun _ h => h.2) :
    Lemma83ConclusionIn P.scheme Pr (infra_615_closed P) := by
  let val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
      #I ∈ T → MarkedPair K oneVertexShape P.scheme Pr := fun I _ _ _ hI =>
    ⟨#I, Tail.mem hT hI, X I (Tail.mem hT hI), Y I (Tail.mem hT hI), incl I (Tail.mem hT hI),
      trivial, (Pr.assign (Tail.mem hT hI) (X I (Tail.mem hT hI))).idx,
      fun j => mk I (Tail.mem hT hI) (Pr.arity (Tail.mem hT hI) (X I (Tail.mem hT hI)) j),
      Equiv.refl _, (hmark I hI).1, (hmark I hI).2⟩
  refine ⟨F, T, hT, val, fun I _ _ _ hI => eX I (Tail.mem hT hI),
    fun I _ _ _ hI => eY I (Tail.mem hT hI), hTR,
    fun I _ _ _ hI => ⟨rfl, fun v x => hincl I (Tail.mem hT hI) v x,
      fun _ _ h => h.elim, fun _ _ h => h.elim⟩,
    fun I J _ _ _ _ _ _ f hI hJ => ?_,
    infra_83_clause3_single P Pr T val (fun _ _ _ _ _ => rfl)⟩
  obtain ⟨onX, onY, hc, hX, hY, hm⟩ := harr I J f (Tail.mem hT hI) (Tail.mem hT hJ)
  refine ⟨⟨onX, onY, trivial, trivial, hc,
    (Pr.arity (Tail.mem hT hI) (X I (Tail.mem hT hI))).trans
      (Pr.arity (Tail.mem hT hJ) (X J (Tail.mem hT hJ))).symm, fun j => ?_⟩, hX, hY⟩
  refine (hm _).trans ?_
  show mk J _ _ = mk J _ (Pr.arity _ _ ((Pr.arity _ _).symm _))
  rw [Equiv.apply_symm_apply]

/-- **Realizing the prescribed type propagates down the template (proved).** For pair-template
data whose order embeddings act by commuting arrows preserving the marks (as in
`infra_83_pair_template_clauses`), if the value at `J` realizes `p_{X_J}` then so does the value
at every `I` with an order embedding `I ↪o J` (`infra_83_realizes_descend`, across levels). So
`infra_83_bounded_arity_free` only needs the values on a cofinal class of levels. -/
theorem infra_83_values_realize_down (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      P.scheme.Object #I hI)
    (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
        (P.scheme.asSystem hI (Y I hI)))
    (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI)))
    (harr : ∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J]
      (f : I ↪o J) (hI : #I ∈ P.eligible) (hJ : #J ∈ P.eligible),
      ∃ (onX : SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hJ (X J hJ)))
        (onY : SystemArrow K oneVertexShape (P.scheme.asSystem hI (Y I hI))
          (P.scheme.asSystem hJ (Y J hJ))),
        SystemArrow.comp (incl I hI) onY = SystemArrow.comp onX (incl J hJ) ∧
        ∀ i, (⟨(mk I hI i).1, onY.onVertex (mk I hI i).1 (mk I hI i).2⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem hJ (Y J hJ))) = mk J hJ i)
    (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J] (f : I ↪o J)
    (hI : #I ∈ P.eligible) (hJ : #J ∈ P.eligible)
    (hJr : ∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hJ (X J hJ)).idx,
      SameGaloisType (asTuple (incl J hJ) trivial (fun j : ULift.{u} (Fin Pr.n) => mk J hJ j.down))
        (Pr.assign hJ (X J hJ)) realEq (Equiv.refl _)) :
    ∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hI (X I hI)).idx,
      SameGaloisType (asTuple (incl I hI) trivial (fun j : ULift.{u} (Fin Pr.n) => mk I hI j.down))
        (Pr.assign hI (X I hI)) realEq (Equiv.refl _) := by
  obtain ⟨onX, onY, hc, hm⟩ := harr I J f hI hJ
  obtain ⟨realEq', hr'⟩ := hJr
  exact infra_83_realizes_descend P Pr (incl I hI) (incl J hJ) onX onY hc
    (fun j : ULift.{u} (Fin Pr.n) => mk I hI j.down)
    (fun j : ULift.{u} (Fin Pr.n) => mk J hJ j.down) (Equiv.refl _) (fun j => hm j.down)
    realEq' hr'

/-- **Faithful Lemma 8.3 from realizing values with onto prime arrows (proved reduction).** For
pair-template data as in `infra_83_pair_template_clauses` and a tail `T` inside the Lemma 8.2 tail
(`infra_78_closedTail P ∩ infra_615_closed P`), `Lemma83Conclusion` follows once, at every
well-order `I` with `#I ∈ T`, (R) the mark `mk_I` realizes `p_{X_I}` and (O) every arrow
`Y'' → Y_I` over `X_I` carrying the mark of a pair over `X_I` to `mk_I` is onto. All-domination is
then `infra_83_dominated_of_realizes_onto'` (primeness of the Theorem 7.9 pair), and the rest is
`infra_83_conclusion_of_marked_values`. Open inputs: (R) = `infra_83_bounded_arity_free`,
(O) = the remaining part of `infra_83_all_dominated`. -/
theorem infra_83_conclusion_of_realizing_onto_values (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (F : TermTemplate K oneVertexShape.{u}.doubled)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      P.scheme.Object #I hI)
    (eX : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v,
      ((F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
        ((P.scheme.asSystem hI (X I hI)).obj v).carrier)
    (eY : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v,
      ((F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
        ((P.scheme.asSystem hI (Y I hI)).obj v).carrier)
    (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
        (P.scheme.asSystem hI (Y I hI)))
    (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI)))
    (hincl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible) v x,
      (incl I hI).onVertex v (eX I hI v x) =
        eY I hI v ((F.present I).edge
          (show (oneVertexShape.{u}).doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x))
    (harr : ∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J]
      (f : I ↪o J) (hI : #I ∈ P.eligible) (hJ : #J ∈ P.eligible),
      ∃ (onX : SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hJ (X J hJ)))
        (onY : SystemArrow K oneVertexShape (P.scheme.asSystem hI (Y I hI))
          (P.scheme.asSystem hJ (Y J hJ))),
        SystemArrow.comp (incl I hI) onY = SystemArrow.comp onX (incl J hJ) ∧
        (∀ v x, onX.onVertex v (eX I hI v x) =
          eX J hJ v ((F.onOrder f).onVertex (Sum.inl v) x)) ∧
        (∀ v x, onY.onVertex v (eY I hI v x) =
          eY J hJ v ((F.onOrder f).onVertex (Sum.inr v) x)) ∧
        ∀ i, (⟨(mk I hI i).1, onY.onVertex (mk I hI i).1 (mk I hI i).2⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem hJ (Y J hJ))) = mk J hJ i)
    (T : Set Cardinal.{u}) (hT : Tail P.scheme.eligible T)
    (hT0 : T ⊆ infra_78_closedTail P ∩ infra_615_closed P)
    (hRO : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
      (∃ realEq : ULift.{u} (Fin Pr.n) ≃
          (Pr.assign (Tail.mem hT hI) (X I (Tail.mem hT hI))).idx,
        SameGaloisType (asTuple (incl I (Tail.mem hT hI)) trivial
            (fun j : ULift.{u} (Fin Pr.n) => mk I (Tail.mem hT hI) j.down))
          (Pr.assign (Tail.mem hT hI) (X I (Tail.mem hT hI))) realEq (Equiv.refl _)) ∧
      ∀ (Y'' : P.scheme.Object #I (Tail.mem hT hI))
        (incl'' : SystemArrow K oneVertexShape (P.scheme.asSystem _ (X I (Tail.mem hT hI)))
          (P.scheme.asSystem _ Y''))
        (b'' : ULift.{u} (Fin Pr.n) → Occurrence K oneVertexShape (P.scheme.asSystem _ Y''))
        (h : SystemArrow K oneVertexShape (P.scheme.asSystem _ Y'')
          (P.scheme.asSystem _ (Y I (Tail.mem hT hI)))),
        SystemArrow.comp incl'' h = incl I (Tail.mem hT hI) →
          (∀ j, h.mapOcc (b'' j) = mk I (Tail.mem hT hI) j.down) →
          ∀ v, Function.Surjective (h.onVertex v)) :
    Lemma83ConclusionIn P.scheme Pr (infra_615_closed P) := by
  refine infra_83_conclusion_of_marked_values P Pr F X Y eX eY incl mk hincl harr T hT
    (fun I _ _ _ hI => ?_) (fun _ h => (hT0 h).2)
  obtain ⟨⟨realEq, hr⟩, honto⟩ := hRO I hI
  exact ⟨realEq, hr, infra_83_dominated_of_realizes_onto' P Pr (hT0 hI) (incl I (Tail.mem hT hI))
    (fun j : ULift.{u} (Fin Pr.n) => mk I (Tail.mem hT hI) j.down) realEq hr honto⟩

/-- **Realizing the prescribed type on a cofinal class of levels suffices (proved).** If above
every eligible level there is an eligible level `μ` at which the values on all well-orders of
size `μ` realize `p`, then the values on all well-orders of eligible size do: embed `I` as the
left summand of `I ⊕ₗ μ.ord.ToType` (size `μ`) and use `infra_83_values_realize_down`. -/
theorem infra_83_values_realize_of_cofinal (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      P.scheme.Object #I hI)
    (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
        (P.scheme.asSystem hI (Y I hI)))
    (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
      Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI)))
    (harr : ∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J]
      (f : I ↪o J) (hI : #I ∈ P.eligible) (hJ : #J ∈ P.eligible),
      ∃ (onX : SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hJ (X J hJ)))
        (onY : SystemArrow K oneVertexShape (P.scheme.asSystem hI (Y I hI))
          (P.scheme.asSystem hJ (Y J hJ))),
        SystemArrow.comp (incl I hI) onY = SystemArrow.comp onX (incl J hJ) ∧
        ∀ i, (⟨(mk I hI i).1, onY.onVertex (mk I hI i).1 (mk I hI i).2⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem hJ (Y J hJ))) = mk J hJ i)
    (hcof : ∀ κ : Cardinal.{u}, κ ∈ P.eligible → ∃ μ, κ ≤ μ ∧ ∃ hμ : μ ∈ P.eligible,
      ∀ (J : Type u) [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hJ : #J ∈ P.eligible),
        #J = μ →
        ∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hJ (X J hJ)).idx,
          SameGaloisType
            (asTuple (incl J hJ) trivial (fun j : ULift.{u} (Fin Pr.n) => mk J hJ j.down))
            (Pr.assign hJ (X J hJ)) realEq (Equiv.refl _))
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ P.eligible) :
    ∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hI (X I hI)).idx,
      SameGaloisType (asTuple (incl I hI) trivial (fun j : ULift.{u} (Fin Pr.n) => mk I hI j.down))
        (Pr.assign hI (X I hI)) realEq (Equiv.refl _) := by
  obtain ⟨μ, hle, hμ, H⟩ := hcof #I hI
  have hcard : #(I ⊕ₗ μ.ord.ToType) = μ := by
    show #(I ⊕ μ.ord.ToType) = μ
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ord_toType]
    exact Cardinal.add_eq_right (P.aleph0_le hμ) hle
  have hJ : #(I ⊕ₗ μ.ord.ToType) ∈ P.eligible := by rw [hcard]; exact hμ
  exact infra_83_values_realize_down P Pr X Y incl mk harr I (I ⊕ₗ μ.ord.ToType)
    (sumLexEmbedLeftIncl I _) hI hJ (H _ hJ hcard)

/-- The Lemma 8.2 tail `infra_78_closedTail P ∩ infra_615_closed P` is a tail of eligible levels. -/
theorem infra_83_closed_tail (P : SingleModelData K) :
    Tail P.scheme.eligible (infra_78_closedTail P ∩ infra_615_closed P) :=
  ⟨fun μ hμ => hμ.1.1, fun κ => by
    obtain ⟨μ, hκμ, h1, h2⟩ := infra_79_tail P κ
    exact ⟨μ, hκμ, h1, h2⟩⟩

/-- **Lemma 8.3 (P.scheme) reduced to the marked-pair property of the constructed template.**
For the pair template of `infra_83_pair_template_clauses` (some `F^b`, values `X_I ≤ Y_I`, marks
`mk_I`, clauses (1)-(2) proved), `Lemma83Conclusion` holds as soon as, on the Lemma 8.2 tail,
the values (R) realize `p_{X_I}` and (O) have onto prime arrows
(`infra_83_conclusion_of_realizing_onto_values`). -/
theorem infra_83_full_single_reduction (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (F : TermTemplate K oneVertexShape.{u}.doubled)
      (X Y : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        P.scheme.Object #I hI)
      (incl : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        SystemArrow K oneVertexShape (P.scheme.asSystem hI (X I hI))
          (P.scheme.asSystem hI (Y I hI)))
      (mk : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I ∈ P.eligible),
        Fin Pr.n → Occurrence K oneVertexShape (P.scheme.asSystem hI (Y I hI))),
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          (hI : #I ∈ infra_78_closedTail P ∩ infra_615_closed P),
        (∃ realEq : ULift.{u} (Fin Pr.n) ≃ (Pr.assign hI.1.1 (X I hI.1.1)).idx,
          SameGaloisType (asTuple (incl I hI.1.1) trivial
              (fun j : ULift.{u} (Fin Pr.n) => mk I hI.1.1 j.down))
            (Pr.assign hI.1.1 (X I hI.1.1)) realEq (Equiv.refl _)) ∧
        ∀ (Y'' : P.scheme.Object #I hI.1.1)
          (incl'' : SystemArrow K oneVertexShape (P.scheme.asSystem _ (X I hI.1.1))
            (P.scheme.asSystem _ Y''))
          (b'' : ULift.{u} (Fin Pr.n) → Occurrence K oneVertexShape (P.scheme.asSystem _ Y''))
          (h : SystemArrow K oneVertexShape (P.scheme.asSystem _ Y'')
            (P.scheme.asSystem _ (Y I hI.1.1))),
          SystemArrow.comp incl'' h = incl I hI.1.1 →
            (∀ j, h.mapOcc (b'' j) = mk I hI.1.1 j.down) →
            ∀ v, Function.Surjective (h.onVertex v)) →
      Lemma83ConclusionIn P.scheme Pr (infra_615_closed P) := by
  obtain ⟨F, X, Y, eX, eY, incl, mk, hincl, harr⟩ := infra_83_pair_template_clauses P Pr
  exact ⟨F, X, Y, incl, mk, fun hRO => infra_83_conclusion_of_realizing_onto_values P Pr F X Y
    eX eY incl mk hincl harr _ (infra_83_closed_tail P) subset_rfl hRO⟩

end AEC
