module

public import AEC.Section7.General615
public import AEC.Section5.Results

@[expose] public section

/-!
# The instance `G = F` of Proposition 6.15's presentation data (Corollary 6.16)

For `G = F` the orders at which `G(J)` is an object are the padded orders (Lemma 5.4, aec.tex 2152:
"Consequently F (I) is an object whenever I has eligible cardinality µ and contains a well-ordered subset of
cardinality µ. We call such an order padded. Order embeddings between padded orders induce arrows, also
between different eligible levels. If the diagram conditions of the package hold, diagrams on bounded term
lists in padded orders are natural as well."). The strips are built from padded orders, as aec.tex 3345
does ("We may take J, Z, and a further order W, to be padded dense orders. Padding means that the order has a
well-ordered subset of its own cardinality. In addition, W has many disjoint convex substrips, each of the
level size."), so every `S ∪ V` used at aec.tex 4828 is padded.
-/

universe u

open Cardinal FirstOrder

namespace AEC.General

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- Padding transfers along an order embedding into an order of the same cardinality (Lemma 5.4:
"Their images are well-ordered; if necessary, enlarge each image by a padding subset in the target"). This
is the `adm_mono` field of the presentation data for `G = F`. -/
theorem isPadded_of_embedding {I J : Type u} [LinearOrder I] [LinearOrder J] (hI : IsPadded I)
    (f : I ↪o J) (h : #J = #I) : IsPadded J := by
  obtain ⟨s, hs, hwf⟩ := hI.padded
  refine ⟨⟨f '' s, ?_, ?_⟩⟩
  · rw [Cardinal.mk_image_eq f.injective, hs, h]
  · let g : ↥(f '' s) → ↥s := fun x => ⟨Classical.choose x.2, (Classical.choose_spec x.2).1⟩
    have hg : ∀ x : ↥(f '' s), f (g x) = x := fun x => (Classical.choose_spec x.2).2
    have hrel : RelEmbedding ((· < ·) : ↥(f '' s) → ↥(f '' s) → Prop) ((· < ·) : ↥s → ↥s → Prop) :=
      { toFun := g
        inj' := fun x y hxy => Subtype.ext (by rw [← hg x, ← hg y, hxy])
        map_rel_iff' := fun {x y} => by
          change (g x : I) < (g y : I) ↔ (x : J) < (y : J)
          rw [← f.lt_iff_lt, hg x, hg y] }
    exact hrel.wellFounded hwf

/-- A substrip built padded makes every `S ∪ V` with bounded `S` padded: `S ∪ V ⊇ V` has the cardinality
`µ` of `V`. This is the hypothesis `hVadm` of `general_proposition_6_15` for `G = F`. -/
theorem isPadded_union_bounded {Γ : Type u} [LinearOrder Γ] {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (V : Set Γ) (hV : IsPadded ↥V) (hVc : #V = μ) (S0 : Set Γ) (hS0 : #S0 < μ) :
    IsPadded ↥(S0 ∪ V) := by
  refine isPadded_of_embedding hV
    (OrderEmbedding.ofStrictMono (fun x => ⟨x.1, Set.subset_union_right x.2⟩) (fun _ _ h => h)) ?_
  rw [hVc]
  refine le_antisymm ((mk_union_le _ _).trans ?_) (hVc ▸ mk_le_mk_of_subset Set.subset_union_right)
  rw [hVc]; exact (add_eq_right hμ hS0.le).le

/-- **Directed unions (`general_54_directed_union`).** Lemma 5.4 (aec.tex 2150): "Every nonempty directed family of
inclusion subobjects at that level, whose union has total cardinality µ, has an object as its union, with arrow
inclusions and the common-upper-bound conclusion, including into an eligible larger level." Proof (2154): induction
on the cardinality of the index set; finite and countable families reduce to a member or a cofinal sequence;
uncountable `τ`: a continuous increasing union of directed subfamilies of size `< τ`, a chain of arrows by the
common-upper-bound part, and the chain clause of Definition 5.2(1). -/
theorem general_54_directed_union (W : WorkingScheme K S) (hW : IsWorkingPackage W) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (index : Type u) [Preorder index] [IsDirected index (· ≤ ·)] [Nonempty index]
    (obj : index → W.Object μ hμ)
    (le : ∀ i j : index, i ≤ j → SystemArrow K S (W.asSystem hμ (obj i)) (W.asSystem hμ (obj j)))
    (le_arrow : ∀ i j h, W.permitted (X := obj i) (Y := obj j) (le i j h))
    (hid : ∀ i, le i i le_rfl = SystemArrow.refl _)
    (hcomp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      SystemArrow.comp (le i j hij) (le j k hjk) = le i k (hij.trans hjk))
    (hcov : ∃ A : Set (Σ i, Occurrence K S (W.asSystem hμ (obj i))), #A ≤ μ ∧
      ∀ i (x : Occurrence K S (W.asSystem hμ (obj i))), ∃ p, p ∈ A ∧ ∃ (k : index) (hik : i ≤ k)
        (hpk : p.1 ≤ k),
        (⟨x.1, (le i k hik).onVertex x.1 x.2⟩ : Occurrence K S (W.asSystem hμ (obj k))) =
          ⟨p.2.1, (le p.1 k hpk).onVertex p.2.1 p.2.2⟩) :
    ∃ U : W.Object μ hμ,
      ∃ incl : (i : index) → SystemArrow K S (W.asSystem hμ (obj i)) (W.asSystem hμ U),
        (∀ i, W.permitted (X := obj i) (Y := U) (incl i)) ∧
        (∀ i j (h : i ≤ j), SystemArrow.comp (le i j h) (incl j) = incl i) ∧
        (∀ v (x : ((W.asSystem hμ U).obj v).carrier), ∃ i y, (incl i).onVertex v y = x) ∧
        ∀ {ν : Cardinal.{u}} (hν : ν ∈ W.eligible) (Z : W.Object ν hν)
          (toZ : (i : index) → SystemArrow K S (W.asSystem hμ (obj i)) (W.asSystem hν Z)),
          (∀ i, W.permitted (X := obj i) (Y := Z) (toZ i)) →
          (∀ i j (h : i ≤ j), SystemArrow.comp (le i j h) (toZ j) = toZ i) →
          μ ≤ ν →
          ∃ toU : SystemArrow K S (W.asSystem hμ U) (W.asSystem hν Z),
            W.permitted (X := U) (Y := Z) toU ∧ ∀ i, SystemArrow.comp (incl i) toU = toZ i := by
  sorry

/-- **Well-ordered subsets of a padded order (`general_54_wellOrdered_directed`).** Lemma 5.4 (aec.tex 2160): "Fix a
well-ordered subset J₀ ⊆ I of size µ. Let J consist of all well-ordered subsets of I of size µ. A union of two
well-ordered subsets is well-ordered ... Thus J is directed under inclusion. Every finite subset of I is contained
in a member, namely its union with J₀." -/
theorem general_54_wellOrdered_directed {I : Type u} [LinearOrder I] [IsPadded I] (F0 : Set I) (hF0 : F0.Finite)
    (J₁ J₂ : Set I) (h₁ : #J₁ = #I ∧ WellFounded ((· < ·) : J₁ → J₁ → Prop))
    (h₂ : #J₂ = #I ∧ WellFounded ((· < ·) : J₂ → J₂ → Prop)) :
    (∃ J : Set I, #J = #I ∧ WellFounded ((· < ·) : J → J → Prop) ∧ F0 ⊆ J) ∧
    (#↥(J₁ ∪ J₂) = #I ∧ WellFounded ((· < ·) : ↥(J₁ ∪ J₂) → ↥(J₁ ∪ J₂) → Prop)) := by
  refine ⟨?_, le_antisymm (mk_set_le _) (h₁.1 ▸ mk_le_mk_of_subset Set.subset_union_left),
    wellFounded_union_subtype h₁.2 h₂.2⟩
  obtain ⟨J₀, hc, hwf⟩ := IsPadded.padded (I := I)
  refine ⟨J₀ ∪ F0, le_antisymm (mk_set_le _) (hc ▸ mk_le_mk_of_subset Set.subset_union_left),
    wellFounded_union_subtype hwf (subtype_wf_of_isWF hF0.isWF), Set.subset_union_right⟩

/-- The presentation of a padded order `I` of eligible size `µ` (Lemma 5.4): an object `X` identified with
`F(I)` (`e`, compatible with the specified maps), receiving the presentations `P.pres J` of the well-ordered
subsets `J ⊆ I` of size `µ` by permitted arrows that are substitution along `J ⊆ I` (`sub`), with the
common-upper-bound property (`factor`): coherent permitted arrows from all `P.pres J` into an object at an
eligible level `ν ≥ µ` factor through `X` by a permitted arrow. -/
structure PaddedPresentation {W : WorkingScheme K S} (P : TermPresentationData W) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [Nonempty I] (hI : #I = μ) where
  X : W.Object μ hμ
  e : ∀ v, ((W.template.present I).obj v).carrier ≃[K.τ] ((W.asSystem hμ X).obj v).carrier
  e_edge : ∀ {i j : S.Vertex} (h : S.specified i j) (x : ((W.template.present I).obj i).carrier),
    (W.asSystem hμ X).edge h (e i x) = e j ((W.template.present I).edge h x)
  sub : ∀ (J : Set I) [WellFoundedLT ↥J] [Nonempty ↥J] (hJ : #J = μ),
    SystemArrow K S (W.asSystem hμ (P.pres hμ ↥J hJ)) (W.asSystem hμ X)
  sub_permitted : ∀ (J : Set I) [WellFoundedLT ↥J] [Nonempty ↥J] (hJ : #J = μ),
    W.permitted (X := P.pres hμ ↥J hJ) (Y := X) (sub J hJ)
  sub_e : ∀ (J : Set I) [WellFoundedLT ↥J] [Nonempty ↥J] (hJ : #J = μ) v x,
    (sub J hJ).onVertex v (P.e hμ ↥J hJ v x) =
      e v ((W.template.onOrder (OrderEmbedding.subtype (· ∈ J))).onVertex v x)
  factor : ∀ {ν : Cardinal.{u}} (hν : ν ∈ W.eligible) (Z : W.Object ν hν)
    (toZ : ∀ (J : Set I) [WellFoundedLT ↥J] [Nonempty ↥J] (hJ : #J = μ),
      SystemArrow K S (W.asSystem hμ (P.pres hμ ↥J hJ)) (W.asSystem hν Z)),
    (∀ (J : Set I) [WellFoundedLT ↥J] [Nonempty ↥J] (hJ : #J = μ),
      W.permitted (X := P.pres hμ ↥J hJ) (Y := Z) (toZ J hJ)) →
    (∀ (J J' : Set I) [WellFoundedLT ↥J] [Nonempty ↥J] [WellFoundedLT ↥J'] [Nonempty ↥J'] (hJ : #J = μ)
      (hJ' : #J' = μ) (h : J ⊆ J') v x,
      (toZ J hJ).onVertex v (P.e hμ ↥J hJ v x) =
        (toZ J' hJ').onVertex v (P.e hμ ↥J' hJ' v
          ((W.template.onOrder (setInclusionOrderEmbed h)).onVertex v x))) →
    μ ≤ ν →
    ∃ toU : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Z),
      W.permitted (X := X) (Y := Z) toU ∧
      ∀ (J : Set I) [WellFoundedLT ↥J] [Nonempty ↥J] (hJ : #J = μ),
        SystemArrow.comp (sub J hJ) toU = toZ J hJ

/-- **Padded presentations are objects (`general_54_padded_object`).** Lemma 5.4 (aec.tex 2152): "Consequently F (I)
is an object whenever I has eligible cardinality µ and contains a well-ordered subset of cardinality µ." Proof (2160):
"The finite-support description of the template identifies ⋃ F (I) = ⋃_{J∈J} F (J). The union has cardinality µ,
and the directed assertion applies." -/
theorem general_54_padded_object (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (P : TermPresentationData W) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I]
    [Nonempty I] [IsPadded I] (hI : #I = μ) : Nonempty (PaddedPresentation P hμ I hI) := by
  sorry

/-- **Arrows between padded orders (`general_54_padded_arrow`).** Lemma 5.4 (aec.tex 2152): "Order embeddings
between padded orders induce arrows, also between different eligible levels." Proof (2162): "For an order embedding
I → I', first restrict to well-ordered suborders of the source. Their images are well-ordered; if necessary, enlarge
each image by a padding subset in the target. The known order arrows and the common-upper-bound assertion give the
induced map on the total union as an arrow." -/
theorem general_54_padded_arrow (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (P : TermPresentationData W) {μ ν : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
    (I J : Type u) [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J] [IsPadded I] [IsPadded J]
    (hI : #I = μ) (hJ : #J = ν)
    (A : PaddedPresentation P hμ I hI) (B : PaddedPresentation P hν J hJ) (f : I ↪o J) :
    ∃ arr : SystemArrow K S (W.asSystem hμ A.X) (W.asSystem hν B.X),
      W.permitted (X := A.X) (Y := B.X) arr ∧
      ∀ v x, arr.onVertex v (A.e v x) = B.e v ((W.template.onOrder f).onVertex v x) := by
  classical
  have hμν : μ ≤ ν := by
    rw [← hI, ← hJ]; exact Cardinal.mk_le_of_injective f.injective
  obtain ⟨T, hTc, hTwf⟩ := IsPadded.padded (I := J)
  -- the well-ordered target of a well-ordered `J0 ⊆ I`: its image, padded by `T`
  let J1 : Set I → Set J := fun J0 => (f '' J0) ∪ T
  have inst1 : ∀ (J0 : Set I) [WellFoundedLT ↥J0], WellFoundedLT ↥(J1 J0) := fun J0 _ =>
    (wellFounded_union_subtype (wellFounded_image_orderEmbed f (wellFounded_lt (α := ↥J0))) hTwf :)
  have hJ1 : ∀ J0 : Set I, #(J1 J0) = ν := fun J0 =>
    le_antisymm (hJ ▸ mk_set_le _) (hJ ▸ hTc ▸ mk_le_mk_of_subset Set.subset_union_right)
  have inst2 : ∀ J0 : Set I, Nonempty ↥(J1 J0) := fun J0 => by
    rw [← Cardinal.mk_ne_zero_iff, hJ1 J0, ← hJ]; exact Cardinal.mk_ne_zero J
  let fJ : ∀ J0 : Set I, ↥J0 ↪o ↥(J1 J0) := fun J0 =>
    OrderEmbedding.ofStrictMono (fun x => ⟨f x, Or.inl ⟨x, x.2, rfl⟩⟩) (fun _ _ h => f.strictMono h)
  have harr : ∀ (J0 : Set I) [WellFoundedLT ↥J0] [Nonempty ↥J0] (hJ0 : #J0 = μ), ∃ arr :
      SystemArrow K S (W.asSystem hμ (P.pres hμ ↥J0 hJ0))
        (W.asSystem hν (@TermPresentationData.pres _ _ W P ν hν ↥(J1 J0) _ (inst1 J0) (inst2 J0)
          (hJ1 J0))),
      W.permitted (X := P.pres hμ ↥J0 hJ0)
        (Y := @TermPresentationData.pres _ _ W P ν hν ↥(J1 J0) _ (inst1 J0) (inst2 J0) (hJ1 J0)) arr ∧
      ∀ v x, arr.onVertex v (P.e hμ ↥J0 hJ0 v x) =
        @TermPresentationData.e _ _ W P ν hν ↥(J1 J0) _ (inst1 J0) (inst2 J0) (hJ1 J0) v
          ((W.template.onOrder (fJ J0)).onVertex v x) := fun J0 _ _ hJ0 => by
    haveI := inst1 J0; haveI := inst2 J0
    exact P.arrow hμ hν ↥J0 ↥(J1 J0) hJ0 (hJ1 J0) (fJ J0)
  let toZ : ∀ (J0 : Set I) [WellFoundedLT ↥J0] [Nonempty ↥J0] (hJ0 : #J0 = μ),
      SystemArrow K S (W.asSystem hμ (P.pres hμ ↥J0 hJ0)) (W.asSystem hν B.X) :=
    fun J0 _ _ hJ0 => SystemArrow.comp (Classical.choose (harr J0 hJ0))
      (@PaddedPresentation.sub _ _ W P ν hν J _ _ hJ B (J1 J0) (inst1 J0) (inst2 J0) (hJ1 J0))
  have hspec : ∀ (J0 : Set I) [WellFoundedLT ↥J0] [Nonempty ↥J0] (hJ0 : #J0 = μ) v x,
      (toZ J0 hJ0).onVertex v (P.e hμ ↥J0 hJ0 v x) =
        B.e v ((W.template.onOrder f).onVertex v
          ((W.template.onOrder (OrderEmbedding.subtype (· ∈ J0))).onVertex v x)) := by
    intro J0 _ _ hJ0 v x
    haveI := inst1 J0; haveI := inst2 J0
    show (B.sub (J1 J0) (hJ1 J0)).onVertex v ((Classical.choose (harr J0 hJ0)).onVertex v _) = _
    rw [(Classical.choose_spec (harr J0 hJ0)).2, B.sub_e, ← W.template.onOrder_comp,
      ← W.template.onOrder_comp]
    rfl
  obtain ⟨toU, htoU, hfac⟩ := A.factor hν B.X toZ
    (fun J0 _ _ hJ0 => by
      haveI := inst1 J0; haveI := inst2 J0
      exact W.comp _ _ (Classical.choose_spec (harr J0 hJ0)).1 (B.sub_permitted _ _))
    (fun J0 J0' _ _ _ _ hJ0 hJ0' h v x => by
      rw [hspec, hspec, ← W.template.onOrder_comp (setInclusionOrderEmbed h)]
      rfl)
    hμν
  refine ⟨toU, htoU, fun v x => ?_⟩
  obtain ⟨t, rfl⟩ := P.fs.realize_surjective v x
  obtain ⟨Tp, hTpc, hTpwf⟩ := IsPadded.padded (I := I)
  let J0 : Set I := Tp ∪ Set.range t.pos
  haveI : WellFoundedLT ↥J0 :=
    (wellFounded_union_subtype hTpwf (subtype_wf_of_isWF (Set.finite_range t.pos).isWF) :)
  have hJ0 : #J0 = μ :=
    le_antisymm (hI ▸ mk_set_le _) (hI ▸ hTpc ▸ mk_le_mk_of_subset Set.subset_union_left)
  haveI : Nonempty ↥J0 := by
    rw [← Cardinal.mk_ne_zero_iff, hJ0, ← hI]; exact Cardinal.mk_ne_zero I
  let t0 : SupportTerm (P.fs.Lab v) (P.fs.arity v) ↥J0 :=
    ⟨t.label, fun a => ⟨t.pos a, Or.inr ⟨a, rfl⟩⟩, fun _ _ h => t.increasing h⟩
  have hx : (W.template.onOrder (OrderEmbedding.subtype (· ∈ J0))).onVertex v (P.fs.realize v t0) =
      P.fs.realize v t := by
    rw [P.fs.realize_map]
    rfl
  rw [← hx, ← A.sub_e J0 hJ0, ← hspec J0 hJ0, ← hfac J0 hJ0]
  rfl

/-- **Naturality on padded orders (`general_54_padded_natural`).** Lemma 5.4 (aec.tex 2152): "If the diagram
conditions of the package hold, diagrams on bounded term lists in padded orders are natural as well." Proof (2164):
"two occurrences of the same bounded support pattern in orders can be identified by amalgamating the orders over that
suborder ... Append a well-order of sufficiently large eligible cardinality to make the amalgam padded. The two order
arrows identify the term lists there. Diagram preservation proves their naturalness." -/
theorem general_54_padded_natural (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (P : TermPresentationData W) {μ ν : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
    (I J : Type u) [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J] [IsPadded I] [IsPadded J]
    (hI : #I = μ) (hJ : #J = ν)
    (A : PaddedPresentation P hμ I hI) (B : PaddedPresentation P hν J hJ)
    {α : Type u} (hαμ : #α < μ) (hαν : #α < ν) (v : α → S.Vertex)
    (t : ∀ i, SupportTerm (P.fs.Lab (v i)) (P.fs.arity (v i)) I) (U : Set I)
    (hU : ∀ i a, (t i).pos a ∈ U) (ρ : ↥U ↪o J) :
    W.DiagramEq (X := A.X) (Y := B.X)
      (fun i => ⟨v i, A.e (v i) (P.fs.realize (v i) (t i))⟩)
      (fun i => ⟨v i, B.e (v i) (P.fs.realize (v i)
        ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          ρ.strictMono.comp ((t i).increasing.codRestrict (fun a => hU i a))⟩)⟩) := by
  classical
  -- amalgamate `I` and `J` over the positions `U` (identified by `ρ`)
  obtain ⟨L0, _, F0, H0, hFH⟩ := exists_linearOrder_amalgam
    (OrderEmbedding.subtype (fun x : I => x ∈ U)) ρ
  let L : Set L0 := Set.range F0 ∪ Set.range H0
  let F : I ↪o ↥L :=
    OrderEmbedding.ofStrictMono (fun x => ⟨F0 x, Or.inl ⟨x, rfl⟩⟩) (fun _ _ h => F0.strictMono h)
  let H : J ↪o ↥L :=
    OrderEmbedding.ofStrictMono (fun x => ⟨H0 x, Or.inr ⟨x, rfl⟩⟩) (fun _ _ h => H0.strictMono h)
  -- "Append a well-order of sufficiently large eligible cardinality to make the amalgam padded."
  obtain ⟨κ, hκ, hκel⟩ := W.eligible_unbounded (max #↥L ℵ₀)
  let M : Type u := ↥L ⊕ₗ κ.ord.ToType
  haveI : Nonempty M := ⟨toLex (Sum.inl (F (Classical.arbitrary I)))⟩
  have hM : #M = κ := by
    change #(↥L ⊕ κ.ord.ToType) = κ
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ord_toType]
    exact Cardinal.add_eq_right ((le_max_right _ _).trans hκ) ((le_max_left _ _).trans hκ)
  let inr : κ.ord.ToType ↪o M := OrderEmbedding.ofStrictMono (fun x => toLex (Sum.inr x))
    (fun _ _ h => Sum.Lex.inr_lt_inr_iff.mpr h)
  let inl : ↥L ↪o M := OrderEmbedding.ofStrictMono (fun x => toLex (Sum.inl x))
    (fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h)
  haveI : IsPadded M := ⟨⟨inr '' Set.univ, by
      rw [Cardinal.mk_image_eq inr.injective, Cardinal.mk_univ, Cardinal.mk_ord_toType, hM],
    wellFounded_image_orderEmbed inr (subtype_wf_of_isWF (Set.isWF_univ_iff.2 wellFounded_lt))⟩⟩
  obtain ⟨C⟩ := general_54_padded_object W hW P hκel M hM
  let fI : I ↪o M := F.trans inl
  let fJ : J ↪o M := H.trans inl
  have hμκ : μ ≤ κ := by rw [← hI, ← hM]; exact Cardinal.mk_le_of_injective fI.injective
  have hνκ : ν ≤ κ := by rw [← hJ, ← hM]; exact Cardinal.mk_le_of_injective fJ.injective
  obtain ⟨a1, ha1, hs1⟩ := general_54_padded_arrow W hW P hμ hκel I M hI hM A C fI
  obtain ⟨a2, ha2, hs2⟩ := general_54_padded_arrow W hW P hν hκel J M hJ hM B C fJ
  have d1 := W.diagram_preserved A.X C.X a1 ha1
    (fun i => (⟨v i, A.e (v i) (P.fs.realize (v i) (t i))⟩ : Occurrence K S _)) hαμ (hαμ.trans_le hμκ)
  have d2 := W.diagram_preserved B.X C.X a2 ha2
    (fun i => (⟨v i, B.e (v i) (P.fs.realize (v i)
        ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          ρ.strictMono.comp ((t i).increasing.codRestrict (fun a => hU i a))⟩)⟩ : Occurrence K S _))
    hαν (hαν.trans_le hνκ)
  have hmid : (fun i => (⟨v i, a1.onVertex (v i) (A.e (v i) (P.fs.realize (v i) (t i)))⟩ :
        Occurrence K S (W.asSystem hκel C.X))) =
      fun i => ⟨v i, a2.onVertex (v i) (B.e (v i) (P.fs.realize (v i)
        ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          ρ.strictMono.comp ((t i).increasing.codRestrict (fun a => hU i a))⟩))⟩ := by
    funext i
    rw [hs1, hs2, P.fs.realize_map, P.fs.realize_map]
    congr 3
    refine SupportTerm.ext_of_label_eq rfl (fun a => ?_)
    show toLex (Sum.inl (F ((t i).pos a))) = toLex (Sum.inl (H (ρ ⟨(t i).pos a, hU i a⟩)))
    congr 2
    exact Subtype.ext (hFH ⟨(t i).pos a, hU i a⟩)
  rw [hmid] at d1
  exact W.diagram_trans _ _ _ _ _ _ d1 (W.diagram_symm _ _ _ _ d2)

/-- **The presentation data for `G = F` (`general_presentationData_F`).** For a working package `W`, across
the eligible levels (`NaturalPresentation`), the template `F = W.template` with its finite-support labels is presentation data in
the sense of Proposition 6.15 with `Adm` = padding: `F(J)` is an object for padded `J` of size `µ`, order
embeddings of padded orders give arrows (also between eligible levels), and diagrams of term lists in padded orders are natural (Lemma 5.4,
aec.tex 2152). `adm_mono` is `isPadded_of_embedding`. -/
theorem general_presentationData_F (W : WorkingScheme K S) (hW : IsWorkingPackage W) :
    ∃ fs : W.template.FiniteSupport, Nonempty (NaturalPresentation W fs (fun J _ => IsPadded J)) := by
  obtain ⟨P⟩ := hW.presentations.exists_data
  have hA : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [Nonempty I]
      [Fact (IsPadded I)] (hI : #I = μ), Nonempty (PaddedPresentation P hμ I hI) := by
    intro μ hμ I _ _ h hI
    haveI : IsPadded I := h.out
    exact general_54_padded_object W hW P hμ I hI
  let A := fun {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [Nonempty I]
      [Fact (IsPadded I)] (hI : #I = μ) => Classical.choice (hA hμ I hI)
  refine ⟨P.fs, ⟨{
    adm_mono := fun I J _ _ hI f h => isPadded_of_embedding hI f h
    pres := fun hμ I _ _ _ hI => (A hμ I hI).X
    e := fun hμ I _ _ _ hI v => (A hμ I hI).e v
    e_edge := fun hμ I _ _ _ hI _ _ h x => (A hμ I hI).e_edge h x
    arrow := fun hμ hν I J _ _ _ _ hI' hJ' f hI hJ => by
      haveI : IsPadded I := hI'.out
      haveI : IsPadded J := hJ'.out
      exact general_54_padded_arrow W hW P hμ hν I J hI hJ (A hμ I hI) (A hν J hJ) f
    natural := fun hμ hν J J' _ _ _ _ hJa hJa' hJ hJ' α hαμ hαν v t U hU ρ => by
      haveI : IsPadded J := hJa.out
      haveI : IsPadded J' := hJa'.out
      exact general_54_padded_natural W hW P hμ hν J J' hJ hJ' (A hμ J hJ) (A hν J' hJ') hαμ hαν v t U hU ρ }⟩⟩

end AEC.General
