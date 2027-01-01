module

public import AEC.Section7.GeneralPackage
public import AEC.Section7.Infra_72

@[expose] public section
/-! ### From infra_67s_realize_back -/
section
/-!
- result: Corollary 6.7 (realization into a larger level), arbitrary working scheme, return step
- step: an amalgam at level `μ` of `A → B` (level `ν < μ`) and `A → N` yields an arrow `B → N` over `A`
- excerpt: eventual.pdf p.43 (proof of Corollary 6.7) "The placed tuple, all of A, and the previously assigned list together have cardinality at most ν, which is bounded at µ. Saturation at µ therefore realizes their whole joint diagram back in the actual N, fixing the existing parameters."
- note: Interpretation (proof route), not a repair: the paper's saturation step is applied once, to the whole of `B` together with all of `A` (cardinality at most `ν`, bounded at `µ`), inside a level-`µ` amalgam `Z` of `B` and `N` over `A` (the stub `infra_67s_amalgam_at_mu`, the paper's "compact placement in a chart of N"); "Mixed preservation and an isomorphism of µ-objects implementing the matching enumeration" then gives the arrow: the realization in `N` is matched with the copy in `Z` by a structural isomorphism `Z ≅ N` (`diagram_iso`), and `B → Z → N` is a composite of permitted arrows.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Corollary 6.7, return step (any scheme).** If `ν < μ` are eligible levels, `f : A → B` is an
arrow of level-`ν` objects, `i : A → N` an arrow into a level-`μ` object, and `k : B → Z`,
`c : N → Z` are permitted arrows into a level-`μ` object with `f ≫ k = i ≫ c`, then there is a
permitted `g : B → N` with `f ≫ g = i`. Proof (eventual.pdf p.43 "Saturation at µ therefore
realizes their whole joint diagram back in the actual N, fixing the existing parameters"):
saturation at `µ` realizes the joint diagram of `A` and `B` in `Z` over the image of `A` in `N`;
a structural isomorphism `Z ≅ N` matches the two enumerations, and `g = k ≫ θ`. -/
theorem infra_67s_realize_back {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible} (hνμ : ν < μ)
    {A B : W.Object ν hν} {N Z : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hν B))
    (i : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ N))
    (k : SystemArrow K S (W.asSystem hν B) (W.asSystem hμ Z))
    (c : SystemArrow K S (W.asSystem hμ N) (W.asSystem hμ Z))
    (hk : W.permitted (X := B) (Y := Z) k) (hc : W.permitted (X := N) (Y := Z) c)
    (hcomm : f.comp k = i.comp c) :
    ∃ g : SystemArrow K S (W.asSystem hν B) (W.asSystem hμ N),
      W.permitted (X := B) (Y := N) g ∧ f.comp g = i := by
  classical
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  let α := Occurrence K S (W.asSystem hν A)
  let β := Occurrence K S (W.asSystem hν B)
  have hα : #α < μ := (General.cardOcc A).trans_lt hνμ
  have hβ : #β < μ := (General.cardOcc B).trans_lt hνμ
  have hsum : #(α ⊕ β) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0 hα hβ
  let xs : α → Occurrence K S (W.asSystem hμ N) := fun a => i.mapOcc a
  let base : α → Occurrence K S (W.asSystem hμ Z) := fun a => c.mapOcc (i.mapOcc a)
  let ext : α ⊕ β → Occurrence K S (W.asSystem hμ Z) := Sum.elim base (fun b => k.mapOcc b)
  have hdiag : W.DiagramEq (X := N) (Y := Z) xs base := W.diagram_preserved N Z c hc xs hα hα
  -- "Saturation at µ therefore realizes their whole joint diagram back in the actual N, fixing the
  -- existing parameters": the joint diagram of `A` and `B` in `Z`, realized in `N` over `i(A)`.
  obtain ⟨Z', h, zs, hh, hzs1, hzs2⟩ :=
    hW.2.2.1.saturated N Z xs base ext hα hβ (fun _ => rfl) hdiag
  have hd1 := W.diagram_preserved N Z' h hh xs hα hα
  obtain ⟨φ, hφ, hφx⟩ := (W.diagram_iso N Z' xs _ hα).1 hd1
  have hbij := W.isStructIso_bijective N Z' φ hφ
  choose x hx using fun j : α ⊕ β => (hbij (zs j).1).2 (zs j).2
  let zs' : α ⊕ β → Occurrence K S (W.asSystem hμ N) := fun j => ⟨(zs j).1, x j⟩
  have hzs'1 : ∀ a, zs' (Sum.inl a) = xs a := by
    have key : ∀ (a : Occurrence K S (W.asSystem hμ Z'))
        (y : ((W.asSystem hμ N).obj a.1).carrier) (b : Occurrence K S (W.asSystem hμ N)),
        a = ⟨b.1, φ.onVertex b.1 b.2⟩ → φ.onVertex a.1 y = a.2 →
          (⟨a.1, y⟩ : Occurrence K S (W.asSystem hμ N)) = b := by
      rintro ⟨v, a2⟩ y ⟨v', b2⟩ he hy
      simp only [Sigma.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have he' := eq_of_heq he
      subst he'
      exact congrArg (Sigma.mk v) ((hbij v).1 hy)
    intro a
    exact key (zs (Sum.inl a)) (x (Sum.inl a)) (xs a) ((hzs1 a).trans (hφx a)) (hx _)
  have h6 : W.DiagramEq (X := N) (Y := Z') zs' zs :=
    (W.diagram_iso N Z' zs' zs hsum).2 ⟨φ, hφ, fun j => Sigma.ext rfl (heq_of_eq (hx j).symm)⟩
  have hNZ : W.DiagramEq (X := N) (Y := Z) zs' ext := W.diagram_trans N Z' Z zs' zs ext h6 hzs2
  -- "an isomorphism of µ-objects implementing the matching enumeration"
  obtain ⟨θ, hθ, hθx⟩ :=
    (W.diagram_iso Z N ext zs' hsum).1 (W.diagram_symm N Z zs' ext hNZ)
  refine ⟨k.comp θ, W.comp k θ hk (W.structural_iso Z N θ hθ), ?_⟩
  apply SystemArrow.ext
  intro v
  apply Language.Embedding.ext
  intro y
  have hkf : k.onVertex v (f.onVertex v y) = c.onVertex v (i.onVertex v y) := by
    have := congrArg (fun F : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ Z) =>
      F.onVertex v y) hcomm
    simpa [SystemArrow.comp] using this
  have hsig : (⟨v, θ.onVertex v (c.onVertex v (i.onVertex v y))⟩ :
      Occurrence K S (W.asSystem hμ N)) = ⟨v, i.onVertex v y⟩ :=
    (hθx (Sum.inl ⟨v, y⟩)).symm.trans (hzs'1 ⟨v, y⟩)
  have hval := eq_of_heq (Sigma.mk.inj hsig).2
  show θ.onVertex v (k.onVertex v (f.onVertex v y)) = i.onVertex v y
  rw [hkf]
  exact hval

end
end AEC
end

/-! ### From infra_67s_strip_embed -/
section
/-!
- result: Corollary 6.7 (realization into a larger level), arbitrary working scheme, fresh strip at the source level
- step: at a sufficiently closed level `ν`, every same-level extension of a well-ordered presentation `G(J)` embeds over `G(J)` into `G(J ⊕ₗ F)`, where `F = ℕ ×ₗ ν` is a fresh convex strip appended after `J`
- excerpt: aec.tex 2761 (Proposition 6.15) "Put A = G(J). Insert into J a fresh convex strip of size µ with countably many disjoint convex substrips, each of size µ, and denote the resulting object by A⁺. Then every same-level extension of A embeds into A⁺ over A. In particular this applies to G = F and to well-ordered presentations."
- note: Interpretation (proof route of Corollary 6.7), not a repair: Proposition 6.15 at the source level `ν` for the strip appended at the end of `J` (the substrips are the fibres `{n} × ν`); used by `infra_67s_amalgam_at_mu` to amalgamate a level-`ν` extension with a presentation suborder of a chart of `N` and to keep that suborder fixed. Proof: `infra_615_stripTower_of_strip` and `general_615_tower_exhaust`, exactly as in the approximate-retraction tail `infra_72_testing_tail`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Well-ordered orders are padded, hence admissible for the padded presentation `F`. -/
instance infra_67s_padded_of_wf (J : Type u) [LinearOrder J] [WellFoundedLT J] :
    Fact (IsPadded J) := ⟨ret_padded J⟩

/-- The order `J` followed by a fresh strip `F`. -/
abbrev stripAppend (J F : Type u) [LinearOrder J] [LinearOrder F] : Type u := J ⊕ₗ F

instance stripAppend_nonempty (J F : Type u) [LinearOrder J] [LinearOrder F] [Nonempty J] :
    Nonempty (stripAppend J F) := ⟨toLex (Sum.inl (Classical.arbitrary J))⟩

/-- The left summand inclusion `J ↪o J ⊕ₗ F`. -/
def stripInl (J F : Type u) [LinearOrder J] [LinearOrder F] : J ↪o stripAppend J F :=
  OrderEmbedding.ofStrictMono (fun x => toLex (Sum.inl x)) (fun _ _ h => Sum.Lex.inl_lt_inl_iff.2 h)

/-- The right summand inclusion `F ↪o J ⊕ₗ F`. -/
def stripInr (J F : Type u) [LinearOrder J] [LinearOrder F] : F ↪o stripAppend J F :=
  OrderEmbedding.ofStrictMono (fun x => toLex (Sum.inr x)) (fun _ _ h => Sum.Lex.inr_lt_inr_iff.2 h)

/-- A level-`ν` order followed by the strip `ℕ ×ₗ ν` still has size `ν`. -/
theorem stripAppend_card {J : Type u} [LinearOrder J] {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν)
    (hJ : #J = ν) : #(stripAppend J (RetFiber ν)) = ν := by
  change #(J ⊕ RetFiber ν) = ν
  rw [mk_sum, lift_id, lift_id, hJ, freshOrder_card hν, add_eq_self hν]

/-- **Fresh strip after a padded order (`infra_67s_strip_embed_padded`).** Proposition 6.15
(aec.tex 2761) at a level `ν` of the testing tail for a padded `J` and an arbitrary strip order `F`
appended after it, whose countably many disjoint convex substrips `V n` of size `ν` are padded:
"Put A = G(J). Insert into J a fresh convex strip of size µ with countably many disjoint convex
substrips, each of size µ ... Then every same-level extension of A embeds into A⁺ over A"; the
orders used are padded (aec.tex 3345 "We may take J, Z, and a further order W, to be padded dense
orders"). The well-ordered case `infra_67s_strip_embed` is the instance `F = ℕ ×ₗ ν`.
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): generalised from
`infra_67s_strip_embed` (shared code) for the samples of Lemma 8.3. -/
theorem infra_67s_strip_embed_padded_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (tail : Infra72TestingTail W T5) {ν : Cardinal.{u}} (hνT : ν ∈ tail.T)
    (hν : ν ∈ W.eligible) (J F : Type u) [LinearOrder J] [Nonempty J] [Fact (IsPadded J)]
    [LinearOrder F] [Fact (IsPadded (stripAppend J F))]
    (hJ : #J = ν) (hF : #F = ν) (hJp : #(stripAppend J F) = ν) (V : ℕ → Set F)
    (hV : ∀ n, IsConvexRegion (V n) ∧ #(V n) = ν) (hVd : Pairwise (Function.onFun Disjoint V))
    (hVp : ∀ n, IsPadded ↥(V n)) (B : W.Object ν hν)
    (f : SystemArrow K S (W.asSystem hν (tail.N.pres hν J hJ)) (W.asSystem hν B))
    (hf : W.permitted (X := tail.N.pres hν J hJ) (Y := B) f) :
    ∃ g : SystemArrow K S (W.asSystem hν B)
        (W.asSystem hν (tail.N.pres hν (stripAppend J F) hJp)),
      W.permitted (X := B) (Y := tail.N.pres hν (stripAppend J F) hJp) g ∧
      ∀ v x, g.onVertex v (f.onVertex v (tail.N.e hν J hJ v x)) =
        tail.N.e hν (stripAppend J F) hJp v
          ((W.template.onOrder (stripInl J F)).onVertex v x) := by
  classical
  have hνs := tail.mem hνT
  have hνC : ν ∈ tail.C.tail := hνs.1
  have hν0 : ℵ₀ < ν := hνs.2.1
  have hclosed : ∀ σ, ℵ₀ ≤ σ → σ < ν → tail.g σ < ν := hνs.2.2
  have := S.vertexFinite
  have hlab (v : S.Vertex) : #(tail.fs.Lab v) < ν :=
    (le_ciSup (f := fun v => #(tail.fs.Lab v)) (Set.finite_range _).bddAbove v).trans_lt
      (tail.lab hνT)
  let emb := stripInl J F
  let inr := stripInr J F
  let strip : Set (stripAppend J F) := Set.range inr
  let V' : ℕ → Set (stripAppend J F) := fun n => inr '' V n
  have hinr : ∀ c : stripAppend J F, (∃ a : J, c = emb a) ∨ ∃ b : F, c = inr b := by
    intro c
    rcases h : ofLex c with a | b
    · exact Or.inl ⟨a, by rw [← toLex_ofLex c, h]; rfl⟩
    · exact Or.inr ⟨b, by rw [← toLex_ofLex c, h]; rfl⟩
  have hlt : ∀ (a : J) (b : F), emb a < inr b := fun a b => Sum.Lex.inl_lt_inr a b
  have hs : IsConvexRegion strip := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ c hac hcb
    rcases hinr c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact absurd hac (not_le.2 (hlt a x))
    · exact ⟨b, rfl⟩
  have hsc : #strip = ν := by
    rw [mk_range_eq _ inr.injective]; exact hF
  have hV' : ∀ n, IsConvexRegion (V' n) ∧ #(V' n) = ν ∧ V' n ⊆ strip := by
    intro n
    refine ⟨?_, ?_, Set.image_subset_range _ _⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ c hac hcb
      rcases hinr c with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact absurd hac (not_le.2 (hlt a x))
      · exact ⟨b, (hV n).1 x hx y hy b (inr.le_iff_le.mp hac) (inr.le_iff_le.mp hcb), rfl⟩
    · rw [mk_image_eq inr.injective, (hV n).2]
  have hd : Pairwise (Function.onFun Disjoint V') := fun m n hmn =>
    (Set.disjoint_image_iff inr.injective).mpr (hVd hmn)
  have hc : Set.range emb ∪ strip = Set.univ := by
    apply Set.eq_univ_of_forall
    intro c
    rcases hinr c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  have hds : Disjoint (Set.range emb) strip := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact absurd hb (ne_of_gt (hlt a b))
  obtain ⟨Tw, hTw, hfr⟩ := infra_615_stripTower_of_strip J hJ (stripAppend J F) emb strip V' hJp
    hs hsc hV' hd hc hds
  have : ∀ n, Fact (IsPadded ↥(Tw.X n)) := fun n =>
    ⟨tail.N.adm_mono J _ Fact.out (Tw.bse n) ((Tw.card n).trans Tw.card_base.symm)⟩
  have hfresh : ∀ n, IsPadded ↥(Tw.X (n + 1) \ Tw.X n) := fun n => by
    rw [hfr n]
    refine General.isPadded_of_embedding (hVp n)
      (OrderEmbedding.ofStrictMono (fun x => ⟨inr x.1, x.1, x.2, rfl⟩)
        (fun a b h => inr.strictMono h)) ?_
    show #↥(inr '' V n) = #↥(V n)
    exact mk_image_eq inr.injective
  obtain ⟨g₀, hg₀, hcomm⟩ := General.general_615_tower_exhaust hW tail.C hνC hν0 hlab tail.N
    (tail.bound hν) hclosed Tw hfresh hJp f hf
  refine ⟨g₀, hg₀, fun v x => ?_⟩
  have hcomm' := hcomm v x
  rwa [hTw] at hcomm'

theorem infra_67s_strip_embed_padded {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}}
    (tail : Infra72TestingTail W T5) {ν : Cardinal.{u}} (hνT : ν ∈ tail.T)
    (hν : ν ∈ W.eligible) (J F : Type u) [LinearOrder J] [Nonempty J] [Fact (IsPadded J)]
    [LinearOrder F] [Fact (IsPadded (stripAppend J F))]
    (hJ : #J = ν) (hF : #F = ν) (hJp : #(stripAppend J F) = ν) (V : ℕ → Set F)
    (hV : ∀ n, IsConvexRegion (V n) ∧ #(V n) = ν) (hVd : Pairwise (Function.onFun Disjoint V))
    (hVp : ∀ n, IsPadded ↥(V n)) (B : W.Object ν hν)
    (f : SystemArrow K S (W.asSystem hν (tail.N.pres hν J hJ)) (W.asSystem hν B))
    (hf : W.permitted (X := tail.N.pres hν J hJ) (Y := B) f) :
    ∃ g : SystemArrow K S (W.asSystem hν B)
        (W.asSystem hν (tail.N.pres hν (stripAppend J F) hJp)),
      W.permitted (X := B) (Y := tail.N.pres hν (stripAppend J F) hJp) g ∧
      ∀ v x, g.onVertex v (f.onVertex v (tail.N.e hν J hJ v x)) =
        tail.N.e hν (stripAppend J F) hJp v
          ((W.template.onOrder (stripInl J F)).onVertex v x) :=
  infra_67s_strip_embed_padded_core hW.core tail hνT hν J F hJ hF hJp V hV hVd hVp B f hf

/-- **Fresh strip at the source level (`infra_67s_strip_embed`).** Proposition 6.15 at a level
`ν` of the testing tail, for the strip `ℕ ×ₗ ν` appended after a well-ordered `J` of size `ν`:
every permitted extension `f : G(J) → B` at level `ν` has a permitted `g : B → G(J ⊕ₗ F)` with
`f ≫ g` the presentation arrow of `J ↪o J ⊕ₗ F`. -/
theorem infra_67s_strip_embed_core {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackageCore W) {T5 : Set Cardinal.{u}}
    (tail : Infra72TestingTail W T5) {ν : Cardinal.{u}} (hνT : ν ∈ tail.T)
    (hν : ν ∈ W.eligible) (J : Type u) [LinearOrder J] [Nonempty J] [WellFoundedLT J]
    (hJ : #J = ν) (hJp : #(stripAppend J (RetFiber ν)) = ν) (B : W.Object ν hν)
    (f : SystemArrow K S (W.asSystem hν (tail.N.pres hν J hJ)) (W.asSystem hν B))
    (hf : W.permitted (X := tail.N.pres hν J hJ) (Y := B) f) :
    ∃ g : SystemArrow K S (W.asSystem hν B)
        (W.asSystem hν (tail.N.pres hν (stripAppend J (RetFiber ν)) hJp)),
      W.permitted (X := B) (Y := tail.N.pres hν (stripAppend J (RetFiber ν)) hJp) g ∧
      ∀ v x, g.onVertex v (f.onVertex v (tail.N.e hν J hJ v x)) =
        tail.N.e hν (stripAppend J (RetFiber ν)) hJp v
          ((W.template.onOrder (stripInl J (RetFiber ν))).onVertex v x) := by
  classical
  have hνinf := W.eligible_infinite ν hν
  refine infra_67s_strip_embed_padded_core hW tail hνT hν J (RetFiber ν) hJ (freshOrder_card hνinf) hJp
    (fun n => retFiberIn n '' Set.univ) (fun n => ⟨retFiberIn_convex n (by simp [IsConvexRegion]),
      by rw [mk_image_eq (retFiberIn n).injective, mk_univ, mk_lvlOrder hνinf]⟩) ?_
    (fun n => ret_padded _) B f hf
  intro m n hmn
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, _, rfl⟩ ⟨b, _, hab⟩
  exact hmn (congrArg (fun x : RetFiber ν => (ofLex x).1) hab).symm

theorem infra_67s_strip_embed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}}
    (tail : Infra72TestingTail W T5) {ν : Cardinal.{u}} (hνT : ν ∈ tail.T)
    (hν : ν ∈ W.eligible) (J : Type u) [LinearOrder J] [Nonempty J] [WellFoundedLT J]
    (hJ : #J = ν) (hJp : #(stripAppend J (RetFiber ν)) = ν) (B : W.Object ν hν)
    (f : SystemArrow K S (W.asSystem hν (tail.N.pres hν J hJ)) (W.asSystem hν B))
    (hf : W.permitted (X := tail.N.pres hν J hJ) (Y := B) f) :
    ∃ g : SystemArrow K S (W.asSystem hν B)
        (W.asSystem hν (tail.N.pres hν (stripAppend J (RetFiber ν)) hJp)),
      W.permitted (X := B) (Y := tail.N.pres hν (stripAppend J (RetFiber ν)) hJp) g ∧
      ∀ v x, g.onVertex v (f.onVertex v (tail.N.e hν J hJ v x)) =
        tail.N.e hν (stripAppend J (RetFiber ν)) hJp v
          ((W.template.onOrder (stripInl J (RetFiber ν))).onVertex v x) :=
  infra_67s_strip_embed_core hW.core tail hνT hν J hJ hJp B f hf

end
end AEC
end

/-! ### From infra_67s_chart_suborder -/
section
/-!
- result: Corollary 6.7 (realization into a larger level), arbitrary working scheme, chart of `N` and a presentation suborder
- step: for `ν < µ` eligible and a permitted `i : A → N` from a level-`ν` object into a level-`µ` object, there are a well-ordered chart `N ≅ G(µ)`, a suborder `S ⊆ µ` of size `ν`, and a permitted `a : A → G(S)` with `i ≫ θ = a ≫ G(S ↪ µ)`
- excerpt: eventual.pdf p.30 (after Definition 5.2) "The mixed downward assertion in the second condition usually needs no separate construction. In a chart for the large object, choose finite supports for the requested occurrences. Their union has size at most ν; enlarge it to a suborder of size ν and use the presentation arrow. If an already given small object is also to be included, put supports for all its occurrences into the request and use coherence."
- note: Interpretation (proof route of Corollary 6.7, eventual.pdf p.43 "Perform the compact placement in a chart of N"), not a repair: the chart of `N` is a well-ordered presentation (Definition 5.2(2) "Every object at a level is isomorphic to a well-ordered presentation"; all level objects are isomorphic by the empty-diagram clause); the image of `A` is put into a presentation suborder exactly as in the quoted construction, and coherence (`General.factorImage`) makes `A → G(S)` an arrow. This is the scheme form of the single-model route of `exists_strong_embedding_into_larger` (`exists_suborder_cover`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Chart of `N` with a presentation suborder holding `A` (`infra_67s_chart_suborder`).** -/
theorem infra_67s_chart_suborder {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {fs : W.template.FiniteSupport}
    (G : General.NaturalPresentation W fs (fun J _ => IsPadded J))
    {ν μ : Cardinal.{u}} (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible) (hνμ : ν < μ)
    (A : W.Object ν hν) (N : W.Object μ hμ)
    (i : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ N))
    (hi : W.permitted (X := A) (Y := N) i) :
    ∃ (Sₒ : Type u) (_ : LinearOrder Sₒ) (_ : Nonempty Sₒ) (_ : WellFoundedLT Sₒ)
      (hS : #Sₒ = ν) (s : Sₒ ↪o lvlOrder μ)
      (θ : SystemArrow K S (W.asSystem hμ N)
        (W.asSystem hμ (G.pres hμ (lvlOrder μ) (mk_lvlOrder (W.eligible_infinite μ hμ)))))
      (sarr : SystemArrow K S (W.asSystem hν (G.pres hν Sₒ hS))
        (W.asSystem hμ (G.pres hμ (lvlOrder μ) (mk_lvlOrder (W.eligible_infinite μ hμ)))))
      (a : SystemArrow K S (W.asSystem hν A) (W.asSystem hν (G.pres hν Sₒ hS))),
      W.IsStructIso (X := N) (Y := G.pres hμ (lvlOrder μ) (mk_lvlOrder (W.eligible_infinite μ hμ)))
          θ ∧
        W.permitted (X := G.pres hν Sₒ hS)
          (Y := G.pres hμ (lvlOrder μ) (mk_lvlOrder (W.eligible_infinite μ hμ))) sarr ∧
        (∀ v x, sarr.onVertex v (G.e hν Sₒ hS v x) =
          G.e hμ (lvlOrder μ) (mk_lvlOrder (W.eligible_infinite μ hμ)) v
            ((W.template.onOrder s).onVertex v x)) ∧
        W.permitted (X := A) (Y := G.pres hν Sₒ hS) a ∧
        i.comp θ = a.comp sarr := by
  classical
  have hμinf := W.eligible_infinite μ hμ
  have hνinf := W.eligible_infinite ν hν
  have hJ : #(lvlOrder μ) = μ := mk_lvlOrder hμinf
  let P := G.pres hμ (lvlOrder μ) hJ
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  -- "In a chart for the large object": all level-`µ` objects are isomorphic
  obtain ⟨θ, hθ, -⟩ := (W.diagram_iso N P _ _ h0).1 (W.diagram_empty N P)
  -- "choose finite supports for the requested occurrences"
  choose t ht using fun o : Occurrence K S (W.asSystem hν A) =>
    G.exists_termRep hμ (lvlOrder μ) hJ (θ.mapOcc (i.mapOcc o))
  have hT : #(tupleSupport t) ≤ ν :=
    (mk_tupleSupport_le (General.cardOcc A) t).trans (max_le hνinf le_rfl)
  -- "Their union has size at most ν; enlarge it to a suborder of size ν"
  obtain ⟨S₁, hS₁⟩ := le_mk_iff_exists_set.mp (hνμ.le.trans_eq hJ.symm)
  let Sset : Set (lvlOrder μ) := tupleSupport t ∪ S₁
  have hSc : #Sset = ν := by
    refine le_antisymm ((mk_union_le _ _).trans ?_)
      (hS₁.symm.trans_le (mk_le_mk_of_subset Set.subset_union_right))
    have h := add_le_add hT hS₁.le
    rwa [add_eq_self hνinf] at h
  have hne : Nonempty ↥Sset :=
    mk_ne_zero_iff.mp (by rw [hSc]; exact (aleph0_pos.trans_le hνinf).ne')
  let s : ↥Sset ↪o lvlOrder μ := OrderEmbedding.subtype (· ∈ Sset)
  -- "and use the presentation arrow"
  obtain ⟨sarr, hsarr, hsv⟩ := G.arrow hν hμ ↥Sset (lvlOrder μ) s hSc hJ
  have hr : ∀ o, ∃ b, (i.comp θ).mapOcc o = sarr.mapOcc b := by
    intro o
    have hsub : termSupport (t o) ⊆ Sset := fun x hx =>
      Or.inl (termSupport_subset_tupleSupport t o hx)
    refine ⟨G.occ hν ↥Sset hSc ((t o).restrict Sset hsub), ?_⟩
    refine Eq.trans (ht o).symm ?_
    refine Sigma.ext rfl (heq_of_eq ?_)
    show G.e hμ (lvlOrder μ) hJ _ (fs.realize _ (General.sigTerm (t o))) =
      sarr.onVertex _ (G.e hν ↥Sset hSc _ (fs.realize _ (General.sigTerm ((t o).restrict Sset hsub))))
    rw [hsv, fs.realize_map]
    rfl
  -- "use coherence"
  obtain ⟨a, ha, hac⟩ := General.factorImage (i.comp θ) sarr
    (W.comp _ _ hi (W.structural_iso _ _ θ hθ)) hsarr hr
  exact ⟨↥Sset, inferInstance, hne, inferInstance, hSc, s, θ, sarr, a, hθ, hsarr, hsv, ha, hac.symm⟩

end
end AEC
end

/-! ### From infra_67s_amalgam_at_mu -/
section
/-!
- result: Corollary 6.7 (realization into a larger level), arbitrary working scheme, placement step
- step: at sufficiently closed levels `ν < μ`, `A → B` (level `ν`) and `A → N` (level `μ`) have an amalgam at level `μ` over `A`
- excerpt: eventual.pdf p.43 (proof of Corollary 6.7) "Use the countable exhaustion in the preceding proof, with all source lists and testing thresholds below ν. Perform the compact placement in a chart of N. ... For component strongness, first place the source object at level µ by a presentation arrow." and eventual.pdf p.30 (after Definition 5.2) "In a chart for the large object, choose finite supports for the requested occurrences. Their union has size at most ν; enlarge it to a suborder of size ν and use the presentation arrow. If an already given small object is also to be included, put supports for all its occurrences into the request and use coherence."
- note: Interpretation (proof route), not a repair. The proof of Corollary 6.7 is split at "Saturation at µ therefore realizes their whole joint diagram back in the actual N"; this is the part before it, whose output is a level-`µ` object `Z` holding `B` and `N` compatibly over `A` (`infra_67s_realize_back` returns to `N`). The chart of `N` is handled as on p.30: a presentation suborder `G(S)`, `|S| = ν`, receives `A` (`infra_67s_chart_suborder`); Proposition 6.15 at the source level `ν` (`infra_67s_strip_embed`) amalgamates `B` and `G(S)` over `A` and keeps `G(S)` on its presentation arrow; the order amalgam `L` of the chart order and the strip order over `S` gives `Z = G(L)` with presentation arrows, which exist "including when the source and target levels differ" (Definition 5.2(2)). This is the scheme form of the single-model route of `exists_strong_embedding_into_larger`. The levels are the testing tail of `infra_72_testing_tail`, an eligible subclass of the Convention 5.3 class `T5`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Corollary 6.7, placement step (any scheme).** At sufficiently closed eligible levels
`ν < μ`, arrows `f : A → B` of level-`ν` objects and `i : A → N` into a level-`μ` object have an
amalgam `Z` at level `μ`: permitted `k : B → Z`, `c : N → Z` with `f ≫ k = i ≫ c`. -/
theorem infra_67s_amalgam_at_mu {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν < μ →
      ∀ (A B : W.Object ν hν) (N : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hν B))
        (i : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ N)),
        W.permitted (X := A) (Y := B) f → W.permitted (X := A) (Y := N) i →
        ∃ (Z : W.Object μ hμ) (k : SystemArrow K S (W.asSystem hν B) (W.asSystem hμ Z))
          (c : SystemArrow K S (W.asSystem hμ N) (W.asSystem hμ Z)),
          W.permitted (X := B) (Y := Z) k ∧ W.permitted (X := N) (Y := Z) c ∧
          f.comp k = i.comp c := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  refine ⟨tail.T, tail.subclass, ?_⟩
  intro ν μ hνT hμT hν hμ hνμ A B N f i hf hi
  have hμinf := W.eligible_infinite μ hμ
  have hνinf := W.eligible_infinite ν hν
  have hJ : #(lvlOrder μ) = μ := mk_lvlOrder hμinf
  -- "Perform the compact placement in a chart of N": the chart `N ≅ G(µ)` and a presentation
  -- suborder `G(S)`, `S ⊆ µ` of size `ν`, receiving `A` (eventual.pdf p.30, mixed downward)
  obtain ⟨Sₒ, _, _, _, hS, s, θ, sarr, a, hθ, hsarr, hsv, ha, hai⟩ :=
    infra_67s_chart_suborder hW tail.N hν hμ hνμ A N i hi
  let F := RetFiber ν
  have hJp : #(stripAppend Sₒ F) = ν := stripAppend_card hνinf hS
  let U := tail.N.pres hν Sₒ hS
  have h0 : #PEmpty.{u + 1} < ν := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hνinf
  obtain ⟨φ, hφ, -⟩ := (W.diagram_iso U A _ _ h0).1 (W.diagram_empty U A)
  have hφp := W.structural_iso U A φ hφ
  -- amalgamation at the source level `ν` (Proposition 6.15 twice, as in Theorem 6.6)
  obtain ⟨l, hl, hlv⟩ := infra_67s_strip_embed hW tail hνT hν Sₒ hS hJp B (φ.comp f)
    (W.comp _ _ hφp hf)
  obtain ⟨r, hr, hrv⟩ := infra_67s_strip_embed hW tail hνT hν Sₒ hS hJp U (φ.comp a)
    (W.comp _ _ hφp ha)
  -- keep the suborder `G(S)` on its presentation arrow
  obtain ⟨g, hg, hgv⟩ := infra_67s_strip_embed hW tail hνT hν Sₒ hS hJp _ r hr
  -- the common order over `S` of the chart order and the strip order
  obtain ⟨L, _, _, ι₁, ι₂, hι, hLc⟩ := General.infra_615_order_amalgam s (stripInl Sₒ F)
  have hL : #L = μ := by
    refine le_antisymm (hLc.trans ?_) (hJ.symm.trans_le (mk_le_of_injective ι₁.injective))
    rw [hJ, hJp, add_eq_max hμinf, max_eq_left hνμ.le]
  have : Fact (IsPadded L) :=
    ⟨tail.N.adm_mono (lvlOrder μ) L (ret_padded _) ι₁ (hL.trans hJ.symm)⟩
  -- "Substitution of positions along an order embedding induces an arrow, including when the
  -- source and target levels differ" (Definition 5.2(2))
  obtain ⟨p₁, hp₁, hp₁v⟩ := tail.N.arrow hμ hμ (lvlOrder μ) L ι₁ hJ hL
  obtain ⟨p₂, hp₂, hp₂v⟩ := tail.N.arrow hν hμ (stripAppend Sₒ F) L ι₂ hJp hL
  refine ⟨tail.N.pres hμ L hL, l.comp (g.comp p₂), θ.comp p₁, W.comp _ _ hl (W.comp _ _ hg hp₂),
    W.comp _ _ (W.structural_iso _ _ θ hθ) hp₁, ?_⟩
  apply SystemArrow.ext
  intro v
  apply Language.Embedding.ext
  intro y
  obtain ⟨y', rfl⟩ := (W.isStructIso_bijective U A φ hφ v).surjective y
  obtain ⟨x, rfl⟩ := (tail.N.e hν Sₒ hS v).surjective y'
  obtain ⟨x', hx'⟩ := (tail.N.e hν Sₒ hS v).surjective (a.onVertex v (φ.onVertex v (tail.N.e hν Sₒ hS v x)))
  have hθi : θ.onVertex v (i.onVertex v (φ.onVertex v (tail.N.e hν Sₒ hS v x))) =
      sarr.onVertex v (a.onVertex v (φ.onVertex v (tail.N.e hν Sₒ hS v x))) := by
    have := congrArg (fun F => SystemArrow.onVertex F v (φ.onVertex v (tail.N.e hν Sₒ hS v x))) hai
    simpa [SystemArrow.comp] using this
  have hord : (W.template.onOrder ι₂).onVertex v ((W.template.onOrder (stripInl Sₒ F)).onVertex v x') =
      (W.template.onOrder ι₁).onVertex v ((W.template.onOrder s).onVertex v x') := by
    obtain ⟨t, rfl⟩ := tail.fs.realize_surjective v x'
    rw [tail.fs.realize_map, tail.fs.realize_map, tail.fs.realize_map, tail.fs.realize_map]
    congr 1
    congr 1
    funext k
    exact (hι (t.pos k)).symm
  show p₂.onVertex v (g.onVertex v (l.onVertex v (f.onVertex v (φ.onVertex v (tail.N.e hν Sₒ hS v x))))) =
    p₁.onVertex v (θ.onVertex v (i.onVertex v (φ.onVertex v (tail.N.e hν Sₒ hS v x))))
  have hl1 : l.onVertex v (f.onVertex v (φ.onVertex v (tail.N.e hν Sₒ hS v x))) =
      tail.N.e hν (stripAppend Sₒ F) hJp v
        ((W.template.onOrder (stripInl Sₒ F)).onVertex v x) := hlv v x
  have hr1 : r.onVertex v (a.onVertex v (φ.onVertex v (tail.N.e hν Sₒ hS v x))) =
      tail.N.e hν (stripAppend Sₒ F) hJp v
        ((W.template.onOrder (stripInl Sₒ F)).onVertex v x) := hrv v x
  have hg1 := hgv v x'
  rw [hl1, ← hr1, ← hx', hg1, hp₂v, hθi, ← hx', hsv, hp₁v, hord]

end
end AEC
end

/-! ### From infra_67s_realize_larger -/
section
/-!
- result: Corollary 6.7 (realization into a larger level), arbitrary working scheme, first assertion
- step: a level-`ν` extension `A → B` embeds over `A` into any level-`μ` object `N` receiving `A`, for sufficiently closed `ν < μ`
- excerpt: aec.tex 2664 "Corollary 6.7 (Realization into a larger level). Let ν < µ be sufficiently closed eligible levels. If A → B are ν-objects and A → N is an arrow into a µ-object, then there is an arrow B → N extending the given arrow on A."
- note: Section 6 is stated for a scheme C (aec.tex 2643 "At sufficiently closed levels, C has amalgamation"); the single-model form is `corollary_6_7`. Used by `infra_79s_id_testing` (aec.tex 2802 "A type over an object at a smaller eligible level is computed in a section of that level; Corollary 6.7 makes this independent of the section"). Replaces the deleted leaf `infra_79s_mixed_amalgam` (amalgamation of hosts above the base level), which the paper does not assert (aec.tex 457). Interpretation, not a repair. Proof (eventual.pdf p.43): a level-`µ` amalgam of `B` and `N` over `A` (`infra_67s_amalgam_at_mu`, "Perform the compact placement in a chart of N"), then "Saturation at µ therefore realizes their whole joint diagram back in the actual N" (`infra_67s_realize_back`); interpretation of the proof route, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Corollary 6.7, first assertion, for a working scheme.** At sufficiently closed eligible
levels `ν < μ` (an eligible subclass of the Convention 5.3 class `T5`), an arrow `f : A → B` of
level-`ν` objects and an arrow `i : A → N` into a level-`μ` object give an arrow `g : B → N`
with `f ≫ g = i`. -/
theorem infra_67s_realize_larger {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν < μ →
      ∀ (A B : W.Object ν hν) (N : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hν B))
        (i : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ N)),
        W.permitted (X := A) (Y := B) f → W.permitted (X := A) (Y := N) i →
        ∃ g : SystemArrow K S (W.asSystem hν B) (W.asSystem hμ N),
          W.permitted (X := B) (Y := N) g ∧ f.comp g = i := by
  obtain ⟨T, hT, hamal⟩ := infra_67s_amalgam_at_mu W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro ν μ hνT hμT hν hμ hνμ A B N f i hf hi
  obtain ⟨Z, k, c, hk, hc, hcomm⟩ := hamal ν μ hνT hμT hν hμ hνμ A B N f i hf hi
  exact infra_67s_realize_back W hW hνμ f i k c hk hc hcomm

end
end AEC
end
