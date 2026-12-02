module

public import AEC.Section8.Lemma83SampleLikeY

@[expose] public section

/-!
# Lemma 8.3, stage 0: the sample as explicit data

Paper (proof of Lemma 8.3, "Bounded horizontal arity"): "Take an actual sample homogeneous at these
arities, with a horizontal index set containing an order copy of H. ... Choose the sample with order
saturation above λ." The sample is chosen before, and independently of, the template piece that
is matched into it (the arity `q` bounds the width of the tested list; `lam` is the size of the
input level), so every later stage needs its data as explicit arguments. `RetSampleLikeQ` hides
that data in an existential; `SampleData83` names it, together with the homogeneity of the
horizontal index set, the order saturation of `J` and of the strip `W`, and the closedness of the
sample's level.
-/

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- **The stage-0 sample of Lemma 8.3, as data.** A homogeneous sample `S` (size above `lam`,
colors `c` through arity `q`) of the template colors, realized by a ret-admitted structure `N`
(`pairMAdmittedS3`) with base bundles `base`, whose ret-sample-like witnesses are exposed:
the marked pair `M` at a closed tail level, the base order `J ↪o Jp`, the identification
`g : N ≃ F(Jp)`, the `X`-copy `eX : F(J) ≅ M.X`, the embedding `F : M.Y → F(Jp)`, the Cor 6.16
retraction family `R` with bijective codes into `J`, and the saturation of `J` and of the strip
`W = Jp ∖ emb[J]` above `lam`. -/
structure SampleData83 (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m) (q : ℕ)
    (lam : Cardinal.{u}) : Type (u + 1) where
  S : Hull83.ColorSample (Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3)
  hom : Hull83.Homog S q c
  size : lam < #S.α
  /-- The horizontal index set is a well-order (a long ordinal-indexed sequence). -/
  wf : WellFoundedLT S.α
  N : Type u
  [str : (LS83.pairLangM3 P.E Pr.n).Structure N]
  adm : pairMAdmittedS3 P Pr N
  base : S.α → Fin 3 → N
  base_inj : ∀ i, Function.Injective fun a => base a i
  col_eq : ∀ (m : ℕ) (s : Finset S.α) (hs : s.card = m),
    S.col m s = Hull83.tpCode (Hull83.bundleOf base s hs)
  M : MarkedPair K oneVertexShape P.scheme Pr
  J : Type u
  Jp : Type u
  [ordJ : LinearOrder J]
  [neJ : Nonempty J]
  [ordJp : LinearOrder Jp]
  [neJp : Nonempty Jp]
  emb : J ↪o Jp
  g : N ≃ (P.E.obj Jp).carrier
  eX : Language.Embedding K.τ (P.E.obj J).carrier
    ((P.scheme.asSystem M.hμ M.X).obj PUnit.unit).carrier
  F : Language.Embedding K.τ ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
    (P.E.obj Jp).carrier
  R : ApproximateRetraction K oneVertexShape P.scheme M.hμ M.X M.Y M.incl
  code : R.index → (P.E.obj J).carrier
  eX_surj : Function.Surjective eX
  F_inj : Function.Injective F
  eX_strong : K.Strong eX
  F_strong : K.Strong F
  F_incl : ∀ x, F (M.incl.onVertex PUnit.unit (eX x)) = P.E.map emb x
  code_bij : Function.Bijective code
  mu_aleph0 : ℵ₀ ≤ M.μ
  chart_X : ∀ x, chartXM P.E Pr.n x ↔ ∃ j, P.E.skeleton (emb j) = g x
  X_closed : ∀ {k} (f : (LS83.pairLangR P.E).Functions k) (x : Fin k → N),
    (∀ i, g (x i) ∈ Set.range (P.E.map emb)) →
      g (xFun P.E Pr.n f x) ∈ Set.range (P.E.map emb)
  X_inter : ∀ (T : Set (P.E.obj Jp).carrier) [Nonempty (Lab83.chart emb T)],
    (∀ {k} (f : (LS83.pairLangR P.E).Functions k) (x : Fin k → N), (∀ i, g (x i) ∈ T) →
      g (xFun P.E Pr.n f x) ∈ T) →
    T ∩ Set.range (P.E.map emb) = Set.range (P.E.map (Lab83.chartEmb emb T))
  ret_eval : ∀ (i : R.index) (y : ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier),
    g (Structure.funMap (retM3 P.E Pr.n) ![g.symm (P.E.map emb (code i)), g.symm (F y)]) =
      F (M.incl.onVertex PUnit.unit ((R.retr i).onVertex PUnit.unit y))
  Y_closed : ∀ {k} (f : (LS83.pairLangM2 P.E Pr.n).Functions k) (x : Fin k → N),
    (∀ i, g (x i) ∈ Set.range F) → g (yFun P.E Pr.n f x) ∈ Set.range F
  /-- The chart order of the `X`-chart points of `N`: `chartLt` is the order of `J` read through
  `g` and `emb`. -/
  chart_lt : ∀ x y, chartLtXM P.E Pr.n x y ↔
    ∃ j j', j < j' ∧ P.E.skeleton (emb j) = g x ∧ P.E.skeleton (emb j') = g y
  /-- The `X`-language labels of `N` act on `X`-chart points as the labels of `E(J⁺)`. -/
  X_lab : ∀ {m} (a : (Lab83.labLang P.E).Functions m) (y : Fin m → N),
    (∀ i, g (y i) ∈ Set.range (P.E.map emb)) →
      g (xFun P.E Pr.n (Sum.inl (Sum.inr a)) y) = Lab83.labFun a (g ∘ y)
  mu_closed : M.μ ∈ infra_78_closedTail P ∩ infra_615_closed P
  /-- The strip `W`, the convex complement of `emb[J]` in `Jp`. -/
  W : Set Jp
  W_convex : IsConvexRegion W
  W_cover : ∀ y, y ∈ Set.range emb ∨ y ∈ W
  W_disj : Disjoint (Set.range emb) W
  J_sat : OrderSat83.OrderSaturated lam J
  W_sat : OrderSat83.OrderSaturated lam W
  /-- The strip carries an increasing copy of `J` (the increasing distinguished `W`-sequence). -/
  W_seq : J ↪o Jp
  W_seq_mem : ∀ j, W_seq j ∈ W
  /-- The strip sits in a genuine gap of `J` (paper: "Insert into `J` a fresh convex strip"): a cut
  `(A, Aᶜ)` of `J`, `A` without maximum and `Aᶜ` without minimum, with `emb[A] < W < emb[Aᶜ]`. -/
  W_gap : ∃ A : Set J, OrderSat83.IsGap lam A ∧
    ∀ y ∈ W, (∀ a ∈ A, emb a < y) ∧ ∀ b, b ∉ A → y < emb b
  /-- The base order `Z` of the `Y`-chart (`Y_H ≃ F(Z_H)`) and the identification `ι : F(Z) ≅ M.Y`. -/
  Z : Type u
  [ordZ : LinearOrder Z]
  [neZ : Nonempty Z]
  ιY : (P.E.obj Z).carrier ≃[K.τ] ((P.scheme.asSystem M.hμ M.Y).obj PUnit.unit).carrier
  /-- The `Y`-chart points of `N` are the points `F(ι(skeleton z))` (in `F[M.Y]`). -/
  chart_Y : ∀ x, chartYM P.E Pr.n x ↔ ∃ z, F (ιY (P.E.skeleton z)) = g x
  /-- The `Y`-chart order is the order of `Z` read through `ι` and `F`. -/
  chart_ltY : ∀ x y, chartLtYM P.E Pr.n x y ↔
    ∃ z z', z < z' ∧ F (ιY (P.E.skeleton z)) = g x ∧ F (ιY (P.E.skeleton z')) = g y
  /-- The `Y`-language labels of `N` act on `Y`-chart-valued tuples as the labels of `E(Z)`. -/
  Y_lab : ∀ {m} (a : (Lab83.labLang P.E).Functions m) (y : Fin m → N) (z : Fin m → (P.E.obj Z).carrier),
    (∀ i, g (y i) = F (ιY (z i))) →
      g (yFun P.E Pr.n (Sum.inr (Sum.inl (Sum.inl a))) y) = F (ιY (Lab83.labFun a z))
  /-- **The sample is expanded by the mark** (paper: "Expand a sample by sorts for the orders and
  charts, chart evaluation maps, the inclusions, and the mark"): the mark constants of `N` are read
  by `g` as `F ∘ markY M`. -/
  mark_val : ∀ i : Fin Pr.n, g (yFun P.E Pr.n (Sum.inr (Sum.inr ⟨⟨i⟩, rfl⟩) :
    (LS83.pairLangM2 P.E Pr.n).Functions 0) Fin.elim0) = F (markY M i)
  /-- The `L`-chart points (sort `2`) of `N` are all skeleton points of `E(J⁺)`. -/
  chart_L : ∀ x, chartLM P.E Pr.n x ↔ ∃ j, P.E.skeleton j = g x
  /-- The `L`-chart order is the order of `J⁺`. -/
  chart_ltL : ∀ x y, chartLtLM P.E Pr.n x y ↔
    ∃ j j', j < j' ∧ P.E.skeleton j = g x ∧ P.E.skeleton j' = g y
  /-- The `L`-coordinate functions give the chosen representation positions. -/
  L_rep : ∀ (i : ℕ) (x : N), g (lRepFun P.E Pr.n i x) =
    Lab83.repFun (OrderIso.refl Jp).toOrderEmbedding i (g x)
  /-- The `L`-labels act as the labels of `E(J⁺)`. -/
  L_lab : ∀ {m} (a : (Lab83.labLang P.E).Functions m) (y : Fin m → N),
    g (lLabFun P.E Pr.n a y) = Lab83.labFun a (g ∘ y)

attribute [instance] SampleData83.str SampleData83.ordJ SampleData83.neJ SampleData83.ordJp
  SampleData83.neJp SampleData83.ordZ SampleData83.neZ

namespace SampleData83

variable {P : SingleModelData K} {Pr : StationaryPrescription K oneVertexShape P.scheme}
  {c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m} {q : ℕ}
  {lam : Cardinal.{u}}

/-- The evaluation function `G` of the sample's retraction family: `ret` read through `g`. -/
noncomputable def G (sd : SampleData83 P Pr c q lam) :
    (P.E.obj sd.Jp).carrier → (P.E.obj sd.Jp).carrier → (P.E.obj sd.Jp).carrier :=
  fun a b => sd.g (Structure.funMap (retM3 P.E Pr.n) ![sd.g.symm a, sd.g.symm b])

/-- The evaluation law of the Cor 6.16 family, read through `G`. -/
theorem G_eval (sd : SampleData83 P Pr c q lam) (i : sd.R.index)
    (y : ((P.scheme.asSystem sd.M.hμ sd.M.Y).obj PUnit.unit).carrier) :
    sd.G (P.E.map sd.emb (sd.code i)) (sd.F y) =
      sd.F (sd.M.incl.onVertex PUnit.unit ((sd.R.retr i).onVertex PUnit.unit y)) := by
  exact sd.ret_eval i y

/-- The saturation demand of the sample in the form of `StripSat83`. -/
theorem stripSat (sd : SampleData83 P Pr c q lam) : StripSat83 lam sd.emb :=
  ⟨sd.J_sat, sd.W, sd.W_convex, sd.W_cover, sd.W_disj, sd.W_sat, ⟨sd.W_seq, sd.W_seq_mem⟩, sd.W_gap⟩

/-- The sample's `X`-copy identification is bijective. -/
theorem eX_bij (sd : SampleData83 P Pr c q lam) : Function.Bijective sd.eX := by
  refine ⟨sd.eX.injective, sd.eX_surj⟩

/-- **The sample's level is at least the demanded saturation** `lam ≤ M.μ`: `J` is
`lam`-order-saturated, hence of size at least `lam`, and `M.X ≅ F(J)` has size `M.μ`. -/
theorem lam_le_mu (sd : SampleData83 P Pr c q lam) : lam ≤ sd.M.μ := by
  have h1 : lam ≤ #sd.J := by
    by_contra hlt
    rw [not_le] at hlt
    have hA : #(↑(Set.univ : Set sd.J)) < lam := by rwa [Cardinal.mk_univ]
    have hB : #(↑(∅ : Set sd.J)) < lam := by
      have h0 : #(↑(∅ : Set sd.J)) = 0 := by simp
      rw [h0]
      exact lt_of_le_of_lt zero_le hlt
    obtain ⟨x, hx, -⟩ := sd.J_sat (Set.univ : Set sd.J) ∅ hA hB (by simp)
    exact lt_irrefl x (hx x (Set.mem_univ x))
  have h2 : #sd.J ≤ #(P.E.obj sd.J).carrier :=
    Cardinal.mk_le_of_injective P.E.skeleton.injective
  have h3 : #(P.E.obj sd.J).carrier ≤ sd.M.μ := by
    have := P.scheme.vertex_card sd.M.hμ sd.M.X PUnit.unit
    rw [← this]
    exact Cardinal.mk_le_of_injective sd.eX.injective
  exact h1.trans (h2.trans h3)

/-- **The horizontal index set contains an order copy of every well-order of size at most `lam`**
(Lemma 8.3: "with a horizontal index set containing an order copy of `H`"): `S.α` is a well-order
of size above `lam`, hence of order type at least the initial ordinal of `#S.α`, which exceeds the
order type of any well-order of size at most `lam`. -/
theorem orderCopy (sd : SampleData83 P Pr c q lam) (H : Type u) [LinearOrder H]
    [WellFoundedLT H] (hH : #H ≤ lam) : Nonempty (H ↪o sd.S.α) := by
  haveI := sd.wf
  have h1 : Ordinal.type (α := H) (· < ·) < (#sd.S.α).ord := by
    rw [Cardinal.lt_ord, Ordinal.card_type]
    exact hH.trans_lt sd.size
  have h2 : (#sd.S.α).ord ≤ Ordinal.type (α := sd.S.α) (· < ·) := by
    simpa using Cardinal.ord_card_le (Ordinal.type (α := sd.S.α) (· < ·))
  obtain ⟨f⟩ := Ordinal.type_le_iff'.1 (h1.le.trans h2)
  exact ⟨RelEmbedding.orderEmbeddingOfLTEmbedding f⟩

end SampleData83

/-- **Stage 0 of `infra_83_bounded_list_match` (proved from the stage-0 demand).** Paper (Lemma 8.3,
"Bounded horizontal arity"): "Take an actual sample homogeneous at these arities ... Choose the
sample with order saturation above λ." Under the joint demand on the template colors, for every
arity `q` and every `lam` there is a stage-0 sample: homogeneous through arity `q`, of size above
`lam`, with the ret-sample-like data of its ambient structure exposed and `J`, `W` both
`lam`-order-saturated. It does not depend on the template piece. -/
theorem infra_83_stage0_sample (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    {c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m}
    (h : S3JointDemand P Pr c) (q : ℕ) (lam : Cardinal.{u}) :
    Nonempty (SampleData83 P Pr c q lam) := by
  obtain ⟨S, hhom, hlt, hwf, N, inst, hadm, base, hinj, hcol, hR⟩ := infra_83_S3_demand_saturated h q lam
  obtain ⟨M, J, Jp, i1, i2, i3, i4, emb, g, eX, F, R, code, a1, a2, a3, a4, a5, a6, a7, a8, a9,
    a10, a11, a12, a13, a14, ⟨Z, iZ, nZ, ιY, hcY, hcltY, hlabY⟩, ⟨hcL, hcltL, hrepL, hlabL, -⟩, amk, acl, ⟨hJ, W, hWc, hWcov, hWdisj, hWs, ⟨hWq, hWg⟩⟩⟩ := hR
  exact ⟨@SampleData83.mk _ _ _ _ _ _ S hhom hlt hwf N inst hadm base hinj hcol M J Jp i1 i2 i3 i4 emb g eX F R
    code a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 acl W hWc hWcov hWdisj hJ hWs hWq.choose hWq.choose_spec hWg Z iZ nZ ιY hcY hcltY hlabY amk hcL hcltL hrepL hlabL⟩

/-- **Sub-plan (3e): the `Y`-chart of the sample lies in `F[M.Y]`** (Lemma 8.3: `Y_H ≃ F(Z_H)`,
`F(Z_H) ⊆ L_H = F(J_H + W_H)`, with `Y` the copy of the marked pair's upper object inside
`E(J⁺)`). Every `Y`-chart point of `N`, read through `g`, is `F(ι(skeleton z))`, hence in the range
of `F`; used for the range of the tested entries `gY (d s)` in stage 3g. -/
theorem infra_83_stage3e_Y_link (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme)
    {c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m} {q : ℕ}
    {lam : Cardinal.{u}} (sd : SampleData83 P Pr c q lam) :
    ∀ x, chartYM P.E Pr.n x → sd.g x ∈ Set.range sd.F := fun x hx => by
  obtain ⟨z, hz⟩ := (sd.chart_Y x).1 hx
  exact ⟨sd.ιY (P.E.skeleton z), hz⟩

end AEC
