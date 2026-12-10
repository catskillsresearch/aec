module

public import AEC.Section6.General615
public import AEC.Section5.NamedPresentation

/-!
- result: Lemma 8.4, internal lemma
- source: aec.tex:2761
- step: a presentation of an arbitrary term template, with the strip's composition law.
-/

@[expose] public section

/-!
A copy of `NaturalPresentation` whose template is an argument, not `W.template`.
The proved development in `General615.lean` is unchanged. `infra_615T_pushOcc_comp` is the rewrite at
`General615.lean:1546`, and `infra_615T_scheme_arrow_glue` is the theorem whose proof
rewrites at `:2886` and `:3036`. Each `W.template.onOrder_comp` becomes `Tm.onOrder_comp`
(`TermTemplate.onOrder_comp`, `AEC/Section5/TermTemplate.lean:81-85`).
-/

namespace AEC.General

noncomputable section

open Cardinal FirstOrder

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- `PresentationData` for a term template `Tm`, not necessarily `W.template`. -/
structure PresentationDataT (W : WorkingScheme K S) (Tm : TermTemplate K S)
    (fs : Tm.FiniteSupport) (μ : Cardinal.{u}) (hμ : μ ∈ W.eligible)
    (Adm : ∀ (J : Type u) [LinearOrder J], Prop) where
  adm_mono : ∀ (I J : Type u) [LinearOrder I] [LinearOrder J], Adm I → (I ↪o J) → #J = #I → Adm J
  pres : ∀ (I : Type u) [LinearOrder I] [Nonempty I] [Fact (Adm I)], #I = μ → W.Object μ hμ
  e : ∀ (I : Type u) [LinearOrder I] [Nonempty I] [Fact (Adm I)] (hI : #I = μ) (v : S.Vertex),
    ((Tm.present I).obj v).carrier ≃[K.τ] ((W.asSystem hμ (pres I hI)).obj v).carrier
  e_edge : ∀ (I : Type u) [LinearOrder I] [Nonempty I] [Fact (Adm I)] (hI : #I = μ) {i j : S.Vertex}
    (h : S.specified i j) (x : ((Tm.present I).obj i).carrier),
    (W.asSystem hμ (pres I hI)).edge h (e I hI i x) =
      e I hI j ((Tm.present I).edge h x)
  arrow : ∀ (I J : Type u) [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
    [Fact (Adm I)] [Fact (Adm J)] (f : I ↪o J) (hI : #I = μ) (hJ : #J = μ),
    ∃ arr : SystemArrow K S (W.asSystem hμ (pres I hI)) (W.asSystem hμ (pres J hJ)),
      W.permitted (X := pres I hI) (Y := pres J hJ) arr ∧
      ∀ v x, arr.onVertex v (e I hI v x) = e J hJ v ((Tm.onOrder f).onVertex v x)
  natural : ∀ (J J' : Type u) [LinearOrder J] [LinearOrder J'] [Nonempty J] [Nonempty J']
    [Fact (Adm J)] [Fact (Adm J')] (hJ : #J = μ) (hJ' : #J' = μ) {α : Type u} (_hα : #α < μ)
    (v : α → S.Vertex)
    (t : ∀ i, SupportTerm (fs.Lab (v i)) (fs.arity (v i)) J) (U : Set J)
    (hU : ∀ i a, (t i).pos a ∈ U) (ρ : ↥U ↪o J'),
    W.DiagramEq (X := pres J hJ) (Y := pres J' hJ')
      (fun i => ⟨v i, e J hJ (v i) (fs.realize (v i) (t i))⟩)
      (fun i => ⟨v i, e J' hJ' (v i) (fs.realize (v i)
        ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          ρ.strictMono.comp ((t i).increasing.codRestrict (fun a => hU i a))⟩)⟩)

/-- `NaturalPresentation` for a term template `Tm`. Paper, Proposition 6.15 (aec.tex 2761):
one presentation `G` at every eligible level. Here `G` is `Tm`, not `W.template`. -/
structure NaturalPresentationT (W : WorkingScheme K S) (Tm : TermTemplate K S)
    (fs : Tm.FiniteSupport) (Adm : ∀ (J : Type u) [LinearOrder J], Prop) where
  adm_mono : ∀ (I J : Type u) [LinearOrder I] [LinearOrder J], Adm I → (I ↪o J) → #J = #I → Adm J
  adm_padded : ∀ (J : Type u) [LinearOrder J], IsPadded J → Adm J
  pres : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [Nonempty I]
    [Fact (Adm I)], #I = μ → W.Object μ hμ
  e : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [Nonempty I]
    [Fact (Adm I)] (hI : #I = μ) (v : S.Vertex),
    ((Tm.present I).obj v).carrier ≃[K.τ] ((W.asSystem hμ (pres hμ I hI)).obj v).carrier
  e_edge : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (I : Type u) [LinearOrder I] [Nonempty I]
    [Fact (Adm I)] (hI : #I = μ) {i j : S.Vertex}
    (h : S.specified i j) (x : ((Tm.present I).obj i).carrier),
    (W.asSystem hμ (pres hμ I hI)).edge h (e hμ I hI i x) =
      e hμ I hI j ((Tm.present I).edge h x)
  arrow : ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
    (I J : Type u) [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
    [Fact (Adm I)] [Fact (Adm J)] (f : I ↪o J) (hI : #I = μ) (hJ : #J = ν),
    ∃ arr : SystemArrow K S (W.asSystem hμ (pres hμ I hI)) (W.asSystem hν (pres hν J hJ)),
      W.permitted (X := pres hμ I hI) (Y := pres hν J hJ) arr ∧
      ∀ v x, arr.onVertex v (e hμ I hI v x) = e hν J hJ v ((Tm.onOrder f).onVertex v x)
  natural : ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
    (J J' : Type u) [LinearOrder J] [LinearOrder J'] [Nonempty J] [Nonempty J']
    [Fact (Adm J)] [Fact (Adm J')] (hJ : #J = μ) (hJ' : #J' = ν) {α : Type u} (_hαμ : #α < μ)
    (_hαν : #α < ν) (v : α → S.Vertex)
    (t : ∀ i, SupportTerm (fs.Lab (v i)) (fs.arity (v i)) J) (U : Set J)
    (hU : ∀ i a, (t i).pos a ∈ U) (ρ : ↥U ↪o J'),
    W.DiagramEq (X := pres hμ J hJ) (Y := pres hν J' hJ')
      (fun i => ⟨v i, e hμ J hJ (v i) (fs.realize (v i) (t i))⟩)
      (fun i => ⟨v i, e hν J' hJ' (v i) (fs.realize (v i)
        ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          ρ.strictMono.comp ((t i).increasing.codRestrict (fun a => hU i a))⟩)⟩)

/-- The restriction of a cross-level presentation to one eligible level. -/
def NaturalPresentationT.atLevel {W : WorkingScheme K S} {Tm : TermTemplate K S}
    {fs : Tm.FiniteSupport} {Adm : ∀ (J : Type u) [LinearOrder J], Prop}
    (N : NaturalPresentationT W Tm fs Adm) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) :
    PresentationDataT W Tm fs μ hμ Adm where
  adm_mono := N.adm_mono
  pres I _ _ _ hI := N.pres hμ I hI
  e I _ _ _ hI v := N.e hμ I hI v
  e_edge I _ _ _ hI _ _ h x := N.e_edge hμ I hI h x
  arrow I J _ _ _ _ _ _ f hI hJ := N.arrow hμ hμ I J f hI hJ
  natural J J' _ _ _ _ _ _ hJ hJ' _ hα v t U hU ρ := N.natural hμ hμ J J' hJ hJ' hα hα v t U hU ρ

/-- View an arbitrary-template presentation as a scheme whose fixed template is `Tm`.
The package core is unchanged by `WorkingScheme.withTemplate`; the presentation clause itself is
provided separately by `N`. -/
def NaturalPresentationT.toNaturalPresentation {W : WorkingScheme K S} {Tm : TermTemplate K S}
    {fs : Tm.FiniteSupport} {Adm : ∀ (J : Type u) [LinearOrder J], Prop}
    (N : NaturalPresentationT W Tm fs Adm) :
    NaturalPresentation (W.withTemplate Tm) fs Adm where
  adm_mono := N.adm_mono
  adm_padded := N.adm_padded
  pres := N.pres
  e := N.e
  e_edge := N.e_edge
  arrow := N.arrow
  natural := N.natural

variable {W : WorkingScheme K S} {Tm : TermTemplate K S} {fs : Tm.FiniteSupport}
  {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {Adm : ∀ (J : Type u) [LinearOrder J], Prop}

/-- Move an occurrence of `Tm(I)` along an order embedding into `Tm(Jt)`. -/
def PresentationDataT.pushOcc (G : PresentationDataT W Tm fs μ hμ Adm) {I Jt : Type u}
    [LinearOrder I] [Nonempty I] [Fact (Adm I)] [LinearOrder Jt] [Nonempty Jt] [Fact (Adm Jt)]
    (slot : I ↪o Jt) (hI : #I = μ) (hJt : #Jt = μ)
    (c : Occurrence K S (W.asSystem hμ (G.pres I hI))) :
    Occurrence K S (W.asSystem hμ (G.pres Jt hJt)) :=
  ⟨c.1, G.e Jt hJt c.1 ((Tm.onOrder slot).onVertex c.1 ((G.e I hI c.1).symm c.2))⟩

/-- `z` lifts `d` over `f` along `slot`. -/
def PresentationDataT.Lifts (G : PresentationDataT W Tm fs μ hμ Adm) {I Jt : Type u}
    [LinearOrder I] [Nonempty I] [Fact (Adm I)] [LinearOrder Jt] [Nonempty Jt] [Fact (Adm Jt)]
    (slot : I ↪o Jt) (hI : #I = μ) (hJt : #Jt = μ) {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ (G.pres I hI)) (W.asSystem hμ B))
    {α : Type u} (d : α → Occurrence K S (W.asSystem hμ B))
    (z : α → Occurrence K S (W.asSystem hμ (G.pres Jt hJt))) : Prop :=
  ∀ {β : Type u} (c : β → Occurrence K S (W.asSystem hμ (G.pres I hI))), #β < μ →
    W.DiagramEq (X := B) (Y := G.pres Jt hJt)
      (Sum.elim (fun i => occMap f (c i)) d)
      (Sum.elim (fun i => G.pushOcc slot hI hJt (c i)) z)

abbrev TestingClauseT (g : Cardinal.{u} → Cardinal.{u})
    (G : PresentationDataT W Tm fs μ hμ Adm)
    {I : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)] (hI : #I = μ) : Prop :=
  ∀ {B₀ B₁ : W.Object μ hμ}
    (f₀ : SystemArrow K S (W.asSystem hμ (G.pres I hI)) (W.asSystem hμ B₀))
    (f₁ : SystemArrow K S (W.asSystem hμ (G.pres I hI)) (W.asSystem hμ B₁)),
    W.permitted (X := G.pres I hI) (Y := B₀) f₀ → W.permitted (X := G.pres I hI) (Y := B₁) f₁ →
    ∀ {σ : Cardinal.{u}}, ℵ₀ ≤ σ → g σ < μ → ∀ {α : Type u}, #α ≤ σ →
      ∀ (d₀ : α → Occurrence K S (W.asSystem hμ B₀))
        (d₁ : α → Occurrence K S (W.asSystem hμ B₁)),
        (∀ {β : Type u} (c : β → Occurrence K S (W.asSystem hμ (G.pres I hI))), #β < μ →
          W.DiagramEq (X := B₀) (Y := B₁)
            (Sum.elim (fun i => occMap f₀ (c i)) d₀) (Sum.elim (fun i => occMap f₁ (c i)) d₁)) ↔
        (∀ {β : Type u} (c : β → Occurrence K S (W.asSystem hμ (G.pres I hI))), #β ≤ g σ →
          W.DiagramEq (X := B₀) (Y := B₁)
            (Sum.elim (fun i => occMap f₀ (c i)) d₀) (Sum.elim (fun i => occMap f₁ (c i)) d₁))

/-- Lemma 6.5's testing sentence for `PresentationDataT`. -/
def TestingBoundAtT {T5 : Set Cardinal.{u}} (C : LevelClosure W T5)
    (g : Cardinal.{u} → Cardinal.{u}) (G : PresentationDataT W Tm fs μ hμ Adm) : Prop :=
  Monotone g ∧ (∀ σ, σ ≤ g σ) ∧
  (μ ∈ C.tail → ℵ₀ < μ → (∀ v, #(fs.Lab v) < μ) →
    ∀ {I : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)] (hI : #I = μ),
      TestingClauseT g G hI)

/-- Moving along `s` and then `t` is moving along `s.trans t`. This is `PresentationData.pushOcc_comp`
(`General615.lean:1538`), with `W.template.onOrder_comp` (`:1546`) replaced by `Tm.onOrder_comp`. -/
theorem infra_615T_pushOcc_comp (G : PresentationDataT W Tm fs μ hμ Adm) {I J P : Type u}
    [LinearOrder I] [Nonempty I] [Fact (Adm I)] [LinearOrder J] [Nonempty J] [Fact (Adm J)]
    [LinearOrder P] [Nonempty P] [Fact (Adm P)]
    (s : I ↪o J) (t : J ↪o P) (hI : #I = μ) (hJ : #J = μ) (hP : #P = μ)
    (c : Occurrence K S (W.asSystem hμ (G.pres I hI))) :
    G.pushOcc t hJ hP (G.pushOcc s hI hJ c) = G.pushOcc (s.trans t) hI hP c := by
  obtain ⟨v, y⟩ := c
  have h1 := Language.Equiv.symm_apply_apply (G.e J hJ v)
    (((Tm.onOrder s).onVertex v) ((G.e I hI v).symm y))
  have h2 := Tm.onOrder_comp s t v ((G.e I hI v).symm y)
  simp only [PresentationDataT.pushOcc]
  refine congrArg (Sigma.mk v) ?_
  erw [h1, h2]
  rfl

/-- The strip arrow into `Tm(Γ)`. Copy of `infra_615_scheme_arrow_glue` (`General615.lean:2846`).
The two rewrites `W.template.onOrder_comp` at `:2886` and `:3036` become `Tm.onOrder_comp`. -/
theorem infra_615T_scheme_arrow_glue (hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}}
    (C : LevelClosure W T5) (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ)
    (hlab : ∀ v, #(fs.Lab v) < μ) (N : NaturalPresentationT W Tm fs Adm)
    {g : Cardinal.{u} → Cardinal.{u}} (hg : TestingBoundAtT C g (N.atLevel hμ))
    (hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ)
    {Γ J : Type u} [LinearOrder Γ] [LinearOrder J] [Nonempty Γ] [Nonempty J]
    [Fact (Adm Γ)] [Fact (Adm J)]
    (T : StripTower Γ J μ) [∀ n, Fact (Adm ↥(T.X n))]
    (hfresh : ∀ n, Adm ↥(T.X (n + 1) \ T.X n)) (hΓ : #Γ = μ) {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ ((N.atLevel hμ).pres J T.card_base)) (W.asSystem hμ B))
    (hf : W.permitted (X := (N.atLevel hμ).pres J T.card_base) (Y := B) f)
    {δ : Type u} (d : δ → Occurrence K S (W.asSystem hμ B)) (hδ : #δ < μ)
    (z : δ → Occurrence K S (W.asSystem hμ ((N.atLevel hμ).pres ↥(T.X 0) (T.card 0))))
    (hz : (N.atLevel hμ).Lifts (T.bse 0) T.card_base (T.card 0) f d z) :
    ∃ gArrow : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ ((N.atLevel hμ).pres Γ hΓ)),
      W.permitted (X := B) (Y := (N.atLevel hμ).pres Γ hΓ) gArrow ∧
      (∀ v x, gArrow.onVertex v (f.onVertex v ((N.atLevel hμ).e J T.card_base v x)) =
        (N.atLevel hμ).e Γ hΓ v ((Tm.onOrder T.emb).onVertex v x)) ∧
      ∀ i, occMap gArrow (d i) = (N.atLevel hμ).pushOcc (T.ycl 0) (T.card 0) hΓ (z i) := by
  let W' := W.withTemplate Tm
  let N' := N.toNaturalPresentation
  let C' : LevelClosure W' T5 := ⟨C.P, C.tail_unbounded⟩
  have hμC' : μ ∈ C'.tail := hμC
  have hcore : IsWorkingPackageCore W' :=
    WorkingScheme.isWorkingPackageCore_withTemplate W Tm hW.core
  have hg' : TestingBoundAt W' fs C' g (N'.atLevel hμ) := by
    refine ⟨hg.1, hg.2.1, ?_⟩
    intro hμC' hμ0' hlab' I _ _ _ hI
    have hμC0 : μ ∈ C.tail := by
      change μ ∈ C'.tail
      exact hμC'
    intro B₀ B₁ f₀ f₁ hf₀ hf₁ σ hσ hσμ α hα d₀ d₁
    have htest := hg.2.2 hμC0 hμ0' hlab' hI f₀ f₁ hf₀ hf₁ hσ hσμ hα d₀ d₁
    simpa [TestingClause, TestingClauseT, N', NaturalPresentationT.atLevel,
      NaturalPresentation.atLevel, NaturalPresentationT.toNaturalPresentation,
      W', WorkingScheme.withTemplate] using htest
  exact infra_615_scheme_arrow_glue hcore C' hμC' hμ0 hlab N' hg' hclosed
    T hfresh hΓ f hf d hδ z hz

end
end AEC.General
