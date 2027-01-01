module

public import AEC.Section7.Infra_713s_s0_Part1
public import AEC.Section7.GeneralTheorem79Scheme
public import AEC.Section7.ChainEngine
public import AEC.Section7.Infra_713s_s0_Part2
public import AEC.Section7.GeneralPackage
public import AEC.Section7.Infra_79s_s0_b
public import AEC.Section6.Infra_610s_b_b

@[expose] public section
/-! ### From infra_713s_wt_succ -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the successor step: an all-dominated realization over the stage and the next mark, embedded into the ambient
- excerpt: aec.tex 3062 "For the first assertion, maintain a common ambient containing the original list and the already constructed witnessing chain. ... Theorem 7.9 supplies an all-dominated realization over M_i + b_i. Primeness embeds it into a compatible actual ambient over this tuple."
- note: piece of `infra_713s_witness` (Lemma 7.12(1), arbitrary scheme); general-scheme counterpart of `infra_712_succ`. Proved (Dec 8): Theorem 7.9 existence and its primeness clause (`general_theorem_7_9_scheme`).
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **7.12(1) successor step (scheme).** -/
theorem infra_713s_wt_succ (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X N : W.Object μ hμ)
        (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N))
        (hg : W.permitted (X := X) (Y := N) g) (idx : Type u) [Finite idx]
        (b' : idx → Occurrence K S (W.asSystem hμ N)),
        ∃ (Y : W.Object μ hμ) (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
          (hf : W.permitted (X := X) (Y := Y) f) (b : idx → Occurrence K S (W.asSystem hμ Y))
          (h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N)),
          AllDominated f hf idx b ∧ W.permitted (X := Y) (Y := N) h ∧
          SystemArrow.comp f h = g ∧ ∀ k, h.mapOcc (b k) = b' k := by
  obtain ⟨T, hE, H⟩ := general_theorem_7_9_scheme W hW T5 hT5 Cl
  refine ⟨T, hE, ?_⟩
  intro μ hμT hμ X N g hg idx _ b'
  let p : GaloisTypeRep K S W hμ X := ⟨μ, hμ, N, g, hg, idx, b'⟩
  have hfin : Finite p.idx := inferInstanceAs (Finite idx)
  have hidx : #p.idx < μ := (Cardinal.lt_aleph0_of_finite p.idx).trans_le (W.eligible_infinite μ hμ)
  -- "Theorem 7.9 supplies an all-dominated realization over M_i + b_i."
  obtain ⟨Y, f, hf, b, hAll, hS⟩ := (H μ hμT X p).1 rfl hfin
  -- "Primeness embeds it into a compatible actual ambient over this tuple."
  obtain ⟨h, hh, hcomp, hb⟩ := (H μ hμT X p).2.2 rfl hidx Y f hf b hAll hS μ hμ N g hg b' le_rfl
    (SameGaloisType.refl p)
  exact ⟨Y, f, hf, b, h, hAll, hh, hcomp, hb⟩

end
end AEC
end

/-! ### From infra_713s_wt_prechain -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the pre-chain recursion: an all-dominated-increment pre-chain inside a common ambient with the list
- excerpt: aec.tex 3062 "For the first assertion, maintain a common ambient containing the original list and the already constructed witnessing chain. ... At limits take the coherent unions. ... the chain has the stipulated total size."
- note: piece of `infra_713s_witness` (Lemma 7.12(1), arbitrary scheme); general-scheme counterpart of `infra_712_prechain_statement`. Proved (Dec 8): port of `Lemma712Recursion.lean`. Stages are objects over the ambient `L.host` (`General.WtRec.Over`: an object with a permitted arrow into the host — the scheme counterpart of the single-model `StrongSub`, whose subsets are replaced by arrows; maps between stages are the unique factorizations, so composition laws follow from injectivity). The recursion is the model-independent `infra_78_coherent_chain_engine` (reused unchanged) with trivial maps; successors by `infra_713s_wt_succ`, limits by `infra_713s_wt_limit`. interpretation: the chain is indexed by `WithTop L.δ` with top stage `M_δ`; `top = L.host`, `listToTop = id`.
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

namespace General
namespace WtRec

variable {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}

/-- A stage over the ambient `N`: an object of the level with a permitted arrow into `N`
(scheme counterpart of the single-model `Infra712Rec.StrongSub`). -/
def Over (N : W.Object μ hμ) : Type u :=
  Σ Y : W.Object μ hμ, {h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N) //
    W.permitted (X := Y) (Y := N) h}

variable {N : W.Object μ hμ}

/-- `s` sits in `t` over `N`: a permitted arrow `s → t` commuting with the maps into `N`. -/
def Le (s t : Over N) : Prop :=
  ∃ f : SystemArrow K S (W.asSystem hμ s.1) (W.asSystem hμ t.1),
    W.permitted (X := s.1) (Y := t.1) f ∧ SystemArrow.comp f t.2.1 = s.2.1

/-- Maps into a stage are determined by their composite into `N` (vertex maps are embeddings). -/
theorem arrow_eq (t : Over N) {X : W.Object μ hμ}
    (f f' : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ t.1))
    (h : SystemArrow.comp f t.2.1 = SystemArrow.comp f' t.2.1) : f = f' := by
  apply SystemArrow.ext; intro v; ext x
  exact (t.2.1.onVertex v).injective (DFunLike.congr_fun (congrArg (fun e => e.onVertex v) h) x)

theorem comp_refl_left {X Y : SystemObject K S} (g : SystemArrow K S X Y) :
    SystemArrow.comp (SystemArrow.refl X) g = g := SystemArrow.ext fun _ => rfl

theorem comp_assoc' {X Y Z V : SystemObject K S} (f : SystemArrow K S X Y)
    (g : SystemArrow K S Y Z) (h : SystemArrow K S Z V) :
    SystemArrow.comp (SystemArrow.comp f g) h = SystemArrow.comp f (SystemArrow.comp g h) :=
  SystemArrow.ext fun _ => rfl

theorem le_refl' (s : Over N) : Le s s :=
  ⟨SystemArrow.refl _, W.structural_iso _ _ _ (W.isStructIso_refl _), comp_refl_left _⟩

theorem le_trans' {s t r : Over N} : Le s t → Le t r → Le s r := by
  rintro ⟨f, hf, hfc⟩ ⟨g, hg, hgc⟩
  exact ⟨SystemArrow.comp f g, W.comp f g hf hg, by rw [comp_assoc', hgc, hfc]⟩

/-- The (unique) factorization witnessing `Le s t`. -/
noncomputable def lmap {s t : Over N} (h : Le s t) :
    SystemArrow K S (W.asSystem hμ s.1) (W.asSystem hμ t.1) := Classical.choose h

theorem lmap_arrow {s t : Over N} (h : Le s t) : W.permitted (X := s.1) (Y := t.1) (lmap h) :=
  (Classical.choose_spec h).1

theorem lmap_spec {s t : Over N} (h : Le s t) : SystemArrow.comp (lmap h) t.2.1 = s.2.1 :=
  (Classical.choose_spec h).2

theorem lmap_trans {s t r : Over N} (h1 : Le s t) (h2 : Le t r) (h3 : Le s r) :
    SystemArrow.comp (lmap h1) (lmap h2) = lmap h3 :=
  arrow_eq r _ _ (by rw [comp_assoc', lmap_spec, lmap_spec, lmap_spec])

/-- The output of one limit step (`infra_713s_wt_limit`). -/
structure LimOut {ι : Type u} [LinearOrder ι] (cf : ι → Over N)
    (hch : ∀ i j, i ≤ j → Le (cf i) (cf j)) where
  U : W.Object μ hμ
  u : ∀ i, SystemArrow K S (W.asSystem hμ (cf i).1) (W.asSystem hμ U)
  hu : ∀ i, W.permitted (X := (cf i).1) (Y := U) (u i)
  h : SystemArrow K S (W.asSystem hμ U) (W.asSystem hμ N)
  hh : W.permitted (X := U) (Y := N) h
  cov : ∀ v (x : ((W.asSystem hμ U).obj v).carrier), ∃ i y, (u i).onVertex v y = x
  fac : ∀ i, SystemArrow.comp (u i) h = (cf i).2.1

theorem limOut_nonempty (hW : IsWorkingPackage W) {ι : Type u} [LinearOrder ι] [Nonempty ι]
    (cf : ι → Over N) (hch : ∀ i j, i ≤ j → Le (cf i) (cf j)) : Nonempty (LimOut cf hch) := by
  obtain ⟨U, u, h, hu, hh, -, hcov, hfac⟩ := infra_713s_wt_limit hW hμ N ι (fun j => (cf j).1)
    (fun {i j} hij => lmap (hch i j hij)) (fun {i j} hij => lmap_arrow _)
    (fun {i j k} hij hjk v => congrArg (fun e => e.onVertex v)
      (lmap_trans (hch i j hij) (hch j k hjk) (hch i k (hij.trans hjk))))
    (fun j => (cf j).2.1) (fun j => (cf j).2.2)
    (fun {i j} hij v => congrArg (fun e => e.onVertex v) (lmap_spec (hch i j hij)))
  exact ⟨⟨U, u, hu, h, hh, hcov, fun i => SystemArrow.ext (hfac i)⟩⟩

/-- The chosen limit output. -/
noncomputable def limOutOf (hW : IsWorkingPackage W) {ι : Type u} [LinearOrder ι] (k : ι)
    (cf : Set.Iio k → Over N) (hne : ∃ j, j < k) (hch : ∀ i j, i ≤ j → Le (cf i) (cf j)) :
    LimOut cf hch :=
  haveI : Nonempty (Set.Iio k) := let ⟨j, hj⟩ := hne; ⟨⟨j, hj⟩⟩
  Classical.choice (limOut_nonempty hW cf hch)

open Classical in
/-- The limit stage: the coherent union over `N` (default `s0` off valid chains). -/
noncomputable def limStage (hW : IsWorkingPackage W) (s0 : Over N) {ι : Type u} [LinearOrder ι]
    (k : ι) (cf : Set.Iio k → Over N) : Over N :=
  if h : (∃ j, j < k) ∧ ∀ i j : Set.Iio k, i ≤ j → Le (cf i) (cf j) then
    ⟨(limOutOf hW k cf h.1 h.2).U, (limOutOf hW k cf h.1 h.2).h, (limOutOf hW k cf h.1 h.2).hh⟩
  else s0

theorem limStage_eq (hW : IsWorkingPackage W) (s0 : Over N) {ι : Type u} [LinearOrder ι]
    (k : ι) (cf : Set.Iio k → Over N) (hne : ∃ j, j < k)
    (hch : ∀ i j, i ≤ j → Le (cf i) (cf j)) :
    limStage hW s0 k cf =
      ⟨(limOutOf hW k cf hne hch).U, (limOutOf hW k cf hne hch).h, (limOutOf hW k cf hne hch).hh⟩ := by
  unfold limStage
  exact dite_eq_left_of_eq_true (eq_true ⟨hne, hch⟩)

theorem lim_le (hW : IsWorkingPackage W) (s0 : Over N) {ι : Type u} [LinearOrder ι]
    (k : ι) (cf : Set.Iio k → Over N) (hne : ∃ j, j < k)
    (hch : ∀ i j, i ≤ j → Le (cf i) (cf j)) (j : Set.Iio k) : Le (cf j) (limStage hW s0 k cf) := by
  rw [limStage_eq hW s0 k cf hne hch]
  exact ⟨(limOutOf hW k cf hne hch).u j, (limOutOf hW k cf hne hch).hu j,
    (limOutOf hW k cf hne hch).fac j⟩

theorem lim_cover (hW : IsWorkingPackage W) (s0 : Over N) {ι : Type u} [LinearOrder ι]
    (k : ι) (cf : Set.Iio k → Over N) (t : Over N) (ht : t = limStage hW s0 k cf)
    (hne : ∃ j, j < k) (hch : ∀ i j, i ≤ j → Le (cf i) (cf j)) (v : S.Vertex)
    (x : ((W.asSystem hμ t.1).obj v).carrier) :
    ∃ i y, ∀ f : SystemArrow K S (W.asSystem hμ (cf i).1) (W.asSystem hμ t.1),
      SystemArrow.comp f t.2.1 = (cf i).2.1 → f.onVertex v y = x := by
  rw [limStage_eq hW s0 k cf hne hch] at ht
  subst ht
  obtain ⟨i, y, hy⟩ := (limOutOf hW k cf hne hch).cov v x
  refine ⟨i, y, fun f hf => ?_⟩
  rw [arrow_eq _ f ((limOutOf hW k cf hne hch).u i)
    (hf.trans ((limOutOf hW k cf hne hch).fac i).symm)]
  exact hy

/-- Same-object maps over `N` that factor the base map are vertexwise bijective. -/
theorem bij_of_eq (s t : Over N) (ht : t = s)
    (f : SystemArrow K S (W.asSystem hμ s.1) (W.asSystem hμ t.1))
    (hf : SystemArrow.comp f t.2.1 = s.2.1) (v : S.Vertex) : Function.Bijective (f.onVertex v) := by
  subst ht
  rw [arrow_eq _ f (SystemArrow.refl _) (hf.trans (comp_refl_left _).symm)]
  exact ⟨fun a b h => h, fun b => ⟨b, rfl⟩⟩

section Ops
variable {A : W.Object μ hμ} (L : TupleList W hμ A) [L.FiniteEach]
  (hS : ∀ (X N' : W.Object μ hμ) (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N'))
    (hg : W.permitted (X := X) (Y := N') g) (idx : Type u) [Finite idx]
    (b' : idx → Occurrence K S (W.asSystem hμ N')),
    ∃ (Y : W.Object μ hμ) (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
      (hf : W.permitted (X := X) (Y := Y) f) (b : idx → Occurrence K S (W.asSystem hμ Y))
      (h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N')),
      AllDominated f hf idx b ∧ W.permitted (X := Y) (Y := N') h ∧
      SystemArrow.comp f h = g ∧ ∀ k, h.mapOcc (b k) = b' k)

/-- The output of one successor step (`infra_713s_wt_succ`). -/
structure SuccOut (s : Over L.host) (i : L.δ) where
  Y : W.Object μ hμ
  f : SystemArrow K S (W.asSystem hμ s.1) (W.asSystem hμ Y)
  hf : W.permitted (X := s.1) (Y := Y) f
  b : L.indexAt i → Occurrence K S (W.asSystem hμ Y)
  h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ L.host)
  dom : AllDominated f hf (L.indexAt i) b
  hh : W.permitted (X := Y) (Y := L.host) h
  comp : SystemArrow.comp f h = s.2.1
  val : ∀ k, h.mapOcc (b k) = L.val i k

include hS in
theorem succOut_nonempty (s : Over L.host) (i : L.δ) : Nonempty (SuccOut L s i) := by
  have := L.finite_each i
  obtain ⟨Y, f, hf, b, h, hd, hh, hc, hv⟩ := hS s.1 L.host s.2.1 s.2.2 (L.indexAt i) (L.val i)
  exact ⟨⟨Y, f, hf, b, h, hd, hh, hc, hv⟩⟩

/-- The chosen successor output. -/
noncomputable def succOut (s : Over L.host) (i : L.δ) : SuccOut L s i :=
  Classical.choice (succOut_nonempty L hS s i)

/-- The successor stage. -/
noncomputable def succStage (s : Over L.host) (i : L.δ) : Over L.host :=
  ⟨(succOut L hS s i).Y, (succOut L hS s i).h, (succOut L hS s i).hh⟩

theorem le_succ (s : Over L.host) (i : L.δ) : Le s (succStage L hS s i) :=
  ⟨(succOut L hS s i).f, (succOut L hS s i).hf, (succOut L hS s i).comp⟩

theorem succ_dom (s : Over L.host) (i : L.δ) (t : Over L.host) (ht : t = succStage L hS s i)
    (f : SystemArrow K S (W.asSystem hμ s.1) (W.asSystem hμ t.1))
    (hf : W.permitted (X := s.1) (Y := t.1) f) (hfc : SystemArrow.comp f t.2.1 = s.2.1)
    (b : L.indexAt i → Occurrence K S (W.asSystem hμ t.1))
    (hb : ∀ a, t.2.1.mapOcc (b a) = L.val i a) : AllDominated f hf (L.indexAt i) b := by
  subst ht
  have h1 : f = (succOut L hS s i).f :=
    arrow_eq (succStage L hS s i) _ _ (hfc.trans (succOut L hS s i).comp.symm)
  have h2 : b = (succOut L hS s i).b := funext fun a =>
    SystemArrow.mapOcc_injective _ ((hb a).trans ((succOut L hS s i).val a).symm)
  subst h1; subst h2
  exact (succOut L hS s i).dom

theorem succ_val (s : Over L.host) (i : L.δ) (t : Over L.host) (ht : t = succStage L hS s i)
    (a : L.indexAt i) : ∃ o, t.2.1.mapOcc o = L.val i a := by
  subst ht
  exact ⟨_, (succOut L hS s i).val a⟩

end Ops

section Assemble
variable (hW : IsWorkingPackage W) {A : W.Object μ hμ} (L : TupleList W hμ A) [LinearOrder L.δ]
  [L.FiniteEach] [WellFoundedLT L.δ]
  (hS : ∀ (X N' : W.Object μ hμ) (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N'))
    (hg : W.permitted (X := X) (Y := N') g) (idx : Type u) [Finite idx]
    (b' : idx → Occurrence K S (W.asSystem hμ N')),
    ∃ (Y : W.Object μ hμ) (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
      (hf : W.permitted (X := X) (Y := Y) f) (b : idx → Occurrence K S (W.asSystem hμ Y))
      (h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N')),
      AllDominated f hf idx b ∧ W.permitted (X := Y) (Y := N') h ∧
      SystemArrow.comp f h = g ∧ ∀ k, h.mapOcc (b k) = b' k)

/-- The first stage `M₀ = A`, inside the host by the list's inclusion. -/
def s0 : Over L.host := ⟨A, L.incl, L.incl_arrow⟩

/-- Successor operator: at `i` adjoin `bᵢ` (`⊤` has no successor; identity). -/
noncomputable def sopF (β : WithTop L.δ) (s : Over L.host) : Over L.host × Unit :=
  (if h : β = ⊤ then s else succStage L hS s (β.untop h), ())

/-- Limit operator: the coherent union. -/
noncomputable def lopF (k : WithTop L.δ) (cf : Set.Iio k → Over L.host)
    (_ : Set.Iio k → Set.Iio k → Unit) : Over L.host × (Set.Iio k → Unit) :=
  (limStage hW (s0 L) k cf, fun _ => ())

/-- The stages of the recursion. -/
noncomputable def c (j : WithTop L.δ) : Over L.host :=
  infra_78_engineObj (s0 L) () (fun _ _ => ()) (sopF L hS) (lopF hW L) j

omit [WellFoundedLT L.δ] in
theorem sop_coe (i : L.δ) (s : Over L.host) : (sopF L hS (i : WithTop L.δ) s).1 = succStage L hS s i := by
  simp [sopF]

theorem c_le : ∀ i k, i ≤ k → Le (c hW L hS i) (c hW L hS k) :=
  (infra_78_coherent_chain_engine (s0 L) () (fun _ _ => ()) (sopF L hS) (lopF hW L)
    (fun s t _ => Le s t) le_refl' (fun h1 h2 => le_trans' h1 h2) (fun _ => rfl)
    (fun _ _ _ => rfl)
    (fun β s => by
      by_cases h : β = ⊤
      · simp only [sopF, h, dite_true]; exact le_refl' s
      · simp only [sopF, h, dite_false]; exact le_succ L hS s _)
    (fun k hk _ cf mf hArr _ _ =>
      ⟨fun j => lim_le hW (s0 L) k cf (not_isMin_iff.1 hk) (fun i j h => hArr i j h) j,
        fun _ _ _ => rfl⟩)).1

theorem c_min (j : WithTop L.δ) (hj : IsMin j) : c hW L hS j = s0 L :=
  (infra_78_engine_min_eq (s0 L) () (fun _ _ => ()) (sopF L hS) (lopF hW L) hj).1

theorem s0_le (j : WithTop L.δ) : Le (s0 L) (c hW L hS j) := by
  let m := (wellFounded_lt (α := WithTop L.δ)).min Set.univ ⟨j, Set.mem_univ j⟩
  have hm : IsMin m := fun b _ =>
    not_lt.1 ((wellFounded_lt (α := WithTop L.δ)).not_lt_min Set.univ (Set.mem_univ b))
  have h := c_le hW L hS m j
    (not_lt.1 ((wellFounded_lt (α := WithTop L.δ)).not_lt_min Set.univ (Set.mem_univ j)))
  rwa [c_min hW L hS m hm] at h

theorem c_succ {i : L.δ} {j : WithTop L.δ} (h : (i : WithTop L.δ) ⋖ j) :
    c hW L hS j = succStage L hS (c hW L hS i) i :=
  (infra_78_engine_succ_eq (s0 L) () (fun _ _ => ()) (sopF L hS) (lopF hW L) h).1.trans
    (sop_coe L hS i _)

theorem val_mem (i : L.δ) (j : WithTop L.δ) (h : (i : WithTop L.δ) < j) (a : L.indexAt i) :
    ∃ o, (c hW L hS j).2.1.mapOcc o = L.val i a := by
  have hne1 : Set.Nonempty {k : WithTop L.δ | (i : WithTop L.δ) < k} := ⟨j, h⟩
  let k1 := (wellFounded_lt (α := WithTop L.δ)).min {k | (i : WithTop L.δ) < k} hne1
  have hk1 : (i : WithTop L.δ) < k1 :=
    (wellFounded_lt (α := WithTop L.δ)).min_mem {k | (i : WithTop L.δ) < k} hne1
  have hcov : (i : WithTop L.δ) ⋖ k1 := ⟨hk1, fun b hb hb2 =>
    (wellFounded_lt (α := WithTop L.δ)).not_lt_min {k | (i : WithTop L.δ) < k} hb hb2⟩
  have hk1j : k1 ≤ j := not_lt.1
    ((wellFounded_lt (α := WithTop L.δ)).not_lt_min {k | (i : WithTop L.δ) < k} h)
  obtain ⟨o, ho⟩ := succ_val L hS (c hW L hS i) i (c hW L hS k1) (c_succ hW L hS hcov) a
  refine ⟨(lmap (c_le hW L hS k1 j hk1j)).mapOcc o, ?_⟩
  rw [SystemArrow.mapOcc_of_comp_eq _ _ _
    (fun v => congrArg (fun e => e.onVertex v) (lmap_spec (c_le hW L hS k1 j hk1j))) o]
  exact ho

/-- **The pre-chain.** -/
noncomputable def preChain : TiedListPreChain L where
  stage j := (c hW L hS j).1
  into j := lmap (s0_le hW L hS j)
  into_arrow j := lmap_arrow (s0_le hW L hS j)
  step h := lmap (c_le hW L hS _ _ h)
  step_arrow h := lmap_arrow (c_le hW L hS _ _ h)
  step_comp hij hjk v := congrArg (fun e => e.onVertex v)
    (lmap_trans (c_le hW L hS _ _ hij) (c_le hW L hS _ _ hjk) (c_le hW L hS _ _ (hij.trans hjk)))
  into_step h v := congrArg (fun e => e.onVertex v)
    (lmap_trans (s0_le hW L hS _) (c_le hW L hS _ _ h) (s0_le hW L hS _))
  first i hi v := bij_of_eq (s0 L) (c hW L hS i) (c_min hW L hS i (fun b _ => hi b)) _
    (lmap_spec (s0_le hW L hS i)) v
  continuous j hno hex v x := by
    have hk : ¬ IsMin j := not_isMin_iff.2 hex
    have hs : ¬ ∃ β, β ⋖ j := fun ⟨β, hβ⟩ => hno β hβ
    obtain ⟨⟨i, hi⟩, y, hy⟩ := lim_cover hW (s0 L) j (fun j' => c hW L hS j'.1) (c hW L hS j)
      (infra_78_engine_lim_eq (s0 L) () (fun _ _ => ()) (sopF L hS) (lopF hW L) hk hs).1
      hex (fun a b h => c_le hW L hS a b h) v x
    exact ⟨i, hi, y, hy _ (lmap_spec _)⟩
  top := L.host
  toTop := (c hW L hS ⊤).2.1
  toTop_arrow := (c hW L hS ⊤).2.2
  listToTop := SystemArrow.refl _
  listToTop_arrow := W.structural_iso _ _ _ (W.isStructIso_refl _)
  comm_A v := congrArg (fun e => e.onVertex v) (lmap_spec (s0_le hW L hS ⊤))
  mark i j h a := Classical.choose (val_mem hW L hS i j h a)
  mark_step i j k hj hjk a := by
    apply SystemArrow.mapOcc_injective (c hW L hS k).2.1
    rw [SystemArrow.mapOcc_of_comp_eq _ _ _
      (fun v => congrArg (fun e => e.onVertex v) (lmap_spec (c_le hW L hS j k hjk))),
      Classical.choose_spec (val_mem hW L hS i j hj a),
      Classical.choose_spec (val_mem hW L hS i k (lt_of_lt_of_le hj hjk) a)]
  mark_spec i a := by
    rw [SystemArrow.mapOcc_refl]
    exact Classical.choose_spec (val_mem hW L hS i ⊤ (WithTop.coe_lt_top i) a)

theorem preChain_allDominated : (preChain hW L hS).AllDominatedIncrement := by
  intro i j h
  exact succ_dom L hS (c hW L hS i) i (c hW L hS j) (c_succ hW L hS h) _ _
    (lmap_spec (c_le hW L hS _ _ h.le)) _
    (fun a => Classical.choose_spec (val_mem hW L hS i j h.lt a))

end Assemble

end WtRec
end General

/-- **7.12(1) pre-chain (scheme).** Port of `infra_712_recursion` (Lemma712Recursion.lean):
well-founded recursion along `WithTop L.δ` (`infra_78_coherent_chain_engine`), successors by
`infra_713s_wt_succ`, limits by `infra_713s_wt_limit` (aec.tex 3062 "maintain a common ambient
containing the original list and the already constructed witnessing chain ... At limits take the
coherent unions"). -/
theorem infra_713s_wt_prechain (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        #(Σ i, L.indexAt i) < μ →
        ∃ C : General.TiedListPreChain L, C.AllDominatedIncrement := by
  obtain ⟨T, hT, H⟩ := infra_713s_wt_succ W hW T5 hT5 Cl
  refine ⟨T, hT, ?_⟩
  intro μ hμT hμ X L _ _ _ hsz
  exact ⟨General.WtRec.preChain hW L (H μ hμT hμ),
    General.WtRec.preChain_allDominated hW L (H μ hμT hμ)⟩

end
end AEC
end

/-! ### From infra_713s_witness -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.12, existence of witnessing chains
- excerpt: aec.tex 3075 "Lemma 7.12 supplies witnesses for any actual list with the specified finite products and identifies their whole types."
- note: piece of `infra_713s_unique`; general-scheme form of `general_lemma_7_12` (one-vertex). Pre-decomposed (Dec 8) into `infra_713s_wt_prechain` (the chain in a common ambient) and `infra_713s_wt_free` (freeness of the marks), as `infra_712_existence_at_of_parts`; assembled sorry-free.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Lemma 7.12 (existence, arbitrary scheme): a bounded product-independent list has a
witnessing chain. -/
theorem infra_713s_witness {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        Nonempty (General.TiedListWitnessingChain L) := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wt_prechain W hW T5 hT5 Cl
  obtain ⟨T2, h2, H2⟩ := infra_713s_wt_free W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ hμT hμ X L _ _ _ hPI hsz
  obtain ⟨C, hC⟩ := H1 μ hμT.1 hμ X L hsz
  exact ⟨C.toChain (H2 μ hμT.2 hμ X L hPI hsz C hC)⟩

end
end AEC
end

/-! ### From infra_713s_unique -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:692-694
- step: Lemma 7.12 supplies witnesses for any actual list with the specified finite products and identifies their whole types.
- note: general-scheme version of `infra_713_unique` (single-model, used by `general_theorem_7_13`).
  "Sufficiently closed" is read as an eligible subclass of the Convention 5.3 class `T5`
  (aec.tex 2132).
- excerpt: Lemma 7.12 supplies witnesses for any actual list with the specified finite products and identifies their whole types.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 7.13 (1), uniqueness (arbitrary scheme).** The whole type of a bounded
product-independent list of finite tuples is determined by the product data on finite sublists. -/
theorem infra_713s_unique {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        ∀ (L' : TupleList W hμ X) [L'.FiniteEach] (e : L.δ ≃ L'.δ)
            (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
          General.ProductIndependentTied L' →
          (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
          SameGaloisType L.whole L'.whole (Equiv.sigmaCongr e ei) (Equiv.refl _) := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_witness W hW T5 hT5 Cl
  obtain ⟨T2, h2, H2⟩ := infra_713s_witness_unique W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X L _ _ _ hPI hsz L' _ e ei hPI' hone
  -- order `L'.δ` along `e` (aec.tex 3075: "any actual list with the specified finite products")
  letI : LinearOrder L'.δ := LinearOrder.lift' e.symm e.symm.injective
  let eo : L.δ ≃o L'.δ := ⟨e, by intro a b; change e.symm (e a) ≤ e.symm (e b) ↔ a ≤ b; simp⟩
  haveI : WellFoundedLT L'.δ := ⟨((InvImage.wf e.symm wellFounded_lt).mono (fun a b h => h)).apply⟩
  have hsz' : #(Σ i, L'.indexAt i) < μ :=
    (Cardinal.mk_congr (Equiv.sigmaCongr e ei)).symm.trans_lt hsz
  exact H2 μ m2 hμ X L L' eo ei (fun i => L.finite_each i) hsz
    (H1 μ m1 hμ X L hPI hsz) (H1 μ m1 hμ X L' hPI' hsz') hone

end
end AEC
end

/-! ### From infra_713s_lift_det -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: A tied-free lift of the whole type is determined by its finite projections (witnessed uniqueness at the receiving base).
- excerpt: aec.tex 3075 "Applying witnessed uniqueness at the receiving base proves the first assertion"
- note: piece of `infra_713s_lift`. Any-scheme port of `infra_713_lift_det_permitted`
  (`AEC/Section7/Theorem713.lean`): the coordinates of `q` and of `q'` form lists over `B` indexed
  like `L`; the first is product-independent by `infra_713s_lift_proj`, the second by
  `infra_713s_pi_core` (its finite projections have the types of those of `q`, hence are tied free
  lifts too, `infra_79s_tiedFreeMixed_right_congr`); Theorem 7.13(1a) at `B`
  (`infra_713s_unique`, "witnessed uniqueness at the receiving base") gives equal whole types.
  Label: interpretation (not a REPAIR OF ENGLISH PROOF, not a REPAIR OF STUB DECOMPOSITION).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A tied-free lift of the whole type is determined by its finite projections (witnessed uniqueness at the receiving base). -/
theorem infra_713s_lift_det {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        ∀ (B : W.Object μ hμ)
            (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ B))
            (hf : W.permitted (X := X) (Y := B) f)
            (q : GaloisTypeRep K S W hμ B) (eq : L.whole.idx ≃ q.idx),
          General.IsTiedFree f L.whole q eq → q.ν = μ →
          ∀ (q' : GaloisTypeRep K S W hμ B) (eq' : q.idx ≃ q'.idx),
            q'.ν = μ →
            (∀ (ι : Type u) [Finite ι] (ix : ι → q.idx), Function.Injective ix →
              SameGaloisType (q.reindex ix) (q'.reindex (fun s => eq' (ix s)))
                (Equiv.refl _) (Equiv.refl _)) →
            SameGaloisType q q' eq' (Equiv.refl _) := by
  classical
  obtain ⟨T1, h1, Hcf⟩ := infra_713s_cf_project W hW T5 hT5
  obtain ⟨T2, h2, Hpi⟩ := infra_713s_pi_core W hW T5 hT5
  obtain ⟨T3, h3, Hlp⟩ := infra_713s_lift_proj W hW T5 hT5
  obtain ⟨T4, h4, Huq⟩ := infra_713s_unique W hW T5 hT5 Cl
  refine ⟨((T1 ∩ T2) ∩ T3) ∩ T4, ((h1.inter h2).inter h3).inter h4, ?_⟩
  rintro μ ⟨⟨⟨m1, m2⟩, m3⟩, m4⟩ hμ X L _ _ _ hPI hS B f hf q eq hq hqν q' eq' hq'ν hfin
  have hpi := Hlp μ m3 hμ X L hPI hS B f hf q eq hq hqν
  have h0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  -- tied free projections of `q'`
  have hT' : ∀ {ι : Type u} [Finite ι] (ρ : ι → L.whole.idx), Function.Injective ρ →
      General.IsTiedFree f (L.whole.reindex ρ) (q'.reindex (fun j => eq' (eq (ρ j))))
        (Equiv.refl ι) := by
    intro ι _ ρ hρ
    have h1 := Hcf μ m1 hμ f hf L.whole q eq rfl hS hqν hq ρ hρ
    have h2 := hfin ι (fun j => eq (ρ j)) (eq.injective.comp hρ)
    have hlt : #(L.whole.reindex ρ).idx < μ := (Cardinal.lt_aleph0_of_finite ι).trans_le h0
    have hM : General.IsTiedFreeMixed f (L.whole.reindex ρ) (q.reindex (fun j => eq (ρ j)))
        (Equiv.refl ι) := h1
    exact infra_79s_tiedFreeMixed_right_congr (q := L.whole.reindex ρ)
      (qB := q.reindex (fun j => eq (ρ j))) (qB' := q'.reindex (fun j => eq' (eq (ρ j)))) f
      (Equiv.refl ι) (Equiv.refl ι) hM h2 hlt (le_of_eq hqν.symm) (le_of_eq hq'ν.symm)
  obtain ⟨ν1, hν1, host1, incl1, hincl1, idx1, val1⟩ := q
  obtain ⟨ν2, hν2, host2, incl2, hincl2, idx2, val2⟩ := q'
  dsimp only at hqν hq'ν
  subst ν1 ν2
  let LB : TupleList W hμ B :=
    { δ := L.δ, host := host1, incl := incl1, incl_arrow := hincl1, indexAt := L.indexAt,
      val := fun i a => val1 (eq ⟨i, a⟩) }
  let LB' : TupleList W hμ B :=
    { δ := L.δ, host := host2, incl := incl2, incl_arrow := hincl2, indexAt := L.indexAt,
      val := fun i a => val2 (eq' (eq ⟨i, a⟩)) }
  let _ : LinearOrder LB.δ := inferInstanceAs (LinearOrder L.δ)
  have _ : WellFoundedLT LB.δ := inferInstanceAs (WellFoundedLT L.δ)
  have _ : LB.FiniteEach := ⟨fun i => L.finite_each i⟩
  have _ : LB'.FiniteEach := ⟨fun i => L.finite_each i⟩
  have hPIB : General.ProductIndependentTied LB := fun n ix hinj => hpi n ix hinj
  have hPIB' : General.ProductIndependentTied LB' := by
    intro n ix hinj
    have _ : ∀ s, Finite (L.indexAt (ix s)) := fun s => L.finite_each _
    exact ⟨LB'.subConcat n ix, _,
      Hpi μ m2 hμ X L hPI B f hf n ix hinj (fun s => LB'.one (ix s))
        (fun s => Equiv.refl _) (fun s => rfl)
        (fun s => hT' (fun a : L.indexAt (ix s) => (⟨ix s, a⟩ : Σ i, L.indexAt i))
          sigma_mk_injective)
        (LB'.subConcat n ix) (Equiv.refl _) rfl (hT' _ (infra_713s_sel_injective ix hinj)),
      infra_713s_sg_congr (SameGaloisType.refl _) (Equiv.ext fun t => rfl) rfl⟩
  have hm : ∀ i, SameGaloisType (LB.one i) (LB'.one ((Equiv.refl L.δ) i)) (Equiv.refl _)
      (Equiv.refl _) := fun i => have _ := L.finite_each i
    hfin (L.indexAt i) (fun a => eq ⟨i, a⟩) (eq.injective.comp sigma_mk_injective)
  have H := Huq μ m4 hμ B LB hPIB hS LB' (Equiv.refl _) (fun i => Equiv.refl _) hPIB' hm
  have H' := infra_713s_sg_congr H (f' := Equiv.refl _) (Equiv.ext fun t => rfl) rfl
  obtain ⟨ρ, hρ, top, f1, f2, h1, h2, hcomm, hv⟩ := H'
  refine ⟨ρ, hρ, top, f1, f2, h1, h2, hcomm, fun k => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, k = eq' (eq i) := ⟨eq.symm (eq'.symm k), by simp⟩
  have hk : eq'.symm (eq' (eq i)) = eq i := eq'.symm_apply_apply _
  rw [hk]
  exact hv i

end
end AEC
end

/-! ### From infra_713s_cont_whole -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the finite data determine the whole tied-free type at the union
- excerpt: aec.tex 3077 "These finite data are precisely the finite data of the free lift of the original whole marginal. By the first assertion they determine its whole type at the union."
- note: piece of `infra_713s_continuity`; the chain, arrow and lift are those of Definition 7.7
  (`General.SatisfiesContinuityTied`), at every level of the closure tail.
- proof: the restriction `p₀` of the mark to `C₀` is a tied free lift of the PI list `L` (from level
  `μ` to `μ'`), so its finite projections are tied finite products of its factor projections
  (`infra_713s_lift_proj_mixed`, "including its mixed-level interpretation"): the list `L₀` of the
  coordinates of `p₀` over `C₀` is product independent at `μ'`. Let `q` be a tied free lift of `p₀`
  along `C₀ → ⋃` (`infra_610s_exist`). Its finite projections are tied free lifts of those of `p₀`
  (`infra_713s_cf_project`), as are those of the mark by hypothesis, so they agree
  (`infra_610s_unique`). By the first assertion (`infra_713s_lift_det` at `μ'`), `q` and the mark have
  the same type, and the mark is the tied free lift (`infra_79s_tiedFreeMixed_right_congr`).
- REPAIR OF STUB DECOMPOSITION: the stub quantified over every `μ'` of the closure tail; the proof
  applies the first assertion (Theorem 7.13(1), `infra_713s_lift_det`) and Theorem 6.10 at `μ'`,
  which hold on their eligible subclasses, so `μ' ∈ T` is added, as in `infra_713s_cont_finite`.
  Definition 7.7 only asks for a tail ("at every sufficiently closed eligible level", aec.tex 2802
  "every larger auxiliary sufficiently closed level below is chosen in its unbounded refined
  subclass"), and `infra_713s_continuity` takes its tail inside this `T`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- If every finite sublist of the mark is tied free over the union, the whole mark is. -/
theorem infra_713s_cont_whole {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
      ∀ μ' (hμ' : μ' ∈ W.eligible), μ' ∈ Cl.tail → μ' ∈ T → μ ≤ μ' →
      ∀ (C' : General.LevelKChain W hμ')
        (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ' (C'.obj 0 C'.hlim.1)))
        (_hg : W.permitted (X := X) (Y := C'.obj 0 C'.hlim.1) g)
        (b : GaloisTypeRep K S W hμ' C'.unionObj) (e : L.whole.idx ≃ b.idx),
        b.ν = μ' →
        General.IsTiedFreeMixed g L.whole
          (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)) e →
        (∀ (ι : Type u) [Finite ι] (ix : ι → b.idx), Function.Injective ix →
          General.IsTiedFree (C'.toUnion 0 C'.hlim.1)
            ((b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)).reindex ix)
            (b.reindex ix) (Equiv.refl _)) →
        General.IsTiedFree (C'.toUnion 0 C'.hlim.1)
          (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)) b
          (Equiv.refl _) := by
  classical
  obtain ⟨T1, h1, Hlp⟩ := infra_713s_lift_proj_mixed W hW T5 hT5
  obtain ⟨T2, h2, Hcf⟩ := infra_713s_cf_project W hW T5 hT5
  obtain ⟨T3, h3, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T4, h4, Huq⟩ := infra_610s_unique W hW T5 hT5
  obtain ⟨T6, h6, Hld⟩ := infra_713s_lift_det W hW T5 hT5 Cl
  refine ⟨(((T1 ∩ T2) ∩ T3) ∩ T4) ∩ T6, (((h1.inter h2).inter h3).inter h4).inter h6, ?_⟩
  rintro μ ⟨⟨⟨⟨m1, -⟩, -⟩, -⟩, -⟩ hμ X L _ _ _ hPI hsz μ' hμ' - ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n6⟩ hle
    C' g hg b e hb ht hfin
  have hsz' : #(Σ i, L.indexAt i) < μ' := hsz.trans_le hle
  -- the coordinates of the restriction are tied finite products (first assertion, mixed levels)
  have hpi := Hlp μ μ' m1 n1 hμ hμ' hle X L hPI hsz _ g hg
    (b.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)) e ht hb
  obtain ⟨ν1, hν1, host, incl, hincl, idx, val⟩ := b
  dsimp only at hb
  subst hb
  let b' : GaloisTypeRep K S W hμ' C'.unionObj := ⟨ν1, hν1, host, incl, hincl, idx, val⟩
  let p0 := b'.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)
  let L0 : TupleList W hμ' (C'.obj 0 C'.hlim.1) :=
    { δ := L.δ, host := p0.host, incl := p0.incl, incl_arrow := p0.incl_arrow,
      indexAt := L.indexAt, val := fun i a => p0.val (e ⟨i, a⟩) }
  let _ : LinearOrder L0.δ := inferInstanceAs (LinearOrder L.δ)
  have _ : WellFoundedLT L0.δ := inferInstanceAs (WellFoundedLT L.δ)
  have _ : L0.FiniteEach := ⟨fun i => L.finite_each i⟩
  have hPI0 : General.ProductIndependentTied L0 := fun n ix hinj => hpi n ix hinj
  -- the tied free lift of the restriction along `C₀ → ⋃`
  obtain ⟨q, eq, hqν, -, hq⟩ := Hex ν1 ν1 n3 n3 hμ' hμ' le_rfl (C'.toUnion 0 C'.hlim.1)
    (C'.toUnion_arrow 0 C'.hlim.1) L0.whole rfl hsz'
  have hq' : General.IsTiedFree (C'.toUnion 0 C'.hlim.1) L0.whole q eq := hq
  -- its finite projections agree with those of the mark
  have hfin' : ∀ (ι : Type u) [Finite ι] (ix : ι → q.idx), Function.Injective ix →
      SameGaloisType (q.reindex ix) (b'.reindex (fun s => (eq.symm.trans e) (ix s)))
        (Equiv.refl _) (Equiv.refl _) := by
    intro ι _ ix hix
    let ρ : ι → L0.whole.idx := fun s => eq.symm (ix s)
    have hρ : Function.Injective ρ := eq.symm.injective.comp hix
    have hlt : #(L0.whole.reindex ρ).idx < ν1 :=
      (Cardinal.lt_aleph0_of_finite ι).trans_le (W.eligible_infinite _ hμ')
    have H1 := Hcf ν1 n2 hμ' (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1) L0.whole q eq
      rfl hsz' hqν hq' ρ hρ
    have H2 : General.IsTiedFreeMixed (C'.toUnion 0 C'.hlim.1) (L0.whole.reindex ρ)
        (b'.reindex (fun s => e (ρ s))) (Equiv.refl ι) :=
      hfin ι (fun s => e (ρ s)) (e.injective.comp hρ)
    have H := Huq ν1 ν1 n4 n4 hμ' hμ' le_rfl (C'.toUnion 0 C'.hlim.1)
      (C'.toUnion_arrow 0 C'.hlim.1) (L0.whole.reindex ρ) (q.reindex (fun j => eq (ρ j)))
      (b'.reindex (fun s => e (ρ s))) (Equiv.refl ι) (Equiv.refl ι)
      rfl hlt hqν rfl H1 H2
    have hfun : (fun j => eq (ρ j)) = ix := funext fun j => eq.apply_symm_apply _
    rw [hfun] at H
    exact H
  -- by the first assertion they have the same type
  have hSG := Hld ν1 n6 hμ' (C'.obj 0 C'.hlim.1) L0 hPI0 hsz' C'.unionObj
    (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1) q eq hq' hqν b' (eq.symm.trans e) rfl
    hfin'
  have hR := infra_79s_tiedFreeMixed_right_congr (C'.toUnion 0 C'.hlim.1) eq (eq.symm.trans e)
    hq hSG hsz' (le_of_eq hqν.symm) le_rfl
  -- the restriction and the list of its coordinates have the same type
  have hperm : W.permitted (X := p0.host) (Y := p0.host) (SystemArrow.refl (W.asSystem p0.hν p0.host)) :=
    W.structural_iso p0.host p0.host (SystemArrow.refl _) (W.isStructIso_refl p0.host)
  have hS0 : SameGaloisType p0 L0.whole e.symm (Equiv.refl _) :=
    ⟨ν1, hμ', p0.host, SystemArrow.refl _, SystemArrow.refl _, hperm, hperm, fun v => rfl,
      fun i => rfl⟩
  have hT := infra_713s_tiedFree_base_sameGalois (C'.toUnion 0 C'.hlim.1) L0.whole p0 hsz'
    e.symm hS0 b' _ hR
  have hE : e.symm.trans (eq.trans (eq.symm.trans e)) = Equiv.refl _ := by
    ext k
    show e (eq.symm (eq (e.symm k))) = k
    exact (congrArg e (eq.symm_apply_apply (e.symm k))).trans (e.apply_symm_apply k)
  exact hE ▸ hT

end
end AEC
end

/-! ### From infra_713s_lift -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:694-698
- step: The finite projections of a free lift are the free lifts of the finite projections, by Proposition 6.12. They are therefore the required products of the lifted marginal types. Applying witnessed uniqueness at the receiving base proves the first assertion.
- note: general-scheme version of `infra_713_lift` (single-model, used by `general_theorem_7_13`).
  "Sufficiently closed" is read as an eligible subclass of the Convention 5.3 class `T5`
  (aec.tex 2132).
- excerpt: The finite projections of a free lift are the free lifts of the finite projections, by Proposition 6.12. They are therefore the required products of the lifted marginal types. Applying witnessed uniqueness at the receiving base proves the first assertion.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 7.13 (1), free lift (arbitrary scheme).** The tied free lift `q` of the whole
type along a permitted `f : X → B` is product-independent and is the unique whole type over `B`
with the lifted finite data. -/
theorem infra_713s_lift {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        ∀ (B : W.Object μ hμ)
            (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ B))
            (hf : W.permitted (X := X) (Y := B) f)
            (q : GaloisTypeRep K S W hμ B) (eq : L.whole.idx ≃ q.idx),
          General.IsTiedFree f L.whole q eq → q.ν = μ →
          (∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
            ∃ (joint : GaloisTypeRep K S W hμ B)
              (E : (Σ s, ((q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))).idx) ≃
                joint.idx),
              General.IsFiniteProductTied n
                (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) joint E ∧
              SameGaloisType
                (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) joint E
                (Equiv.refl _)) ∧
          ∀ (q' : GaloisTypeRep K S W hμ B) (eq' : q.idx ≃ q'.idx),
            q'.ν = μ →
            (∀ (ι : Type u) [Finite ι] (ix : ι → q.idx), Function.Injective ix →
              SameGaloisType (q.reindex ix) (q'.reindex (fun s => eq' (ix s)))
                (Equiv.refl _) (Equiv.refl _)) →
            SameGaloisType q q' eq' (Equiv.refl _) := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_lift_proj W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_713s_lift_det W hW T5 hT5 Cl
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X L _ _ _ hPI hsz B f hf q eq htied hq
  exact ⟨H1 μ m1 hμ X L hPI hsz B f hf q eq htied hq, H2 μ m2 hμ X L hPI hsz B f hf q eq htied hq⟩

end
end AEC
end

/-! ### From infra_713s_continuity -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:700-706
- step: For continuity, take the actual coupled chain in Definition 7.7. Each finite sublist of the fixed mark is a finite tuple. Its actual free evaluations at the proper stages persist at the union by local character and transitivity. By the first assertion they determine its whole type at the union.
- note: general-scheme version of `infra_713_continuity_same_level` / `infra_713_continuity_up` (single-model, used by `general_theorem_7_13`).
  "Sufficiently closed" is read as an eligible subclass of the Convention 5.3 class `T5`
  (aec.tex 2132). Definition 7.7's level class (existential in `SatisfiesContinuityTied`) is the
  closure tail above `ℵ₀` intersected with the class of `infra_713s_cont_finite` (Proposition 6.13
  levels; aec.tex 2938 "a direct application of Proposition 6.13"). Interpretation, not a repair.
- excerpt: For continuity, take the actual coupled chain in Definition 7.7. Each finite sublist of the fixed mark is a finite tuple. Its actual free evaluations at the proper stages persist at the union by local character and transitivity. By the first assertion they determine its whole type at the union.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 7.13 (2) (arbitrary scheme).** The marked marginal `tp(b/X)` of a bounded
product-independent list of finite tuples satisfies Definition 7.7. -/
theorem infra_713s_continuity {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        General.SatisfiesContinuityTied Cl L.whole := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_cont_finite W hW T5 hT5 Cl
  obtain ⟨T2, h2, H2⟩ := infra_713s_cont_whole W hW T5 hT5 Cl
  -- Definition 7.7's tail: closure-tail levels above `ℵ₀` that also lie in `T1` (Convention 5.3:
  -- the intersection of two eligible subclasses is an eligible subclass); the tail also lies in
  -- `T2`, where the whole-type step `infra_713s_cont_whole` holds (REPAIR OF STUB DECOMPOSITION)
  have hCl : EligibleSubclass T5 (testingClosed Cl (fun _ => 0)) := by
    refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed Cl hT5.2.2 _⟩
    obtain ⟨μ, hκ, hcl, h0, hgμ⟩ :=
      general_closedTail_under Cl.P T5 hT5.2.1 hT5.2.2 (fun _ => 0) κ
    exact ⟨μ, hκ, hcl, h0, hgμ⟩
  have hI := hCl.inter (h1.inter h2)
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X L _ _ _ hPI hsz
  refine ⟨testingClosed Cl (fun _ => 0) ∩ (T1 ∩ T2), ⟨fun _ h => hT5.1 (hI.1 h), hI.2.1⟩, hI,
    fun _ h => h.1.1, ?_⟩
  intro μ' hμ' hle C' g hg b e hb ht hst
  exact H2 μ m2 hμ X L hPI hsz μ' _ hμ'.1.1 hμ'.2.2 hle C' g hg b e hb ht
    (H1 μ m1 hμ X L hPI hsz μ' _ hμ'.1.1 hμ'.2.1 hle C' g hg b e hb ht hst)

end
end AEC
end
