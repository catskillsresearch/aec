module

public import AEC.Section7.Infra_713s_s0_Part1
public import AEC.Section7.ChainEngine
public import AEC.Section6.Infra_612s_a
public import AEC.Section7.general_proposition_7_5_scheme_product_free
public import AEC.Section6.infra_613s_trans
public import AEC.Section7.Infra_79s_s0_a

@[expose] public section
/-! ### From infra_713s_wu_recursion -/
section
/-!
- result: Lemma 7.12(2) (uniqueness), arbitrary working scheme
- step: the recursion of the common objects `N_i` along `j ≤ δ` and the final common ambient
- excerpt: aec.tex 3056-3058 "Build common objects N_i and coherent arrows from M_i^0, M_i^1 into N_i, agreeing on A and identifying all marks already processed. At a successor, ... Retain the old common object throughout. At limits, coherent unions give the required arrows. The final common ambient identifies every mark."
- note: piece of `infra_713s_wu_short` and `infra_713s_wu_long`; general-scheme port of
  `infra_712u_good2` (which subsumes `infra_712u_good`): the `ChainEngine` recursion with the
  successor operator `infra_713s_wu_succ_R` (kept state `infra_713s_wu_trivial_R` at trivial
  indices) and the limit operator `infra_713s_wu_stable_R` / `infra_713s_wu_cof_R`. Any length
  of chain: a list of total size `< µ` has at most `µ` nontrivial indices
  (`infra_713s_wu_nontriv_card`). Interpretation, not a repair.
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
  {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {A : W.Object μ hμ} {L L' : TupleList W hμ A} [LinearOrder L.δ] [LinearOrder L'.δ]
  (C : General.TiedListWitnessingChain L) (C' : General.TiedListWitnessingChain L')
  (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i))
  (Hs : infra_713s_wuSuccHyp W μ hμ) (hap : General.AmalgamationAt W hμ)
  (hW : IsWorkingPackage W) (hsz : #(Σ i, L.indexAt i) < μ)
  (hone : ∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _))

omit [LinearOrder L'.δ] in
theorem infra_713s_wu_succ_unique {β k₁ k₂ : WithTop L.δ} (h₁ : β ⋖ k₁) (h₂ : β ⋖ k₂) :
    k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · exact absurd hlt (h₂.2 h₁.lt)
  · exact heq
  · exact absurd hgt (h₁.2 h₂.lt)

open Classical in
/-- Successor operator: keep the state at trivial indices, else the free-lift step. -/
def infra_713s_wu_sop (β : WithTop L.δ) (s : infra_713s_wuState W μ hμ) :
    infra_713s_wuState W μ hμ × (infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ) :=
  if H : infra_713s_wuTriv C C' e β ∧ ∃ k, β ⋖ k ∧ infra_713s_wuOK C C' e ei β s then
    Classical.choose (infra_713s_wu_trivial_R C C' e ei β H.2.choose H.2.choose_spec.1 s
      H.2.choose_spec.2 H.1)
  else if H : ∃ k, β ⋖ k ∧ infra_713s_wuOK C C' e ei β s then
    Classical.choose (infra_713s_wu_succ_R C C' e ei Hs hap hW hsz hone β H.choose
      H.choose_spec.1 s H.choose_spec.2)
  else (s, id)

theorem infra_713s_wu_sop_spec {β k : WithTop L.δ} (hβ : β ⋖ k) (s : infra_713s_wuState W μ hμ)
    (hs : infra_713s_wuOK C C' e ei β s) :
    infra_713s_wuSuccSpec C C' e ei β k s (infra_713s_wu_sop C C' e ei Hs hap hW hsz hone β s) ∧
      (infra_713s_wuTriv C C' e β →
        (infra_713s_wu_sop C C' e ei Hs hap hW hsz hone β s).1.1 = s.1 ∧
        (infra_713s_wu_sop C C' e ei Hs hap hW hsz hone β s).2 = id) := by
  classical
  by_cases hT : infra_713s_wuTriv C C' e β
  · have H : infra_713s_wuTriv C C' e β ∧ ∃ k, β ⋖ k ∧ infra_713s_wuOK C C' e ei β s :=
      ⟨hT, k, hβ, hs⟩
    have hck : H.2.choose = k := infra_713s_wu_succ_unique H.2.choose_spec.1 hβ
    have hdef : infra_713s_wu_sop C C' e ei Hs hap hW hsz hone β s = Classical.choose
        (infra_713s_wu_trivial_R C C' e ei β H.2.choose H.2.choose_spec.1 s H.2.choose_spec.2
          H.1) :=
      dite_eq_left H
    have spec := Classical.choose_spec (infra_713s_wu_trivial_R C C' e ei β H.2.choose
      H.2.choose_spec.1 s H.2.choose_spec.2 H.1)
    rw [← hdef, hck] at spec
    exact ⟨spec.1, fun _ => spec.2⟩
  · have Hc : ∃ k', β ⋖ k' ∧ infra_713s_wuOK C C' e ei β s := ⟨k, hβ, hs⟩
    have hck : Hc.choose = k := infra_713s_wu_succ_unique Hc.choose_spec.1 hβ
    have hdef : infra_713s_wu_sop C C' e ei Hs hap hW hsz hone β s =
        Classical.choose (infra_713s_wu_succ_R C C' e ei Hs hap hW hsz hone β Hc.choose
          Hc.choose_spec.1 s Hc.choose_spec.2) := by
      unfold infra_713s_wu_sop
      rw [dite_eq_right (fun H => hT H.1), dite_eq_left Hc]
    have spec := Classical.choose_spec (infra_713s_wu_succ_R C C' e ei Hs hap hW hsz hone β
      Hc.choose Hc.choose_spec.1 s Hc.choose_spec.2)
    rw [← hdef, hck] at spec
    exact ⟨spec, fun h => absurd h hT⟩

open Classical in
/-- Limit operator: keep the state at stable limits, else a small cofinal union. -/
def infra_713s_wu_lop (k : WithTop L.δ) (cf : Set.Iio k → infra_713s_wuState W μ hμ)
    (mf : Set.Iio k → Set.Iio k → infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ) :
    infra_713s_wuState W μ hμ × (Set.Iio k → infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ) :=
  if H : infra_713s_wuLimHyp C C' e ei k cf mf then
    if HS : ∃ b, infra_713s_wuStableAt C C' e k cf mf b then
      Classical.choose (infra_713s_wu_stable_R C C' e ei k cf mf H HS.choose HS.choose_spec)
    else if HC : ∃ D : Set (Set.Iio k), #D ≤ μ ∧ ∀ i, ∃ d ∈ D, i ≤ d then
      Classical.choose (infra_713s_wu_cof_R C C' e ei hW k cf mf H HC)
    else ((A, id, id), fun _ => id)
  else ((A, id, id), fun _ => id)

theorem infra_713s_wu_base_all (H : ∃ k : WithTop L.δ, IsMin k) :
    ∃ s, ∀ k, IsMin k → infra_713s_wuOK C C' e ei k s := by
  obtain ⟨k0, hk0⟩ := H
  obtain ⟨s, hs⟩ := infra_713s_wu_base_R C C' e ei k0 hk0
  refine ⟨s, fun k hk => ?_⟩
  obtain rfl : k0 = k := le_antisymm ((le_total k0 k).elim id fun h => hk0 h)
    ((le_total k k0).elim id fun h => hk h)
  exact hs

open Classical in
/-- Base state. -/
def infra_713s_wu_s0 : infra_713s_wuState W μ hμ :=
  if H : ∃ k : WithTop L.δ, IsMin k then Classical.choose (infra_713s_wu_base_all C C' e ei H)
  else (A, id, id)

variable [WellFoundedLT L.δ]

/-- The recursion's stage. -/
def infra_713s_wuO (k : WithTop L.δ) : infra_713s_wuState W μ hμ :=
  infra_78_engineObj (infra_713s_wu_s0 C C' e ei) id (fun f g => g ∘ f)
    (infra_713s_wu_sop C C' e ei Hs hap hW hsz hone) (infra_713s_wu_lop C C' e ei hW) k

/-- The recursion's transitions. -/
def infra_713s_wuMp (i k : WithTop L.δ) : infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ :=
  infra_78_engineMap (infra_713s_wu_s0 C C' e ei) id (fun f g => g ∘ f)
    (infra_713s_wu_sop C C' e ei Hs hap hW hsz hone) (infra_713s_wu_lop C C' e ei hW) i k

theorem infra_713s_wuMp_self (k : WithTop L.δ) :
    infra_713s_wuMp C C' e ei Hs hap hW hsz hone k k = id := by
  unfold infra_713s_wuMp
  by_cases hs : ∃ β, β ⋖ k
  · obtain ⟨β, hβ⟩ := hs
    rw [(infra_78_engine_succ_eq _ _ _ _ _ hβ).2 k, ite_eq_right (lt_irrefl k)]
  by_cases hk : IsMin k
  · rw [(infra_78_engine_min_eq _ _ _ _ _ hk).2 k]
  · rw [(infra_78_engine_lim_eq _ _ _ _ _ hk hs).2 k, dite_eq_right (lt_irrefl k)]

/-- Validity of the recursion up to stage `k`, with constancy along trivial stretches. -/
def infra_713s_wuGood (k : WithTop L.δ) : Prop :=
  infra_713s_wuOK C C' e ei k (infra_713s_wuO C C' e ei Hs hap hW hsz hone k) ∧
  (∀ i (h : i ≤ k),
    infra_713s_wuIsArr (infra_713s_wuO C C' e ei Hs hap hW hsz hone i).1
      (infra_713s_wuO C C' e ei Hs hap hW hsz hone k).1
      (infra_713s_wuMp C C' e ei Hs hap hW hsz hone i k) ∧
    (∀ o, infra_713s_wuMp C C' e ei Hs hap hW hsz hone i k
        ((infra_713s_wuO C C' e ei Hs hap hW hsz hone i).2.1 ⟨C.stage i, o⟩) =
      (infra_713s_wuO C C' e ei Hs hap hW hsz hone k).2.1 ⟨C.stage k, (C.step h).mapOcc o⟩) ∧
    (∀ o, infra_713s_wuMp C C' e ei Hs hap hW hsz hone i k
        ((infra_713s_wuO C C' e ei Hs hap hW hsz hone i).2.2 ⟨C'.stage (e.withTopCongr i), o⟩) =
      (infra_713s_wuO C C' e ei Hs hap hW hsz hone k).2.2
        ⟨C'.stage (e.withTopCongr k), (C'.step (e.withTopCongr.monotone h)).mapOcc o⟩)) ∧
  (∀ i j, i ≤ j → j ≤ k → ∀ o,
    infra_713s_wuMp C C' e ei Hs hap hW hsz hone i k
        ⟨(infra_713s_wuO C C' e ei Hs hap hW hsz hone i).1, o⟩ =
      infra_713s_wuMp C C' e ei Hs hap hW hsz hone j k
        (infra_713s_wuMp C C' e ei Hs hap hW hsz hone i j
          ⟨(infra_713s_wuO C C' e ei Hs hap hW hsz hone i).1, o⟩)) ∧
  (∀ b (hbk : b ≤ k), (∀ β, b ≤ β → β < k → infra_713s_wuTriv C C' e β) →
    (infra_713s_wuO C C' e ei Hs hap hW hsz hone k).1 =
        (infra_713s_wuO C C' e ei Hs hap hW hsz hone b).1 ∧
    (∀ w : infra_713s_wuU W μ hμ, w.1 = (infra_713s_wuO C C' e ei Hs hap hW hsz hone b).1 →
      infra_713s_wuMp C C' e ei Hs hap hW hsz hone b k w = w) ∧
    (∀ v, Function.Surjective ((C.step hbk).onVertex v)) ∧
    (∀ v, Function.Surjective ((C'.step (e.withTopCongr.monotone hbk)).onVertex v)))

/-- **The recursion is valid at every stage.** -/
theorem infra_713s_wu_good (k : WithTop L.δ) :
    infra_713s_wuGood C C' e ei Hs hap hW hsz hone k := by
  classical
  induction k using WellFoundedLT.induction with
  | _ k IH =>
  unfold infra_713s_wuGood
  set O := infra_713s_wuO C C' e ei Hs hap hW hsz hone with hOdef
  set Mp := infra_713s_wuMp C C' e ei Hs hap hW hsz hone with hMpdef
  have hself : ∀ j, Mp j j = id := infra_713s_wuMp_self C C' e ei Hs hap hW hsz hone
  have hselfo : ∀ j w, Mp j j w = w := fun j w => by rw [hself]; rfl
  -- the identity clauses at `i = k`
  have hdiag : ∀ (h : k ≤ k), infra_713s_wuIsArr (O k).1 (O k).1 (Mp k k) ∧
      (∀ o, Mp k k ((O k).2.1 ⟨C.stage k, o⟩) = (O k).2.1 ⟨C.stage k, (C.step h).mapOcc o⟩) ∧
      (∀ o, Mp k k ((O k).2.2 ⟨C'.stage (e.withTopCongr k), o⟩) = (O k).2.2
        ⟨C'.stage (e.withTopCongr k), (C'.step (e.withTopCongr.monotone h)).mapOcc o⟩) := by
    intro h
    rw [hself]
    refine ⟨infra_713s_wuIsArr.id _, fun o => ?_, fun o => ?_⟩
    · rw [infra_713s_wu_step_self]; rfl
    · rw [infra_713s_wu_step_self]; rfl
  have hstabk : ∀ (hbk : k ≤ k), (O k).1 = (O k).1 ∧
      (∀ w : infra_713s_wuU W μ hμ, w.1 = (O k).1 → Mp k k w = w) ∧
      (∀ v, Function.Surjective ((C.step hbk).onVertex v)) ∧
      (∀ v, Function.Surjective ((C'.step (e.withTopCongr.monotone hbk)).onVertex v)) := by
    intro hbk
    refine ⟨rfl, fun w _ => hselfo k w, fun v x => ⟨x, ?_⟩, fun v x => ⟨x, ?_⟩⟩
    · rw [infra_713s_wu_step_refl C k hbk]; rfl
    · rw [infra_713s_wu_step_refl C' _ (e.withTopCongr.monotone hbk)]; rfl
  by_cases hs : ∃ β, β ⋖ k
  · obtain ⟨β, hβ⟩ := hs
    have IHβ := IH β hβ.lt
    obtain ⟨spec, hTr⟩ := infra_713s_wu_sop_spec C C' e ei Hs hap hW hsz hone hβ (O β) IHβ.1
    set R := infra_713s_wu_sop C C' e ei Hs hap hW hsz hone β (O β) with hRdef
    obtain ⟨okR, harr, hstep⟩ := spec
    have hO : O k = R.1 := (infra_78_engine_succ_eq _ _ _ _ _ hβ).1
    have hM : ∀ i, Mp i k = if i < k then R.2 ∘ Mp i β else id :=
      (infra_78_engine_succ_eq _ _ _ _ _ hβ).2
    have hle : ∀ i, i < k → i ≤ β := fun i hi => hβ.le_of_lt hi
    refine ⟨hO ▸ okR, fun i hik => ?_, fun i j hij hjk o => ?_, fun b hbk hT => ?_⟩
    · rcases hik.lt_or_eq with hik | rfl
      · have hiβ := hle i hik
        obtain ⟨a1, a2, a3⟩ := IHβ.2.1 i hiβ
        rw [hM i, ite_eq_left hik, hO]
        refine ⟨a1.comp harr, fun o => ?_, fun o => ?_⟩
        · exact (congrArg R.2 (a2 o)).trans (((hstep hβ.le).1 _).symm.trans
            (congrArg (fun z => R.1.2.1 ⟨C.stage k, z⟩)
              (infra_713s_wu_step_mapOcc C hiβ hβ.le o)))
        · exact (congrArg R.2 (a3 o)).trans (((hstep hβ.le).2 _).symm.trans
            (congrArg (fun z => R.1.2.2 ⟨C'.stage (e.withTopCongr k), z⟩)
              (infra_713s_wu_step_mapOcc C' (e.withTopCongr.monotone hiβ)
                (e.withTopCongr.monotone hβ.le) o)))
      · exact hdiag hik
    · rcases hjk.lt_or_eq with hjk | rfl
      · have hik := lt_of_le_of_lt hij hjk
        rw [hM i, ite_eq_left hik, hM j, ite_eq_left hjk]
        exact congrArg R.2 (IHβ.2.2.1 i j hij (hle j hjk) o)
      · rw [hselfo]
    · rcases hbk.lt_or_eq with hbk' | rfl
      · have hbβ := hle b hbk'
        have hTβ := hT β hbβ hβ.lt
        obtain ⟨hN, hMb, hs1, hs2⟩ := IHβ.2.2.2 b hbβ fun β' h1 h2 => hT β' h1 (h2.trans hβ.lt)
        obtain ⟨hR1, hR2⟩ := hTr hTβ
        refine ⟨by rw [hO, hR1, hN], fun w hw => ?_, fun v x => ?_, fun v x => ?_⟩
        · rw [hM b, ite_eq_left hbk', hR2]
          exact hMb w hw
        · obtain ⟨y, rfl⟩ := (hTβ.2 k hβ v).1 x
          obtain ⟨z, rfl⟩ := hs1 v y
          exact ⟨z, (DFunLike.congr_fun (C.step_comp hbβ hβ.le v) z).symm⟩
        · obtain ⟨y, rfl⟩ := (hTβ.2 k hβ v).2 x
          obtain ⟨z, rfl⟩ := hs2 v y
          exact ⟨z, (DFunLike.congr_fun (C'.step_comp (e.withTopCongr.monotone hbβ)
            (e.withTopCongr.monotone hβ.le) v) z).symm⟩
      · exact hstabk hbk
  by_cases hk : IsMin k
  · have hk' : ∀ j, k ≤ j := fun j => (le_total k j).elim id (fun h => hk h)
    have H : ∃ k : WithTop L.δ, IsMin k := ⟨k, hk⟩
    have hs0 : infra_713s_wu_s0 C C' e ei =
        Classical.choose (infra_713s_wu_base_all C C' e ei H) := dite_eq_left H
    have spec := Classical.choose_spec (infra_713s_wu_base_all C C' e ei H) k hk
    rw [← hs0] at spec
    have hO : O k = infra_713s_wu_s0 C C' e ei := (infra_78_engine_min_eq _ _ _ _ _ hk).1
    have hieq : ∀ i, i ≤ k → i = k := fun i hi => le_antisymm hi (hk' i)
    refine ⟨hO ▸ spec, fun i hik => ?_, fun i j hij hjk o => ?_, fun b hbk hT => ?_⟩
    · obtain rfl := hieq i hik
      exact hdiag hik
    · obtain rfl := hieq j hjk
      obtain rfl := hieq i (hij.trans hjk)
      rw [hselfo, hselfo]
    · obtain rfl := hieq b hbk
      exact hstabk hbk
  -- limit stage
  have hs' : ∀ i, ¬ i ⋖ k := fun i h => hs ⟨i, h⟩
  have hne : ∃ i, i < k := by
    rw [not_isMin_iff] at hk
    exact hk
  let E := e.withTopCongr
  have hsE : ∀ i, ¬ i ⋖ E k := fun i hi => by
    have h1 : E (E.symm i) ⋖ E k := by rw [E.apply_symm_apply]; exact hi
    exact hs' _ ((apply_covBy_apply_iff E).1 h1)
  let cf : Set.Iio k → infra_713s_wuState W μ hμ := fun j => O j.1
  let mf : Set.Iio k → Set.Iio k → infra_713s_wuU W μ hμ → infra_713s_wuU W μ hμ :=
    fun i j => Mp i.1 j.1
  have HL : infra_713s_wuLimHyp C C' e ei k cf mf :=
    ⟨hs', hne, fun i => (IH i.1 i.2).1, fun i j h => ((IH j.1 j.2).2.1 i.1 h).1,
      fun i o => hselfo i.1 _, fun i j l hij hjl o => (IH l.1 l.2).2.2.1 i.1 j.1 hij hjl o,
      fun i j h o => ((IH j.1 j.2).2.1 i.1 h).2.1 o, fun i j h o => ((IH j.1 j.2).2.1 i.1 h).2.2 o⟩
  have hO : O k = (infra_713s_wu_lop C C' e ei hW k cf mf).1 :=
    (infra_78_engine_lim_eq _ _ _ _ _ hk hs).1
  have hM : ∀ i (hi : i < k), Mp i k = (infra_713s_wu_lop C C' e ei hW k cf mf).2 ⟨i, hi⟩ :=
    fun i hi => by
      have := (infra_78_engine_lim_eq (infra_713s_wu_s0 C C' e ei) id (fun f g => g ∘ f)
        (infra_713s_wu_sop C C' e ei Hs hap hW hsz hone) (infra_713s_wu_lop C C' e ei hW)
        hk hs).2 i
      rw [dite_eq_left hi] at this
      exact this
  -- a trivial stretch below `k` makes the system stable
  have hstab : ∀ b : Set.Iio k, (∀ β, b.1 ≤ β → β < k → infra_713s_wuTriv C C' e β) →
      infra_713s_wuStableAt C C' e k cf mf b := by
    intro b hT
    have key := fun (i : Set.Iio k) (hbi : b ≤ i) =>
      (IH i.1 i.2).2.2.2 b.1 hbi (fun β h1 h2 => hT β h1 (h2.trans i.2))
    exact ⟨fun i hbi => (key i hbi).1, fun i hbi => (key i hbi).2.1,
      fun i hbi => (key i hbi).2.2.1, fun i hbi => (key i hbi).2.2.2⟩
  have HSpec : infra_713s_wuLimSpec C C' e ei k cf mf (infra_713s_wu_lop C C' e ei hW k cf mf) ∧
      ((∃ b, infra_713s_wuStableAt C C' e k cf mf b) → ∃ b,
        infra_713s_wuStableAt C C' e k cf mf b ∧
        (infra_713s_wu_lop C C' e ei hW k cf mf).1.1 = (cf b).1 ∧
        (∀ i, b ≤ i → ∀ w : infra_713s_wuU W μ hμ, w.1 = (cf i).1 →
          (infra_713s_wu_lop C C' e ei hW k cf mf).2 i w = w) ∧
        (∀ i, i ≤ b → ∀ w, (infra_713s_wu_lop C C' e ei hW k cf mf).2 i w = mf i b w)) := by
    by_cases HS : ∃ b, infra_713s_wuStableAt C C' e k cf mf b
    · have hdef : infra_713s_wu_lop C C' e ei hW k cf mf =
          Classical.choose (infra_713s_wu_stable_R C C' e ei k cf mf HL HS.choose
            HS.choose_spec) := by
        unfold infra_713s_wu_lop
        rw [dite_eq_left HL, dite_eq_left HS]
      rw [hdef]
      have sp := Classical.choose_spec (infra_713s_wu_stable_R C C' e ei k cf mf HL HS.choose
        HS.choose_spec)
      exact ⟨sp.1, fun _ => ⟨HS.choose, HS.choose_spec, sp.2⟩⟩
    · -- the nontrivial indices below `k` are cofinal, and there are at most `μ` of them
      have HC : ∃ D : Set (Set.Iio k), #D ≤ μ ∧ ∀ i, ∃ d ∈ D, i ≤ d := by
        refine ⟨{i | ¬ infra_713s_wuTriv C C' e i.1}, ?_, fun i => ?_⟩
        · refine (Cardinal.mk_le_of_injective (f := fun d : {i : Set.Iio k |
              ¬ infra_713s_wuTriv C C' e i.1} => (⟨d.1.1, d.2⟩ :
              {β : WithTop L.δ // ¬ infra_713s_wuTriv C C' e β})) ?_).trans
            (infra_713s_wu_nontriv_card C C' e hsz)
          intro d1 d2 h
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun z : {β : WithTop L.δ // ¬ infra_713s_wuTriv C C' e β} => z.1) h
        · by_contra hcon
          apply HS
          refine ⟨i, hstab i fun β hb hβk => ?_⟩
          by_contra hn
          exact hcon ⟨⟨β, hβk⟩, hn, hb⟩
      have hdef : infra_713s_wu_lop C C' e ei hW k cf mf =
          Classical.choose (infra_713s_wu_cof_R C C' e ei hW k cf mf HL HC) := by
        unfold infra_713s_wu_lop
        rw [dite_eq_left HL, dite_eq_right HS, dite_eq_left HC]
      rw [hdef]
      exact ⟨Classical.choose_spec (infra_713s_wu_cof_R C C' e ei hW k cf mf HL HC),
        fun h => absurd h HS⟩
  set R := infra_713s_wu_lop C C' e ei hW k cf mf with hRdef
  obtain ⟨⟨okR, harr, hcoh, hst1, hst2⟩, hstR⟩ := HSpec
  refine ⟨hO ▸ okR, fun i hik => ?_, fun i j hij hjk o => ?_, fun b hbk hT => ?_⟩
  · rcases hik.lt_or_eq with hik | rfl
    · rw [hM i hik, hO]
      exact ⟨harr ⟨i, hik⟩, fun o => (hst1 ⟨i, hik⟩ o).symm, fun o => (hst2 ⟨i, hik⟩ o).symm⟩
    · exact hdiag hik
  · rcases hjk.lt_or_eq with hjk | rfl
    · have hik := lt_of_le_of_lt hij hjk
      rw [hM i hik, hM j hjk]
      exact (hcoh ⟨i, hik⟩ ⟨j, hjk⟩ hij o).symm
    · rw [hselfo]
  · rcases hbk.lt_or_eq with hbk' | rfl
    · have hstb := hstab ⟨b, hbk'⟩ hT
      obtain ⟨b'', hb'', hR1, hRid, hRmf⟩ := hstR ⟨⟨b, hbk'⟩, hstb⟩
      refine ⟨?_, fun w hw => ?_, ?_, ?_⟩
      · rw [hO, hR1]
        rcases le_total b'' ⟨b, hbk'⟩ with h | h
        · exact (hb''.1 ⟨b, hbk'⟩ h).symm
        · exact hstb.1 b'' h
      · rw [hM b hbk']
        rcases le_total b'' ⟨b, hbk'⟩ with h | h
        · exact hRid ⟨b, hbk'⟩ h w hw
        · rw [hRmf ⟨b, hbk'⟩ h w]
          exact hstb.2.1 b'' h w hw
      · exact infra_713s_wu_surj_limit C k hs' b hbk' (fun i h hi v => hstb.2.2.1 ⟨i, hi⟩ h v)
      · exact infra_713s_wu_surj_limit C' (E k) hsE (E b) (E.strictMono hbk')
          (fun i' h hi' v => by
            obtain ⟨i, rfl⟩ := E.surjective i'
            exact hstb.2.2.2 ⟨i, E.lt_iff_lt.1 hi'⟩ (E.le_iff_le.1 h) v)
    · exact hstabk hbk

end

section
universe u
open FirstOrder Cardinal
set_option linter.unusedVariables false

/-- **Lemma 7.12(2), the common object, any length (arbitrary scheme).** The recursion of
`infra_713s_wu_good` at the last stage `⊤`: "The final common ambient identifies every mark"
(aec.tex 3058). -/
theorem infra_713s_wu_recursion {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L L' : TupleList W hμ X) [LinearOrder L.δ] [WellFoundedLT L.δ]
        [LinearOrder L'.δ] [WellFoundedLT L'.δ]
        (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
        (∀ i, Finite (L.indexAt i)) → #(Σ i, L.indexAt i) < μ →
        ∀ (C : General.TiedListWitnessingChain L) (C' : General.TiedListWitnessingChain L'),
        (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
        ∃ (N : W.Object μ hμ)
          (g : SystemArrow K S (W.asSystem hμ (C.stage ⊤)) (W.asSystem hμ N))
          (g' : SystemArrow K S (W.asSystem hμ (C'.stage ⊤)) (W.asSystem hμ N)),
          W.permitted (X := C.stage ⊤) (Y := N) g ∧ W.permitted (X := C'.stage ⊤) (Y := N) g' ∧
          SystemArrow.comp (C.into ⊤) g = SystemArrow.comp (C'.into ⊤) g' ∧
          ∀ (i : L.δ) (a : L.indexAt i),
            g.mapOcc (C.mark i ⊤ (WithTop.coe_lt_top i) a) =
              g'.mapOcc (C'.mark (e i) ⊤ (WithTop.coe_lt_top (e i)) (ei i a)) := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wu_succ W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_79s_amalgam_subclass W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X L L' _ _ _ _ e ei hfin hsz C C' hone
  have Hs : infra_713s_wuSuccHyp W μ hμ := H1 μ m1 hμ
  have hap := H2 μ m2 hμ
  obtain ⟨⟨hG, hG', hA, hmk⟩, -, -, -⟩ := infra_713s_wu_good C C' e ei Hs hap hW hsz hone ⊤
  refine ⟨_, hG.arr, hG'.arr, hG.arr_perm, hG'.arr_perm, ?_, fun i a => ?_⟩
  · exact infra_713s_wu_arrow_eq fun o => infra_713s_wu_occ_inj (by
      have := hA o
      rw [hG.arr_apply, hG'.arr_apply] at this
      exact this)
  · have := hmk i (WithTop.coe_lt_top i) a
    rw [hG.arr_apply, hG'.arr_apply] at this
    exact infra_713s_wu_occ_inj this

end
end AEC
end

/-! ### From infra_713s_wf_sc_bc -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11, successor: free base change of the product x ⊗ b_i from A to M_i
- excerpt: aec.tex 3060 "The induction hypothesis applied to this tuple says that its joint type over M_i is free from A. Products lift freely by Proposition 6.12; hence x and b_i still have product over M_i." ; 2733 "Furthermore (p ⊗ q)^B = p_B ⊗ q^B."
- note: piece of `infra_713s_wf_sc_prod`; general-scheme counterpart of `infra_711_succ_base_change` (`infra_612s_base_change`). Proved (Dec 8): verbatim port; freeness of `b_{i₀}` is the pre-chain hypothesis `C.FreeAt i0`; free lift by Theorem 6.10 `infra_610s_exist`; Proposition 6.12 base change `infra_612s_base_change` (joints taken as their own copies); `infra_711_tiedFree_base_equiv` is `infra_79s_tiedFreeMixed_left_congr`. Not a repair.
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- Products are insensitive to a propositional change of the two inclusions (any scheme; port
of `infra_711_isProductTied_incl_congr`). -/
theorem infra_713s_isProductTied_incl_congr {W : WorkingScheme K S} {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {ν : Cardinal.{u}} {hν : ν ∈ W.eligible} {H : W.Object ν hν}
    {incl incl' : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν H)}
    {hi : W.permitted (X := A) (Y := H) incl}
    {hi' : W.permitted (X := A) (Y := H) incl'} {idx : Type u}
    {val : idx → Occurrence K S (W.asSystem hν H)}
    (q : GaloisTypeRep K S W hμ A)
    {val2 : idx ⊕ q.idx → Occurrence K S (W.asSystem hν H)}
    (h1 : incl = incl')
    (h : General.IsProductTied (⟨ν, hν, H, incl, hi, idx, val⟩ : GaloisTypeRep K S W hμ A)
      q (⟨ν, hν, H, incl, hi, idx ⊕ q.idx, val2⟩ : GaloisTypeRep K S W hμ A) (Equiv.refl _)) :
    General.IsProductTied (⟨ν, hν, H, incl', hi', idx, val⟩ : GaloisTypeRep K S W hμ A)
      q (⟨ν, hν, H, incl', hi', idx ⊕ q.idx, val2⟩ : GaloisTypeRep K S W hμ A)
      (Equiv.refl _) := by
  subst h1; exact h

/-- **Lemma 7.11, successor: free base change (scheme).** -/
theorem infra_713s_wf_sc_bc (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ] (C : General.TiedListPreChain L),
        C.AllDominatedIncrement →
        ∀ (i0 : L.δ) (j : WithTop L.δ) (h : (i0 : WithTop L.δ) ⋖ j), C.FreeAt i0 →
          ∀ x : GaloisTypeRep K S W hμ (C.stage ⊤), Finite x.idx → x.ν = μ → C.prodBelow x j →
            C.freeAt x (i0 : WithTop L.δ) →
            C.freeAt (infra_713s_pairUp C x i0) (i0 : WithTop L.δ) →
            General.IsProductTied
              ((x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)).restrict
                (C.step h.le) (C.step_arrow h.le))
              (General.infra_75_markOver (C.step h.le) (C.step_arrow h.le)
                (x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)) (C.mark i0 j h.lt))
              (General.infra_75_jointOver (C.step h.le) (C.step_arrow h.le)
                (x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)) (C.mark i0 j h.lt))
              (Equiv.refl _) := by
  classical
  obtain ⟨T1, h1, Hex0⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T2, h2, Hbc⟩ := infra_612s_base_change W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ A L _ _ _ C _ i0 j h hF x hfin hxν hprod hFx hFxb
  have hfinI : Finite (L.indexAt i0) := L.finite_each i0
  have hfinS : Finite (Σ _s : Fin 1, L.indexAt i0) := infra_711_finite_sigma1 hfinI
  rcases x with ⟨ν, hν, H, xi, hxi, idx, val⟩
  simp only at hxν
  subst hxν
  have hfinx : Finite idx := hfin
  have hlt' : ∀ (α : Type u), Finite α → #α < ν := fun α _ =>
    (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite _ hμ)
  set x : GaloisTypeRep K S W hμ (C.stage ⊤) := ⟨ν, hν, H, xi, hxi, idx, val⟩
    with hxdef
  let ix1 : Fin 1 → L.δ := fun _ => i0
  have hinj : Function.Injective ix1 := fun a b _ => Subsingleton.elim a b
  have hprodA := hprod 1 ix1 hinj (fun _ => h.lt)
  let s0 := C.step (le_top : (i0 : WithTop L.δ) ≤ ⊤)
  let sj := C.step (le_top : j ≤ ⊤)
  let sij := C.step h.le
  have hs : ∀ v a, sj.onVertex v (sij.onVertex v a) = s0.onVertex v a := fun v a =>
    congrArg (fun e => e a) (C.step_comp h.le le_top v)
  let pB := x.restrict s0 (C.step_arrow _)
  let jB := (infra_713s_pairUp C x i0).restrict s0 (C.step_arrow _)
  have hIncl : SystemArrow.comp (C.into ⊤) xi = SystemArrow.comp (C.into i0) (SystemArrow.comp s0 xi) := by
    apply SystemArrow.ext; intro v; ext a
    show xi.onVertex v ((C.into ⊤).onVertex v a) = xi.onVertex v (s0.onVertex v ((C.into i0).onVertex v a))
    rw [← C.into_step (le_top : (i0 : WithTop L.δ) ≤ ⊤) v]; rfl
  have hprodA' : General.IsProductTied (pB.restrict (C.into i0) (C.into_arrow _)) (C.selectionOver x 1 ix1)
      (jB.restrict (C.into i0) (C.into_arrow _)) (Equiv.refl _) :=
    infra_713s_isProductTied_incl_congr (C.selectionOver x 1 ix1) hIncl hprodA
  -- the mark side: `tp(bᵢ/Mᵢ)` free from `A`, pushed into `x`'s host and reindexed
  let bT := asTuple s0 (C.step_arrow _) (C.mark i0 ⊤ (WithTop.coe_lt_top i0))
  have hfree : General.IsTiedFree (C.into (i0 : WithTop L.δ)) (bT.restrict (C.into i0) (C.into_arrow _))
      bT (Equiv.refl _) := hF
  have hIμ : #(L.indexAt i0) < ν := hlt' _ inferInstance
  have hpush := infra_75s_target_push (C.into (i0 : WithTop L.δ))
    (bT.restrict (C.into i0) (C.into_arrow _)) hIμ bT (Equiv.refl _) rfl xi hxi hfree
  let qB0 : GaloisTypeRep K S W hμ (C.stage (i0 : WithTop L.δ)) :=
    ⟨ν, hμ, H, SystemArrow.comp s0 xi, W.comp s0 xi (C.step_arrow _) hxi,
      L.indexAt i0, fun k => xi.mapOcc (C.mark i0 ⊤ (WithTop.coe_lt_top i0) k)⟩
  have hpush' : General.IsTiedFreeMixed (C.into (i0 : WithTop L.δ))
      (bT.restrict (C.into i0) (C.into_arrow _)) qB0 (Equiv.refl _) := hpush
  let sel := C.selectionOver x 1 ix1
  let φ : sel.idx ≃ L.indexAt i0 :=
    { toFun := fun p => p.2
      invFun := fun k => ⟨0, k⟩
      left_inv := by
        rintro ⟨a, k⟩
        obtain rfl : a = 0 := Subsingleton.elim a 0
        rfl
      right_inv := fun _ => rfl }
  have hα : ∀ {ι : Type u}, #ι < ν → #(L.indexAt i0 ⊕ ι) < ν := fun hι => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite _ hμ) hIμ hι
  have hQ : General.IsTiedFreeMixed (C.into (i0 : WithTop L.δ)) sel qB0 (φ.trans (Equiv.refl _)) := by
    refine infra_79s_tiedFreeMixed_left_congr (C.into (i0 : WithTop L.δ))
      (q := bT.restrict (C.into i0) (C.into_arrow _)) (q' := sel) (qB := qB0) (Equiv.refl _) φ
      hpush' ?_
    intro ι Z hι
    have d := W.diagram_preserved (C.stage ⊤) H xi hxi
      (fun t => typeJoint (p := bT.restrict (C.into i0) (C.into_arrow _)) Z (Sum.map φ id t))
      (by
        have : Finite sel.idx := hfinS
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite _ hμ) (hlt' _ inferInstance) hι)
      (by
        have : Finite sel.idx := hfinS
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite _ hμ) (hlt' _ inferInstance) hι)
    refine W.diagram_symm _ _ _ _ (infra_613s_diagramEq_of_eq d (fun t => rfl) ?_)
    rintro (k | z)
    · rfl
    · show (⟨(Z z).1, xi.onVertex (Z z).1 (s0.onVertex (Z z).1 ((C.into i0).onVertex (Z z).1 (Z z).2))⟩ :
          Occurrence K S (W.asSystem hμ H)) =
        ⟨(Z z).1, xi.onVertex (Z z).1 ((C.into ⊤).onVertex (Z z).1 (Z z).2)⟩
      rw [← C.into_step (le_top : (i0 : WithTop L.δ) ≤ ⊤) (Z z).1]
      rfl
  -- the product over `Mᵢ`: a tied free lift of the mark over `x`'s host
  have hselσ : #sel.idx < ν := by
    have : Finite sel.idx := hfinS
    exact hlt' _ inferInstance
  have hxσ : #(pB.restrict (C.into i0) (C.into_arrow _)).idx < ν := hlt' _ hfinx
  obtain ⟨y, ey, hyν, -, hyT⟩ :=
    Hex0 ν ν m1 m1 hμ hμ le_rfl (B := H) pB.incl pB.incl_arrow qB0 rfl hIμ
  have hprodB : General.IsProductTied pB qB0 (pB.join y) (Equiv.sumCongr (Equiv.refl _) ey) := by
    refine ⟨pB, Equiv.refl _, SameGaloisType.refl pB, y, ey, hyT, ?_⟩
    have hh : (Equiv.sumCongr (Equiv.refl pB.idx) ey).symm.trans
        (Equiv.sumCongr (Equiv.refl pB.idx) ey) = Equiv.refl (pB.idx ⊕ y.idx) :=
      Equiv.symm_trans_self _
    exact hh ▸ SameGaloisType.refl (pB.join y)
  have Sbc := Hbc ν m2 hμ A (pB.restrict (C.into i0) (C.into_arrow _)) sel rfl rfl
    hxσ hselσ ν m2 hμ le_rfl (C.stage (i0 : WithTop L.δ)) (C.into i0) (C.into_arrow _)
    (jB.restrict (C.into i0) (C.into_arrow _)) (Equiv.refl _) pB qB0 jB (pB.join y)
    (Equiv.refl _) (φ.trans (Equiv.refl _)) (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) ey)
    hprodA' hFx hQ hFxb hprodB rfl rfl rfl jB (pB.join y) (Equiv.refl _) (Equiv.refl _)
    (SameGaloisType.refl _) (SameGaloisType.refl _) rfl hyν
  rw [Equiv.refl_trans, Equiv.refl_trans] at Sbc
  -- transport to the displayed tuples over `Mᵢ`
  have hinc : ∀ v a, sj.onVertex v (sij.onVertex v a) = s0.onVertex v a := hs
  refine ⟨pB, Equiv.refl _, ?_, y, ey, ?_, ?_⟩
  · have hperm := W.structural_iso H H (SystemArrow.refl _) (W.isStructIso_refl H)
    refine ⟨ν, hμ, H, SystemArrow.refl _, SystemArrow.refl _, hperm, hperm, ?_, fun _ => rfl⟩
    intro v
    ext a
    show xi.onVertex v (sj.onVertex v (sij.onVertex v a)) = xi.onVertex v (s0.onVertex v a)
    rw [hinc]
  · have hD : ∀ {ι : Type u} (Z : ι → Occurrence K S
        (W.asSystem hμ (C.stage (i0 : WithTop L.δ)))), #ι < ν →
        W.DiagramEq (X := H) (Y := H)
          (typeJoint (p := General.infra_75_markOver sij (C.step_arrow h.le)
            (x.restrict sj (C.step_arrow _)) (C.mark i0 j h.lt)) Z)
          (fun t => typeJoint (p := qB0) Z (Sum.map (Equiv.refl _) id t)) := by
      intro ι Z _
      refine infra_613s_diagramEq_of_eq (W.diagram_refl H
        (fun t => typeJoint (p := qB0) Z (Sum.map (Equiv.refl _) id t))) ?_ (fun t => rfl)
      rintro (k | z)
      · show xi.mapOcc (C.mark i0 ⊤ _ k) = xi.mapOcc (sj.mapOcc (C.mark i0 j h.lt k))
        exact (congrArg xi.mapOcc (C.mark_step i0 h.lt le_top k)).symm
      · show (⟨(Z z).1, xi.onVertex (Z z).1 (s0.onVertex (Z z).1 (Z z).2)⟩ :
            Occurrence K S (W.asSystem hμ H)) =
          ⟨(Z z).1, xi.onVertex (Z z).1 (sj.onVertex (Z z).1 (sij.onVertex (Z z).1 (Z z).2))⟩
        rw [hinc]
    exact infra_79s_tiedFreeMixed_left_congr pB.incl (q := qB0)
      (q' := General.infra_75_markOver sij (C.step_arrow h.le)
        (x.restrict sj (C.step_arrow _)) (C.mark i0 j h.lt)) (qB := y) ey (Equiv.refl _) hyT hD
  · obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩ := Sbc
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, ?_, ?_⟩
    · intro v
      have hv' := hc v
      have he : (General.infra_75_jointOver sij (C.step_arrow h.le) (x.restrict sj (C.step_arrow _))
          (C.mark i0 j h.lt)).incl.onVertex v = jB.incl.onVertex v := by
        ext a
        show xi.onVertex v (sj.onVertex v (sij.onVertex v a)) = xi.onVertex v (s0.onVertex v a)
        rw [hinc]
      rw [he]
      exact hv'
    · rintro (k | w)
      · exact hv (Sum.inl k)
      · have hw := hv (Sum.inr ⟨0, ey.symm w⟩)
        have hJv : (General.infra_75_jointOver sij (C.step_arrow h.le) (x.restrict sj (C.step_arrow _))
            (C.mark i0 j h.lt)).val (Sum.inr (ey.symm w)) =
            jB.val (Sum.inr ⟨0, ey.symm w⟩) := by
          show xi.mapOcc (sj.mapOcc (C.mark i0 j h.lt (ey.symm w))) =
            xi.mapOcc (C.mark i0 ⊤ _ (ey.symm w))
          exact congrArg xi.mapOcc (C.mark_step i0 h.lt le_top _)
        have hYv : (Sum.inr (ey (ey.symm w)) : pB.idx ⊕ y.idx) = Sum.inr w := by
          rw [Equiv.apply_symm_apply]
        change (⟨_, f1.onVertex _ ((General.infra_75_jointOver sij (C.step_arrow h.le)
            (x.restrict sj (C.step_arrow _)) (C.mark i0 j h.lt)).val (Sum.inr (ey.symm w))).2⟩ :
              Occurrence K S (W.asSystem hρ top)) =
          ⟨_, f2.onVertex _ ((pB.join y).val (Sum.inr w)).2⟩
        rw [hJv, ← hYv]
        exact hw

end
end AEC
end

/-! ### From infra_713s_wf_products -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: the products of a mark with finite selections of earlier marks, from product independence
- excerpt: aec.tex 3062 "At stage i, finite domination makes the actual b_i free over M_i from A: its products with finite selections of previous marks are still the original ones, since arrows preserve types."
- note: piece of `infra_713s_wf_step`; general-scheme counterpart of `infra_712_products` (Lemma712Products.lean: level copies of the partial products, Proposition 6.12 symmetry/associativity). Stub (Dec 8), split: `infra_713s_wp_list` (products in the list) and `infra_713s_wp_transfer` (transfer to the chain marks); assembled (Dec 8) as the counterpart of `infra_712_products_of_L`: marks and entries coincide in the top (`mark_spec`, `comm_A`), one amalgam each, then `infra_713s_wp_transfer`; no truncation is needed (the products are over `A`).
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **7.12(1) products below a mark (scheme).** -/
theorem infra_713s_wf_products (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L →
        ∀ (C : General.TiedListPreChain L) (i : L.δ), C.prodBelow (C.markTuple i) (i : WithTop L.δ) := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wp_list W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_713s_wp_transfer W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ hμT hμ X L _ _ _ hPI C i n ix hinj hlt
  have H := H1 μ hμT.1 hμ X L hPI i n ix hinj (fun s => WithTop.coe_lt_coe.1 (hlt s))
  have hincl : ∀ v, (C.toTop.onVertex v).comp
      ((SystemArrow.comp (C.into ⊤) (SystemArrow.refl _)).onVertex v) =
      (C.listToTop.onVertex v).comp (L.incl.onVertex v) := fun v => C.comm_A v
  have hfs : Finite (Σ s : Fin n, L.indexAt (ix s)) := by
    have := fun s : Fin n => L.finite_each (ix s)
    infer_instance
  refine H2 μ hμT.2 hμ (p := L.one i) (q := L.subConcat n ix) (J := General.consJoint L i n ix)
    (p' := (C.markTuple i).restrict (C.into ⊤) (C.into_arrow ⊤))
    (q' := C.selectionOver (C.markTuple i) n ix) (J' := C.jointWith (C.markTuple i) n ix)
    (e := Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (by rintro (a | b) <;> rfl) ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl (L.finite_each i) hfs ?_ H
  · exact ⟨μ, hμ, C.top, C.toTop, C.listToTop, C.toTop_arrow, C.listToTop_arrow, hincl,
      fun k => C.mark_spec i k⟩
  · exact ⟨μ, hμ, C.top, C.toTop, C.listToTop, C.toTop_arrow, C.listToTop_arrow, hincl,
      fun k => C.mark_spec (ix k.1) k.2⟩
  · refine ⟨μ, hμ, C.top, C.toTop, C.listToTop, C.toTop_arrow, C.listToTop_arrow, hincl, ?_⟩
    rintro (k | ⟨s, a⟩)
    · exact C.mark_spec i k
    · exact C.mark_spec (ix s) a
  · have := L.finite_each i
    exact inferInstanceAs (Finite (L.indexAt i ⊕ Σ s : Fin n, L.indexAt (ix s)))

end
end AEC
end

/-! ### From infra_713s_wu_long -/
section
/-!
- result: Lemma 7.12(2) (uniqueness), arbitrary working scheme
- step: the common objects `N_i`, chains longer than the level
- excerpt: aec.tex 3036 "In uses at level µ, the chain has total size µ, in particular |δ| ≤ µ"; 3051 "For a list of total length at most the level, the assertion means that one amalgam identifies the entire lists"; 3058 "At limits, coherent unions give the required arrows."
- note: piece of `infra_713s_wu_common`; general-scheme port of `infra_712u_common_long` (`infra_712u_good2`). The Lean `TupleList` allows empty entries, so a list of total size `< µ` may have `|δ| > µ`; all but at most `µ` indices are trivial (empty entry, onto steps on both chains, `infra_713s_wu_nontriv_card`), and the recursion `infra_713s_wu_recursion` keeps the common object at those steps (`infra_713s_wu_trivial_R`) and at limits where the system is constant (`infra_713s_wu_stable_R`), using the coherent union `infra_713s_wu_limit` over the cofinal nontrivial indices at the other limits (`infra_713s_wu_cof_R`). REPAIR OF STUB DECOMPOSITION: this case is the restriction of `infra_713s_wu_recursion`, which serves every length. Interpretation, not a repair of the English proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 7.12(2), the common object, chains longer than the level (arbitrary scheme).** -/
theorem infra_713s_wu_long {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L L' : TupleList W hμ X) [LinearOrder L.δ] [WellFoundedLT L.δ]
        [LinearOrder L'.δ] [WellFoundedLT L'.δ]
        (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
        (∀ i, Finite (L.indexAt i)) → #(Σ i, L.indexAt i) < μ → μ < #L.δ →
        ∀ (C : General.TiedListWitnessingChain L) (C' : General.TiedListWitnessingChain L'),
        (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
        ∃ (N : W.Object μ hμ)
          (g : SystemArrow K S (W.asSystem hμ (C.stage ⊤)) (W.asSystem hμ N))
          (g' : SystemArrow K S (W.asSystem hμ (C'.stage ⊤)) (W.asSystem hμ N)),
          W.permitted (X := C.stage ⊤) (Y := N) g ∧ W.permitted (X := C'.stage ⊤) (Y := N) g' ∧
          SystemArrow.comp (C.into ⊤) g = SystemArrow.comp (C'.into ⊤) g' ∧
          ∀ (i : L.δ) (a : L.indexAt i),
            g.mapOcc (C.mark i ⊤ (WithTop.coe_lt_top i) a) =
              g'.mapOcc (C'.mark (e i) ⊤ (WithTop.coe_lt_top (e i)) (ei i a)) := by
  obtain ⟨T, hT, H⟩ := infra_713s_wu_recursion W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro μ hμT hμ X L L' _ _ _ _ e ei hfin hsz hδ C C' hone
  exact H μ hμT hμ X L L' e ei hfin hsz C C' hone

end
end AEC
end

/-! ### From infra_713s_wu_short -/
section
/-!
- result: Lemma 7.12(2) (uniqueness), arbitrary working scheme
- step: the common objects `N_i`, chains of length at most the level
- excerpt: aec.tex 3036 "In uses at level µ, the chain has total size µ, in particular |δ| ≤ µ"; 3056-3058 "Build common objects N_i and coherent arrows from M_i^0, M_i^1 into N_i, agreeing on A and identifying all marks already processed. At a successor, ... At limits, coherent unions give the required arrows. The final common ambient identifies every mark."
- note: piece of `infra_713s_wu_common`; general-scheme port of `infra_712u_common_short` (the recursion `infra_712u_good` along `j ≤ δ`). REPAIR OF STUB DECOMPOSITION: the recursion `infra_713s_wu_recursion` (port of `infra_712u_good2`, which subsumes `infra_712u_good`) serves every chain length, with `infra_713s_wu_succ` at successors and the coherent union `infra_713s_wu_limit` at limits (a cofinal set of at most µ indices; here all of `Set.Iio k`, since `|δ| ≤ µ`), so this case is its restriction. Interpretation, not a repair of the English proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 7.12(2), the common object, chains of length at most the level (arbitrary scheme).** -/
theorem infra_713s_wu_short {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L L' : TupleList W hμ X) [LinearOrder L.δ] [WellFoundedLT L.δ]
        [LinearOrder L'.δ] [WellFoundedLT L'.δ]
        (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
        (∀ i, Finite (L.indexAt i)) → #(Σ i, L.indexAt i) < μ → #L.δ ≤ μ →
        ∀ (C : General.TiedListWitnessingChain L) (C' : General.TiedListWitnessingChain L'),
        (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
        ∃ (N : W.Object μ hμ)
          (g : SystemArrow K S (W.asSystem hμ (C.stage ⊤)) (W.asSystem hμ N))
          (g' : SystemArrow K S (W.asSystem hμ (C'.stage ⊤)) (W.asSystem hμ N)),
          W.permitted (X := C.stage ⊤) (Y := N) g ∧ W.permitted (X := C'.stage ⊤) (Y := N) g' ∧
          SystemArrow.comp (C.into ⊤) g = SystemArrow.comp (C'.into ⊤) g' ∧
          ∀ (i : L.δ) (a : L.indexAt i),
            g.mapOcc (C.mark i ⊤ (WithTop.coe_lt_top i) a) =
              g'.mapOcc (C'.mark (e i) ⊤ (WithTop.coe_lt_top (e i)) (ei i a)) := by
  obtain ⟨T, hT, H⟩ := infra_713s_wu_recursion W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro μ hμT hμ X L L' _ _ _ _ e ei hfin hsz hδ C C' hone
  exact H μ hμT hμ X L L' e ei hfin hsz C C' hone

end
end AEC
end

/-! ### From infra_713s_wf_sc_prod -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11, successor stage: x and b_i still have product over M_i
- excerpt: aec.tex 3060 "At a successor i + 1, the finite tuple (x, b_i) has product with every finite selection of earlier marks, by the finite product rules. The induction hypothesis applied to this tuple says that its joint type over M_i is free from A. Products lift freely by Proposition 6.12; hence x and b_i still have product over M_i."
- note: piece of `infra_713s_wf_succ`; general-scheme counterpart of `infra_711_succ_product` (`infra_711_succ_pair`, `infra_711_succ_base_change`). The freeness of `b_i` over `M_i` (a field of a witnessing chain, line 3053) is the hypothesis `C.FreeAt i0`. Assembled (Dec 8) as `infra_711_succ_product_of_parts`: the claim at `i` applied to `x` and to `(x, bᵢ)` (`infra_713s_wf_sc_pair`), then `infra_713s_wf_sc_bc`.
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Lemma 7.11, successor: the product over `Mᵢ` (scheme).** -/
theorem infra_713s_wf_sc_prod (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ] (C : General.TiedListPreChain L),
        C.AllDominatedIncrement →
        ∀ (i0 : L.δ) (j : WithTop L.δ) (h : (i0 : WithTop L.δ) ⋖ j),
          C.FreeAt i0 → C.Claim (i0 : WithTop L.δ) →
          ∀ x : GaloisTypeRep K S W hμ (C.stage ⊤), Finite x.idx → x.ν = μ → C.prodBelow x j →
            General.IsProductTied
              ((x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)).restrict
                (C.step h.le) (C.step_arrow h.le))
              (General.infra_75_markOver (C.step h.le) (C.step_arrow h.le)
                (x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)) (C.mark i0 j h.lt))
              (General.infra_75_jointOver (C.step h.le) (C.step_arrow h.le)
                (x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)) (C.mark i0 j h.lt))
              (Equiv.refl _) := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wf_sc_pair W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_713s_wf_sc_bc W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ hμT hμ X L _ _ _ C hinc i0 j h hfr hCi x hfin hxν hprod
  have hfin' : Finite (infra_713s_pairUp C x i0).idx := by
    have : Finite x.idx := hfin
    have : Finite (L.indexAt i0) := L.finite_each i0
    change Finite (x.idx ⊕ (Σ _s : Fin 1, L.indexAt i0))
    infer_instance
  exact H2 μ hμT.2 hμ X L C hinc i0 j h hfr x hfin hxν hprod
    (hCi x hfin hxν (C.prodBelow_mono h.le hprod))
    (hCi _ hfin' hxν (H1 μ hμT.1 hμ X L C hinc i0 j h hfr x hfin hxν hprod))

end
end AEC
end

/-! ### From infra_713s_wu_common -/
section
/-!
- result: Lemma 7.12(2) (uniqueness), arbitrary working scheme
- step: the common objects `N_i` and the final common ambient
- excerpt: aec.tex 3056-3058 "For uniqueness, let M_i^0, M_i^1 be the two witnessing chains. Build common objects N_i and coherent arrows from M_i^0, M_i^1 into N_i, agreeing on A and identifying all marks already processed. ... At limits, coherent unions give the required arrows. The final common ambient identifies every mark."
- note: piece of `infra_713s_witness_unique`; general-scheme port of `infra_712u_common`
  (`infra_712u_common_of_parts`): the case `|δ| ≤ µ` (`infra_713s_wu_short`) and the case
  `|δ| > µ` (`infra_713s_wu_long`). REPAIR OF STUB DECOMPOSITION (split of the recursion stub);
  interpretation, not a repair of the English proof.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 7.12(2), the common object (arbitrary scheme).** Two witnessing chains of lists with
the same successive marginal types over `A` have a common level-`μ` object receiving both last
stages compatibly over `A` and identifying corresponding marks. -/
theorem infra_713s_wu_common {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L L' : TupleList W hμ X) [LinearOrder L.δ] [WellFoundedLT L.δ]
        [LinearOrder L'.δ] [WellFoundedLT L'.δ]
        (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
        (∀ i, Finite (L.indexAt i)) → #(Σ i, L.indexAt i) < μ →
        ∀ (C : General.TiedListWitnessingChain L) (C' : General.TiedListWitnessingChain L'),
        (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
        ∃ (N : W.Object μ hμ)
          (g : SystemArrow K S (W.asSystem hμ (C.stage ⊤)) (W.asSystem hμ N))
          (g' : SystemArrow K S (W.asSystem hμ (C'.stage ⊤)) (W.asSystem hμ N)),
          W.permitted (X := C.stage ⊤) (Y := N) g ∧ W.permitted (X := C'.stage ⊤) (Y := N) g' ∧
          SystemArrow.comp (C.into ⊤) g = SystemArrow.comp (C'.into ⊤) g' ∧
          ∀ (i : L.δ) (a : L.indexAt i),
            g.mapOcc (C.mark i ⊤ (WithTop.coe_lt_top i) a) =
              g'.mapOcc (C'.mark (e i) ⊤ (WithTop.coe_lt_top (e i)) (ei i a)) := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wu_short W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_713s_wu_long W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X L L' _ _ _ _ e ei hfin hsz C C' hone
  rcases le_or_gt #L.δ μ with hδ | hδ
  · exact H1 μ m1 hμ X L L' e ei hfin hsz hδ C C' hone
  · exact H2 μ m2 hμ X L L' e ei hfin hsz hδ C C' hone

end
end AEC
end

/-! ### From infra_713s_wf_succ -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11, successor stage: Proposition 7.5 on the all-dominated increment, then transitivity
- excerpt: aec.tex 3060 "Proposition 7.5, applied to the all-dominated increment M_{i+1}, makes x/M_{i+1} free from M_i. Transitivity makes it free from A."
- note: piece of `infra_713s_wf_claim`; general-scheme counterpart of `infra_711_successor_of_product`: `infra_713s_wf_sc_prod`, `general_proposition_7_5_scheme_product_free`, `infra_613s_trans`. Proved (Dec 8): port of `infra_711_successor_of_product` (the level form of 7.5(3) is `general_proposition_7_5_scheme_product_free`, whose mixed freeness is the tied one at equal levels). Not a repair.
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Lemma 7.11, successor stage (scheme).** -/
theorem infra_713s_wf_succ (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ] (C : General.TiedListPreChain L),
        C.AllDominatedIncrement →
        ∀ (i0 : L.δ) (j : WithTop L.δ), (i0 : WithTop L.δ) ⋖ j →
          C.FreeAt i0 → C.Claim (i0 : WithTop L.δ) → C.Claim j := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wf_sc_prod W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := general_proposition_7_5_scheme_product_free W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ hμT hμ X L _ _ _ C hinc i0 j hij hfr hCi x hfin hxν hprod
  let xj := x.restrict (C.step (le_top : j ≤ ⊤)) (C.step_arrow _)
  have hP := H1 μ hμT.1 hμ X L C hinc i0 j hij hfr hCi x hfin hxν hprod
  have hb : #(L.indexAt i0) < μ := by
    have := L.finite_each i0
    exact (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite μ hμ)
  have hx : #xj.idx < μ := by
    have : Finite xj.idx := hfin
    exact (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite μ hμ)
  have h75 := H2 μ hμT.2 hμ (C.step hij.le) (C.step_arrow _) (C.mark i0 j hij.lt) hb
    (hinc i0 j hij) xj hxν hx hP
  have IH := hCi x hfin hxν (C.prodBelow_mono hij.le hprod)
  have hXA : General.IsTiedFree (C.into (i0 : WithTop L.δ))
      ((xj.restrict (C.step hij.le) (C.step_arrow _)).restrict (C.into _) (C.into_arrow _))
      (xj.restrict (C.step hij.le) (C.step_arrow _)) (Equiv.refl _) := by
    refine infra_713s_tiedFree_transport ?_ rfl (C.into_arrow _) (C.into_arrow _) IH
    refine (infra_713s_restrict_restrict x _ _ _ _ _ _ ?_).symm
    apply SystemArrow.ext; intro v; exact C.step_comp _ _ v
  have htr := infra_613s_trans hW (C.into (i0 : WithTop L.δ)) (C.into_arrow _)
    (C.step hij.le) (C.step_arrow _) xj hXA h75
  refine infra_713s_tiedFree_transport rfl ?_ _ (C.into_arrow j) htr
  apply SystemArrow.ext; intro v; exact C.into_step _ v

end
end AEC
end

/-! ### From infra_713s_witness_unique -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.12, witnessed lists with the same singleton types have the same whole type
- excerpt: aec.tex 3075 "Lemma 7.12 supplies witnesses for any actual list with the specified finite products and identifies their whole types."
- note: piece of `infra_713s_unique`; general-scheme form of `general_lemma_7_12` (one-vertex).
- proof: aec.tex 3051 "Two lists supplied with witnessing chains have a unique whole amalgamation
  type over A, determined by the successive marginal types over A", 3058 "The final common
  ambient identifies every mark." The common object of `infra_713s_wu_common` identifies the two
  chains' marks; each chain's ambient `top` identifies its marks with its list; the three
  identifications compose at the level `μ` (Theorem 6.6 amalgamation, `infra_79s_amalgam_subclass`,
  aec.tex 2643 "At sufficiently closed levels, C has amalgamation"). Port of
  `lemma_7_12_of_marks` / `infra_712u_marks_of_common`. Interpretation, not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The whole list of marks of a witnessing chain, in its last stage, over `A` (any scheme). -/
def General.TiedListWitnessingChain.marksWhole {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {L : TupleList W hμ A} [LinearOrder L.δ]
    (C : General.TiedListWitnessingChain L) : GaloisTypeRep K S W hμ A where
  ν := μ
  hν := hμ
  host := C.stage ⊤
  incl := C.into ⊤
  incl_arrow := C.into_arrow ⊤
  idx := Σ i, L.indexAt i
  val := fun p => C.mark p.1 ⊤ (WithTop.coe_lt_top p.1) p.2

/-- **Lemma 7.12 (uniqueness, arbitrary scheme).** -/
theorem infra_713s_witness_unique {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L L' : TupleList W hμ X) [LinearOrder L.δ] [WellFoundedLT L.δ]
        [LinearOrder L'.δ] [WellFoundedLT L'.δ]
        (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
        (∀ i, Finite (L.indexAt i)) → #(Σ i, L.indexAt i) < μ →
        Nonempty (General.TiedListWitnessingChain L) →
        Nonempty (General.TiedListWitnessingChain L') →
        (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
        SameGaloisType L.whole L'.whole (Equiv.sigmaCongr e.toEquiv ei) (Equiv.refl _) := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wu_common W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_79s_amalgam_subclass W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ ⟨m1, m2⟩ hμ X L L' _ _ _ _ e ei hfin hsz ⟨C⟩ ⟨C'⟩ hone
  have hap := H2 μ m2 hμ
  obtain ⟨N, g, g', hg, hg', hA, hmk⟩ := H1 μ m1 hμ X L L' e ei hfin hsz C C' hone
  let σ := Equiv.sigmaCongr e.toEquiv ei
  -- the chain's ambient identifies the list with the marks (`C.top`)
  have hL : SameGaloisType L.whole C.marksWhole σ σ :=
    ⟨μ, hμ, C.top, C.listToTop, C.toTop, C.listToTop_arrow, C.toTop_arrow,
      fun v => (C.comm_A v).symm, fun p => (C.mark_spec (σ.symm p).1 (σ.symm p).2).symm⟩
  have hL' : SameGaloisType C'.marksWhole L'.whole (Equiv.refl _) (Equiv.refl _) :=
    ⟨μ, hμ, C'.top, C'.toTop, C'.listToTop, C'.toTop_arrow, C'.listToTop_arrow,
      C'.comm_A, fun p => C'.mark_spec p.1 p.2⟩
  -- the common object identifies the two chains' marks (aec.tex 3058)
  have hM : SameGaloisType C.marksWhole C'.marksWhole σ (Equiv.refl _) := by
    refine ⟨μ, hμ, N, g, g', hg, hg', fun v => ?_, fun p => ?_⟩
    · exact congrArg (fun f => SystemArrow.onVertex f v) hA
    · let Φ1 : (Σ i, L.indexAt i) → Occurrence K S (W.asSystem hμ N) :=
        fun q => g.mapOcc (C.mark q.1 ⊤ (WithTop.coe_lt_top q.1) q.2)
      let Φ2 : (Σ i, L'.indexAt i) → Occurrence K S (W.asSystem hμ N) :=
        fun q => g'.mapOcc (C'.mark q.1 ⊤ (WithTop.coe_lt_top q.1) q.2)
      obtain ⟨q, rfl⟩ := σ.surjective p
      show Φ1 (σ.symm (σ q)) = Φ2 (σ q)
      exact (congrArg Φ1 (σ.symm_apply_apply q)).trans (hmk q.1 q.2)
  have h12 := infra_79s_trans_at hW hap (p := L.whole) (r1 := C.marksWhole)
    (r2 := C'.marksWhole) rfl le_rfl le_rfl hL hM
  exact infra_79s_trans_at hW hap (p := L.whole) (r1 := C'.marksWhole) (r2 := L'.whole)
    rfl le_rfl le_rfl h12 hL'

end
end AEC
end

/-! ### From infra_713s_wf_claim -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11 on a pre-chain: the induction over the stages
- excerpt: aec.tex 3058 "Lemma 7.11. Suppose (M_i)_{i ≤ δ} is an all-dominated-increment chain over A for finite tuples (b_i)_{i < δ}. If a finite tuple x in an actual coupling has product over A with every finite selection of the accumulated b_i, then tp(x/M_δ) is free from A." ; 3060 "Induct on the stage."
- note: piece of `infra_713s_wt_free`; general-scheme counterpart of `claim_all` / `infra_711_at_level`, from `infra_713s_wf_first`, `infra_713s_wf_succ`, `infra_713s_wf_limit` by well-founded induction. Proved (Dec 8): port of `claim_all`. Not a repair.
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Lemma 7.11 (scheme, pre-chain form).** -/
theorem infra_713s_wf_claim (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ] (C : General.TiedListPreChain L),
        C.AllDominatedIncrement →
        ∀ j : WithTop L.δ, (∀ i : L.δ, (i : WithTop L.δ) < j → C.FreeAt i) → C.Claim j := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wf_limit W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_713s_wf_succ W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ hμT hμ X L _ _ _ C hC j
  induction j using WellFoundedLT.induction with
  | _ j IH =>
    intro hfree
    by_cases hmin : ∀ k, j ≤ k
    · exact infra_713s_wf_first C j hmin
    · by_cases hs : ∃ i, i ⋖ j
      · obtain ⟨i, hi⟩ := hs
        induction i using WithTop.recTopCoe with
        | top => exact absurd hi.lt not_top_lt
        | coe i0 =>
          exact H2 μ hμT.2 hμ X L C hC i0 j hi (hfree i0 hi.lt)
            (IH _ hi.lt (fun k hk => hfree k (hk.trans hi.lt)))
      · obtain ⟨k, hk⟩ := not_forall.1 hmin
        exact H1 μ hμT.1 hμ X L C j (fun i hi => hs ⟨i, hi⟩) ⟨k, not_le.1 hk⟩
          (fun i hi => IH i hi (fun k hk => hfree k (hk.trans hi)))

end
end AEC
end

/-! ### From infra_713s_wf_step -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: one freeness step: if the marks below i are free, so is b_i
- excerpt: aec.tex 3062 "At stage i, finite domination makes the actual b_i free over M_i from A: its products with finite selections of previous marks are still the original ones, since arrows preserve types."
- note: piece of `infra_713s_wt_free`; general-scheme counterpart of `infra_712_free_step_of_products`: Lemma 7.11 (`infra_713s_wf_claim`) at stage `i` with `x = bᵢ` (`markTuple`), products by `infra_713s_wf_products`. Proved (Dec 8). Not a repair.
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **7.12(1) one freeness step (scheme).** -/
theorem infra_713s_wf_step (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L →
        ∀ C : General.TiedListPreChain L, C.AllDominatedIncrement →
          ∀ i : L.δ, (∀ k, k < i → C.FreeAt k) → C.FreeAt i := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wf_claim W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_713s_wf_products W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ hμT hμ X L _ _ _ hPI C hC i hfree
  have hfin : Finite (L.indexAt i) := L.finite_each i
  exact H1 μ hμT.1 hμ X L C hC (i : WithTop L.δ)
    (fun k hk => hfree k (WithTop.coe_lt_coe.1 hk)) (C.markTuple i) hfin rfl
    (H2 μ hμT.2 hμ X L hPI C i)

end
end AEC
end

/-! ### From infra_713s_wt_free -/
section
/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: freeness of the marks: in an all-dominated pre-chain of a product-independent list each mark is free over its stage from A
- excerpt: aec.tex 3062 "At stage i, finite domination makes the actual b_i free over M_i from A: its products with finite selections of previous marks are still the original ones, since arrows preserve types."
- note: piece of `infra_713s_witness` (Lemma 7.12(1), arbitrary scheme); general-scheme counterpart of `infra_712_free_marks_statement` (Lemma 7.11 for the truncated chain, with the products from product independence). Assembled (Dec 8) by well-founded induction over `L.δ` from `infra_713s_wf_step` (Lemma 7.11 on the pre-chain `infra_713s_wf_claim` with `x = bᵢ`, products `infra_713s_wf_products`).
-/


namespace AEC
noncomputable section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **7.12(1) freeness of the marks (scheme).** -/
theorem infra_713s_wt_free (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        ∀ C : General.TiedListPreChain L, C.AllDominatedIncrement → ∀ i, C.FreeAt i := by
  obtain ⟨T1, h1, H1⟩ := infra_713s_wf_step W hW T5 hT5
  refine ⟨T1, h1, ?_⟩
  intro μ hμT hμ X L _ _ _ hPI hsz C hC i
  induction i using WellFoundedLT.induction with
  | _ i ih => exact H1 μ hμT hμ X L hPI C hC i ih

end
end AEC
end
