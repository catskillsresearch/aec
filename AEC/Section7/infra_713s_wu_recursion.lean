module

public import AEC.Section7.infra_713s_wu_packed
public import AEC.Section7.ChainEngine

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

@[expose] public section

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
  sorry

end

section
universe u
open FirstOrder Cardinal
set_option linter.unusedVariables false

/-- **Lemma 7.12(2), the common object, any length (arbitrary scheme).** The recursion of
`infra_713s_wu_good` at the last stage `⊤`: "The final common ambient identifies every mark"
(aec.tex 3058). -/
theorem infra_713s_wu_recursion {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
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
