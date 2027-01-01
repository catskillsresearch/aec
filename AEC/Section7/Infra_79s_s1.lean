module

public import AEC.Section7.GeneralPackage
public import AEC.Section6.Infra_610s_b_b
public import AEC.Section7.Infra_79s_s0_b
public import AEC.Section7.infra_73s_uniform_fragment
public import AEC.Section7.ClosureLevelT
public import AEC.Section7.Infra_72
public import AEC.Section6.infra_69s_exists_seq
public import AEC.Section6.ProductTiedScheme
public import AEC.Section7.TiedDescent
public import AEC.Section7.Infra_79s_s0_a

@[expose] public section
/-! ### From infra_79s_lift_free -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: a bounded type over A is realized at the larger level, tied free over A (Theorem 6.10, mixed levels)
- excerpt: aec.tex 3010 "Choose a much larger eligible λ > ν and lift the type to a level-λ base by a presentation arrow."
- note: piece of `infra_79s_lift` and of `infra_79s_m76_free_lift` (aec.tex 2920 "Lift q_{A'} freely to B."); single-model source `infra_78_tied_free_lift_mixed`. Interpretation, not a repair: `qA` is hosted at the level of `A` (`qA.ν = ν`; aec.tex 2802 "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated"; 3008 "p = tp(b/X)"). Interpretation, not a repair: `qA` is hosted at the level of `A` (`qA.ν = ν`; aec.tex 2802 "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated"; 3008 "p = tp(b/X)").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Tied-free lifts across levels: a type over `A` with fewer than `ν` coordinates is realized over `B` (along `f : A → B`) by a tied-free lift. -/
theorem infra_79s_lift_free {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        (qA : GaloisTypeRep K S W hν A), qA.ν = ν → #qA.idx < ν →
        ∃ (Y : W.Object l hl) (g : SystemArrow K S (W.asSystem hl B) (W.asSystem hl Y))
          (hg : W.permitted (X := B) (Y := Y) g) (bq : qA.idx → Occurrence K S (W.asSystem hl Y)),
          SameGaloisType qA ((asTuple g hg bq).restrict f hf) (Equiv.refl _) (Equiv.refl _) ∧
          General.IsTiedFreeMixed f qA (asTuple g hg bq) (Equiv.refl _) := by
  classical
  obtain ⟨T1, h1, H1⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_79s_id_testing W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro ν l ⟨n1, n2⟩ ⟨l1, l2⟩ hν hl hνl A B f hf qA hqν hlen
  -- Theorem 6.10 (aec.tex 2710): the tied free lift `qB` of `qA` along `f`, hosted at `l`.
  obtain ⟨qB, eB, hqB, hdiag, htied⟩ := H1 ν l n1 l1 hν hl hνl f hf qA hqν hlen
  obtain ⟨l', hl', host, incl, hincl, idx, val⟩ := qB
  dsimp only at hqB eB hdiag htied
  subst hqB
  refine ⟨host, incl, hincl, fun i => val (eB i), ?_, ?_⟩
  · -- "extending p": bounded diagrams over `A` agree, so Corollary 6.7 / Theorem 6.6
    -- (`infra_79s_id_testing`, aec.tex 2802) identify the restriction with `qA`.
    obtain ⟨τ0, hτ0, Htest⟩ := H2 ν l' n2 l2 hν hl' hνl (#qA.idx) hlen
    refine SameGaloisType.symm (Htest A ((asTuple incl hincl fun i => val (eB i)).restrict f hf)
      qA (Equiv.refl _) rfl hqν le_rfl (fun {β} Z0 hβ => ?_))
    have hd := W.diagram_symm _ _ _ _ (hdiag Z0 (hβ.trans_lt hτ0))
    exact hd
  · intro seq ι Z Z0 hlong hι hιν hmove
    exact htied seq Z Z0 hlong hι hιν hmove

end
end AEC
end

/-! ### From infra_79s_m76_fragment -/
section
/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: a bounded isolating fragment of q_B, of size below ν (Proposition 7.3)
- excerpt: aec.tex 2914 "By Proposition 7.3, choose a large-base isolating fragment W ⊆ B with |W| ≤ h(|u, c| + ℵ₀) < ν."
- note: piece of `infra_79s_mixed_76`; single-model source `infra_73_uniform_of_block`. Proved from
  `infra_73s_uniform_fragment` (Prop 7.3 at the large level l) with ν strictly closed under h
  (2804 "A source level is required to be strictly closed under those bound functions").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Prop 7.3 at the larger level: a relatively isolated `q_B` with fewer than `ν` coordinates has an isolating fragment of size below `ν`. -/
theorem infra_79s_m76_fragment {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {B : W.Object l hl} (qB : GaloisTypeRep K S W hl B) {uIdx cIdx : Type u}
        (eb : qB.idx ≃ uIdx ⊕ cIdx),
        qB.ν = l → #qB.idx < ν →
        IsRelativelyIsolated qB eb →
        ∃ (ιW : Type u) (Wf : ιW → Occurrence K S (W.asSystem hl B)),
          #ιW < ν ∧ IsIsolatingFragment qB eb Wf := by
  obtain ⟨h, T3, h3, H3⟩ := infra_73s_uniform_fragment W hW T5 hT5
  obtain ⟨Cl⟩ := general_levelClosure W hW T5 hT5
  have hS : EligibleSubclass T5 (testingClosed Cl h) := by
    refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed Cl hT5.2.2 h⟩
    obtain ⟨μ, hκ, hcl, h0, hgμ⟩ := general_closedTail_under Cl.P T5 hT5.2.1 hT5.2.2 h κ
    exact ⟨μ, hκ, hcl, h0, hgμ⟩
  refine ⟨T3 ∩ testingClosed Cl h, h3.inter hS, ?_⟩
  rintro ν l ⟨-, -, hν0, hνcl⟩ ⟨l3, -⟩ hν hl hνl B qB uIdx cIdx eb hq hidx hiso
  have hσ : #qB.idx + ℵ₀ < ν := add_lt_of_lt hν0.le hidx hν0
  obtain ⟨ι, Z, hι, hZ⟩ := H3 l l3 hl qB eb hq (hidx.trans_le hνl) hiso
  exact ⟨ι, Z, hι.trans_lt (hνcl _ le_add_self hσ), hZ⟩

end
end AEC
end

/-! ### From infra_79s_m76_marginal -/
section
/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: tied-free lifts of types with the same u-marginal have the same u-marginal
- excerpt: aec.tex 2920 "Lift q_{A'} freely to B. The marginal on u then agrees with the marginal of q_B."
- proof: as in the single-model proof: if the `u`-marginals of the lifts differed, Theorem 6.6 at `l` (`infra_72_differing_test`) gives a separating query `Y` from `B` of size `< ν`; an approximation sequence of `tp(Y/A)` inside `A` (`infra_79s_id_seq`), the majority evaluation `infra_79s_m76_majority` for both lifts and one index outside both exception sets (`infra_76_two_good`) reduce the two answers to the equal marginals downstairs (`infra_612s_dEq_of_sameGalois`).
- note: piece of `infra_79s_mixed_76`; single-model source `the marginal block of infra_78_tied_descent_mixed (infra_73_differing_test, infra_78_tied_majority_mixed)`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The `u`-marginals of two tied-free lifts along `f` agree when the `u`-marginals downstairs agree. -/
theorem infra_79s_m76_marginal {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        (qA qA' : GaloisTypeRep K S W hν A) (qB qB' : GaloisTypeRep K S W hl B)
        (e : qA.idx ≃ qB.idx) (e' : qA'.idx ≃ qB'.idx) {uIdx cIdx : Type u}
        (eA : qA.idx ≃ uIdx ⊕ cIdx) (eA' : qA'.idx ≃ uIdx ⊕ cIdx),
        qA.ν = ν → qA'.ν = ν → qB.ν = l → qB'.ν = l → #qA.idx < ν →
        SameGaloisType qA (qB.restrict f hf) e (Equiv.refl qB.idx) →
        SameGaloisType qA' (qB'.restrict f hf) e' (Equiv.refl qB'.idx) →
        General.IsTiedFreeMixed f qA qB e → General.IsTiedFreeMixed f qA' qB' e' →
        SameGaloisType (qA.marginal eA) (qA'.marginal eA') (Equiv.refl uIdx) (Equiv.refl uIdx) →
        SameGaloisType (qB.marginal (e.symm.trans eA)) (qB'.marginal (e'.symm.trans eA'))
          (Equiv.refl uIdx) (Equiv.refl uIdx) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T9, h9, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  obtain ⟨Ti, hi, Hid⟩ := infra_79s_id_seq W hW T5 hT5
  refine ⟨tail.T ∩ T9 ∩ Ti, (tail.subclass.inter h9).inter hi, ?_⟩
  rintro ν l ⟨⟨hνT, n9⟩, ni⟩ ⟨⟨hlT, l9⟩, li⟩ hν hl hνl A B f hf qA qA' qB qB' e e' uIdx cIdx
    eA eA' hAν hA'ν hBν hB'ν hlen hgal hgal' htied htied' hmarg
  by_contra hneq
  have hν0 : ℵ₀ < ν := (tail.mem hνT).2.1
  have hu : #uIdx < ν := by
    have hle : #uIdx ≤ #qA.idx := by
      rw [Cardinal.mk_congr eA, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact le_self_add
    exact hle.trans_lt hlen
  have hlen' : #qA'.idx < ν := (Cardinal.mk_congr (eA.trans eA'.symm)).symm.trans_lt hlen
  obtain ⟨β, Y, hβ, hnot⟩ := infra_72_differing_test hW tail hlT
    (qB.marginal (e.symm.trans eA)) (qB'.marginal (e'.symm.trans eA'))
    (Equiv.refl uIdx) (Equiv.refl uIdx) hBν hB'ν (hu.trans_le hνl) hneq
  apply hnot
  have hβν : #β < ν := hβ.trans_lt ((tail.mem hνT).2.2 _ (le_max_right _ _) (max_lt hu hν0))
  obtain ⟨s1, hs1, hl1, -⟩ := Hseq ν n9 hν qA hAν hlen _ hβν
  obtain ⟨s2, hs2, hl2, -⟩ := Hseq ν n9 hν qA' hA'ν hlen' _ hβν
  let c1 := #(s1.κIndex × qA.idx)
  let c2 := #(s2.κIndex × qA'.idx)
  have hτ0 : max (max c1 c2) ℵ₀ < ν :=
    max_lt (max_lt s1.concat_bounded s2.concat_bounded) hν0
  let Q : GaloisTypeRep K S W hl B := ⟨l, hl, B, SystemArrow.refl _,
    W.structural_iso B B (SystemArrow.refl _) (W.isStructIso_refl B), β, Y⟩
  obtain ⟨Sq, hSτ, hSl⟩ := Hid ν l ni li hν hl hνl f hf Q rfl hβν _ hτ0
  have hc1 : c1 ≤ Sq.τ := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hSτ
  have hc2 : c2 ≤ Sq.τ := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hSτ
  obtain ⟨E1, hE1, hg1⟩ := infra_79s_m76_majority hW hνl f hf qA qB e htied s1 hl1 Y hs1 hβν Sq hc1
  obtain ⟨E2, hE2, hg2⟩ := infra_79s_m76_majority hW hνl f hf qA' qB' e' htied' s2 hl2 Y hs2 hβν
    Sq hc2
  have hbd : ∀ c : Cardinal.{u}, c ≤ Sq.τ → c + ℵ₀ ≤ Sq.τ + ℵ₀ := fun c hc => add_le_add hc le_rfl
  obtain ⟨k, hk1, hk2⟩ := infra_76_two_good E1 E2 (c := Sq.τ + ℵ₀) le_add_self
    (hE1.trans (hbd _ hc1)) (hE2.trans (hbd _ hc2)) hSl
  have m1 := WorkingScheme.diagramEq_precomp (W := W) _ _ _ _
    (Sum.map (fun a => eA.symm (Sum.inl a)) id)
    (Sum.map_injective.mpr ⟨fun a b h => Sum.inl_injective (eA.symm.injective h),
      Function.injective_id⟩) (hg1 k hk1)
  have m2 := WorkingScheme.diagramEq_precomp (W := W) _ _ _ _
    (Sum.map (fun a => eA'.symm (Sum.inl a)) id)
    (Sum.map_injective.mpr ⟨fun a b h => Sum.inl_injective (eA'.symm.injective h),
      Function.injective_id⟩) (hg2 k hk2)
  have mA := infra_612s_dEq_of_sameGalois hmarg (Sq.family k) hu hβν
  have m1' : W.DiagramEq (X := qA.host) (Y := qB.host)
      (alignJoint (Equiv.refl uIdx) (typeJoint (p := qA.marginal eA) (Sq.family k)))
      (alignJoint (Equiv.refl uIdx) (typeJoint (p := qB.marginal (e.symm.trans eA)) Y)) := by
    convert m1 using 1 <;> funext t <;> rcases t with t | t <;> rfl
  have m2' : W.DiagramEq (X := qA'.host) (Y := qB'.host)
      (alignJoint (Equiv.refl uIdx) (typeJoint (p := qA'.marginal eA') (Sq.family k)))
      (alignJoint (Equiv.refl uIdx) (typeJoint (p := qB'.marginal (e'.symm.trans eA')) Y)) := by
    convert m2 using 1 <;> funext t <;> rcases t with t | t <;> rfl
  exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ m1')
    (W.diagram_trans _ _ _ _ _ _ mA m2')

end
end AEC
end

/-! ### From infra_79s_lift -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:526-528
- step: the lift of the marginal to a level-λ base, realized at level λ and tied-free over the
  image of X (Theorem 6.10, mixed levels); Definition 7.7 is a condition "at every sufficiently
  closed eligible level to which p is freely lifted", so the lift keeps it.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 7.9, the lift step (arbitrary scheme).** -/
theorem infra_79s_lift {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν < l →
      ∀ (X : W.Object ν hν) (p : GaloisTypeRep K S W hν X),
        (Finite p.idx ∨ (#p.idx < ν ∧ General.SatisfiesContinuityTied Cl p)) → p.ν = ν →
        ∃ (B Y : W.Object l hl)
          (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
          (hι : W.permitted (X := X) (Y := B) ι)
          (g : SystemArrow K S (W.asSystem hl B) (W.asSystem hl Y))
          (hg : W.permitted (X := B) (Y := Y) g)
          (bq : p.idx → Occurrence K S (W.asSystem hl Y)),
          SameGaloisType p ((asTuple g hg bq).restrict ι hι) (Equiv.refl _) (Equiv.refl _) ∧
          General.IsTiedFreeMixed ι ((asTuple g hg bq).restrict ι hι) (asTuple g hg bq)
            (Equiv.refl _) ∧
          (Finite p.idx ∨ General.SatisfiesContinuityTied Cl (asTuple g hg bq)) := by
  obtain ⟨T1, h1, H1⟩ := infra_79s_lift_base W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_79s_lift_free W hW T5 hT5
  obtain ⟨T3, h3, H3⟩ := infra_79s_tied_congr W hW T5 hT5
  obtain ⟨T4, h4, H4⟩ := infra_79s_lift_continuity W hW T5 hT5 Cl
  refine ⟨T1 ∩ T2 ∩ T3 ∩ T4, ((h1.inter h2).inter h3).inter h4, ?_⟩
  rintro ν l ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩ hν hl hνl X p hp hpν
  have hsmall : #p.idx < ν := by
    rcases hp with hfin | ⟨hlt, -⟩
    · exact (Cardinal.lt_aleph0_of_finite p.idx).trans_le (W.eligible_infinite ν hν)
    · exact hlt
  obtain ⟨B, ι, hι⟩ := H1 ν l n1 l1 hν hl hνl X
  obtain ⟨Y, g, hg, bq, hgal, htied⟩ := H2 ν l n2 l2 hν hl hνl.le ι hι p hpν hsmall
  refine ⟨B, Y, ι, hι, g, hg, bq, hgal, ?_, ?_⟩
  · exact H3 ν l n3 l3 hν hl hνl.le ι hι p (asTuple g hg bq) (Equiv.refl _) rfl hsmall
      hgal htied
  · rcases hp with hfin | ⟨-, hc⟩
    · exact Or.inl hfin
    · exact Or.inr (H4 ν l n4 l4 hν hl hνl ι hι g hg p bq hsmall hc hgal htied)

end
end AEC
end

/-! ### From infra_79s_m76_free_lift -/
section
/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: a bounded type over A has a tied-free lift to B
- excerpt: aec.tex 2920 "Lift q_{A'} freely to B."
- note: piece of `infra_79s_mixed_76`; proved from `infra_79s_lift_free`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Existence of tied-free lifts across levels: a type over `A` with fewer than `ν` coordinates has a tied-free lift along `f : A → B`. -/
theorem infra_79s_m76_free_lift {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        (qA : GaloisTypeRep K S W hν A),
        qA.ν = ν → #qA.idx < ν →
        ∃ (qB : GaloisTypeRep K S W hl B) (e : qA.idx ≃ qB.idx),
          qB.ν = l ∧ SameGaloisType qA (qB.restrict f hf) e (Equiv.refl qB.idx) ∧
          General.IsTiedFreeMixed f qA qB e := by
  obtain ⟨T, hT, H⟩ := infra_79s_lift_free W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro ν l hνT hlT hν hl hνl A B f hf qA hqA hlen
  obtain ⟨Y, g, hg, bq, hgal, htied⟩ := H ν l hνT hlT hν hl hνl f hf qA hqA hlen
  exact ⟨asTuple g hg bq, Equiv.refl _, rfl, hgal, htied⟩

end
end AEC
end

/-! ### From infra_79s_mixed_76 -/
section
/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:256-264
- step: Downward transfer gives isolation of tp(b, d/A') relative to b. (aec.tex 3024, proof of Theorem 7.9)
- note: proof (aec.tex 2910): "By Proposition 7.3, choose a large-base isolating fragment W ⊆ B
  with |W| ≤ h(|u, c| + ℵ₀) < ν." General-scheme, mixed-level version of
  `infra_78_tied_descent_mixed` (single-model). `general_lemma_7_6` is the same-level,
  pushed-fragment form.
- excerpt: If q_B is isolated relative to u, then q_A is isolated relative to u. Here ν is sufficiently closed for the uniform bounds at |u, c| + ℵ₀.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 7.6, mixed levels (arbitrary scheme).** For `A ≤ B` at sufficiently closed levels
`ν ≤ λ`, a bounded `q_A` over `A` and its tied-free lift `q_B` over `B`: if `q_B` is isolated
relative to `u`, so is `q_A`. -/
theorem infra_79s_mixed_76 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        (qA : GaloisTypeRep K S W hν A) (qB : GaloisTypeRep K S W hl B)
        (e : qA.idx ≃ qB.idx) {uIdx cIdx : Type u} (eA : qA.idx ≃ uIdx ⊕ cIdx),
        qA.ν = ν → qB.ν = l → #qA.idx < ν →
        SameGaloisType qA (qB.restrict f hf) e (Equiv.refl qB.idx) →
        General.IsTiedFreeMixed f qA qB e →
        IsRelativelyIsolated qB (e.symm.trans eA) →
        IsRelativelyIsolated qA eA := by
  obtain ⟨T1, h1, H1⟩ := infra_79s_m76_fragment W hW T5 hT5
  obtain ⟨T2, h2, H2⟩ := infra_79s_m76_free_lift W hW T5 hT5
  obtain ⟨T3, h3, H3⟩ := infra_79s_m76_marginal W hW T5 hT5
  obtain ⟨T4, h4, H4⟩ := infra_79s_m76_approx W hW T5 hT5
  obtain ⟨T6, h6, H6⟩ := infra_79s_m76_restrict W hW T5 hT5
  refine ⟨T1 ∩ T2 ∩ T3 ∩ T4 ∩ T6, (((h1.inter h2).inter h3).inter h4).inter h6, ?_⟩
  rintro ν l ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n6⟩ ⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l6⟩ hν hl hνl A B f hf qA qB e
    uIdx cIdx eA hAν hBν hlen hgal htied hiso
  have hlenB : #qB.idx < ν := (Cardinal.mk_congr e).symm.trans_lt hlen
  obtain ⟨ιW, Wf, hWν, hWf⟩ := H1 ν l n1 l1 hν hl hνl qB (e.symm.trans eA) hBν hlenB hiso
  obtain ⟨ιZ, Z, hZν, hZ⟩ := H4 ν l n4 l4 hν hl hνl f hf Wf hWν (#qA.idx) hlen
  refine ⟨ιZ, Z, hZν, ?_⟩
  intro qA' eA' hA'ν hmarg hdiag
  have hlen' : #qA'.idx < ν := (Cardinal.mk_congr (eA.trans eA'.symm)).symm.trans_lt hlen
  obtain ⟨qB', e', hB'ν, hgal', htied'⟩ := H2 ν l n2 l2 hν hl hνl f hf qA' hA'ν hlen'
  have hmB := H3 ν l n3 l3 hν hl hνl f hf qA qA' qB qB' e e' eA eA' hAν hA'ν hBν hB'ν hlen
    hgal hgal' htied htied' hmarg
  have hdB := hZ qA qA' qB qB' e e' eA eA' hAν hA'ν hBν hB'ν le_rfl hgal hgal' htied htied' hdiag
  have hBB := hWf.2 qB' (e'.symm.trans eA') hB'ν hmB hdB
  exact H6 ν l n6 l6 hν hl hνl f hf qA qA' qB qB' e e' eA eA' hAν hA'ν hBν hB'ν hlen
    hgal hgal' htied htied' hBB

end
end AEC
end

/-! ### From infra_79s_descent -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:556-573
- step: This argument applies separately to every bounded d ⊆ U'; it makes no assumption that d lies in one stage of the countable construction. Thus U' is all-dominated over A' + b.
- note: general-scheme version of `infra_79_descent` (single-model). Ingredients: Lemma 6.17
  (`general_lemma_6_17`, proved for arbitrary schemes) and the mixed-level Lemma 7.6
  (aec.tex 2802: "The second assertion also holds when A is at a smaller eligible level than B").
- excerpt: Downward transfer gives isolation of tp(b, d/A') relative to b. ... Thus U' is all-dominated over A' + b.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 7.9, descent (arbitrary scheme).** Level-`λ` pair `A ≤ U`, level-`ν` pair
`A' ≤ U'` (`ν ≤ λ` sufficiently closed) with a commuting square and `ν` approximate retractions
`r_j : U → A` that almost fix `A` and send `U'` into `A'`. If every `tp(bU, c/A)` with `|c| < ν`
is isolated relative to `bU` (the image of a bounded `b'` in `U'`), then `U'` is all-dominated
over `A' + b'`. -/
theorem infra_79s_descent {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ (A U : W.Object l hl) (A' U' : W.Object ν hν)
        (toA : SystemArrow K S (W.asSystem hν A') (W.asSystem hl A))
        (toU : SystemArrow K S (W.asSystem hν U') (W.asSystem hl U))
        (incl : SystemArrow K S (W.asSystem hl A) (W.asSystem hl U))
        (incl' : SystemArrow K S (W.asSystem hν A') (W.asSystem hν U'))
        (htoA : W.permitted (X := A') (Y := A) toA)
        (htoU : W.permitted (X := U') (Y := U) toU)
        (hincl : W.permitted (X := A) (Y := U) incl)
        (hincl' : W.permitted (X := A') (Y := U') incl'),
        (∀ v, (incl.onVertex v).comp (toA.onVertex v) =
          (toU.onVertex v).comp (incl'.onVertex v)) →
      ∀ {ιs : Type u} (r : ιs → SystemArrow K S (W.asSystem hl U) (W.asSystem hl A)),
        #ιs = ν → (∀ i, W.permitted (X := U) (Y := A) (r i)) →
        (∀ a : Occurrence K S (W.asSystem hl A),
          Finite {i : ιs // (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2}) →
        (∀ v i (x : ((W.asSystem hν U').obj v).carrier),
          ∃ y, toA.onVertex v y = (r i).onVertex v (toU.onVertex v x)) →
      ∀ {uIdx : Type u} (b' : uIdx → Occurrence K S (W.asSystem hν U'))
        (bU : uIdx → Occurrence K S (W.asSystem hl U)), #uIdx < ν →
        (∀ k, bU k = ⟨(b' k).1, toU.onVertex (b' k).1 (b' k).2⟩) →
        (∀ {J : Type u} (c : J → Occurrence K S (W.asSystem hl U)), #J < ν →
          IsRelativelyIsolated (uIdx := uIdx) (cIdx := J)
            (asTuple incl hincl (seqJoint bU c)) (Equiv.refl (uIdx ⊕ J))) →
        AllDominated incl' hincl' uIdx b' := by
  classical
  obtain ⟨C⟩ := general_levelClosure W hW T5 hT5
  obtain ⟨T6, h6, h76⟩ := infra_79s_mixed_76 W hW T5 hT5
  have hS : EligibleSubclass T5 (testingClosed C Order.succ) := by
    refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed C hT5.2.2 _⟩
    obtain ⟨μ, hκ, hcl, h0, hgμ⟩ := general_closedTail_under C.P T5 hT5.2.1 hT5.2.2 Order.succ κ
    exact ⟨μ, hκ, hcl, h0, hgμ⟩
  refine ⟨_, hS.inter h6, ?_⟩
  intro ν l hνT hlT hν hl hνl A U A' U' toA toU incl incl' htoA htoU hincl hincl' hsq ιs r
    hcard hr halmost himg uIdx b' bU hb hbU hiso cIdx c hc
  have hν0 : ℵ₀ ≤ ν := W.eligible_infinite ν hν
  let d : uIdx ⊕ cIdx → Occurrence K S (W.asSystem hν U') := seqJoint b' c
  have hd : #(uIdx ⊕ cIdx) < ν := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hν0 hb hc
  -- Lemma 6.17: the actual type of `d` over `A` is the tied free lift of its type over `A'`.
  have hT := general_lemma_6_17_at hW C hνT.1 A U A' U' toA toU incl incl' hνl htoA htoU
    hincl hincl' hsq r hcard hr halmost himg d hd
  have hGal : SameGaloisType (asTuple incl' hincl' d)
      ((asTuple incl hincl (fun j => ⟨(d j).1, toU.onVertex (d j).1 (d j).2⟩)).restrict
        toA htoA) (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨l, hl, U, toU, SystemArrow.refl _, htoU,
      W.structural_iso U U _ (W.isStructIso_refl U), ?_, ?_⟩
    · intro v
      simp only [SystemArrow.refl, GaloisTypeRep.restrict, SystemArrow.comp]
      exact (hsq v).symm
    · intro i
      rfl
  let c' : cIdx → Occurrence K S (W.asSystem hl U) :=
    fun j => ⟨(c j).1, toU.onVertex (c j).1 (c j).2⟩
  have hfun : (fun j => (⟨(d j).1, toU.onVertex (d j).1 (d j).2⟩ :
      Occurrence K S (W.asSystem hl U))) = seqJoint bU c' := by
    funext j
    rcases j with k | j
    · exact (hbU k).symm
    · rfl
  have hI := hiso c' hc
  rw [← hfun] at hI
  -- Downward transfer (mixed Lemma 7.6).
  exact h76 ν l hνT.2 hlT.2 hν hl hνl toA htoA (asTuple incl' hincl' d)
    (asTuple incl hincl _) (Equiv.refl _) (Equiv.refl _) rfl rfl hd hGal hT hI

end
end AEC
end
