module

public import AEC.Section12.ResultsSupport
public import AEC.Section6.Results
public import AEC.Section12.LayoutTestingBound

@[expose] public section
/-! ### From infra_12_6_ab_close -/
section
/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:372-379
- step: support closure (Lemma 6.14) in J*: a bounded S ⊆ J \ V containing the old supports such that any ≤ χ positions of J \ V move into S over ≤ χ positions of S and over T*, with their side of V.
- excerpt: aec.tex 4756 "By Lemma 6.14, there is a bounded S ⊆ J \ V containing the supports of the fixed old entries and the point such that the following holds. Given a list Q of at most χ positions in J \ V and at most χ positions R in S, one can move Q to a list in S, preserving all order comparisons and equalities relative to R and T*, as well as its side of V."; 4758 "the witnesses can be chosen through χ⁺ stages inside a set of size at most 2^λ".
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis beyond the lemma's own data. The side of V is passed to Lemma 6.14 as a colour on J* (below V, in V, above V, outside J), which plays the role of the paper's convex hull of V in J*.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_6_ab_extend -/
section
/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:416-419
- step: the layout's testing bound extends equality on tests of size at most g(σ, 0) to every bounded test.
- excerpt: aec.tex 4766 "This proves equality on tests of size at most χ. Both tuples have placed comparisons over the original permitted layout, so its testing bound gives equality on every bounded test, as asserted."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis beyond the lemma's own data; CategoricalUnbounded K (aec.tex 519) is used for reindexing natural diagrams.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_6_ab_levels -/
section
/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:344-345
- step: the sufficiently closed levels: an eligible class of μ above ls K, categorical, closed under the diagram threshold t, under 2^λ (strong limit), and under the testing bound g.
- excerpt: aec.tex 4752 "a pointed K-presentation of cardinality µ at a sufficiently closed uniform level"; 4758 "Strong-limit closure keeps the resulting set S below µ"; 4760 "Saturation for bounded K-diagrams in E(S ∪ V)"; 519 "fix one AEC K categorical in unboundedly many cardinals".
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis beyond the lemma's own data; CategoricalUnbounded K is the paper's standing hypothesis (aec.tex 519).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_6_ab_pattern -/
section
/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:408-410
- step: moving query positions while keeping every comparison with the positions of a fixed tuple and among themselves gives the same natural diagram jointly with that tuple.
- excerpt: aec.tex 4762 "The pattern of (z*, q) likewise agrees with that of (z*, q'), because comparisons with T* were retained. Naturality ..."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis beyond the lemma's own data.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_6_ab_pattern (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) {I : Type u} [LinearOrder I] [Nonempty I] {α κ : Type u}
    (x : α → SupportTerm E.lab E.arity I) (r : κ → SupportTerm E.lab E.arity I)
    (pos' : ∀ k, Fin (E.arity (r k).label) → I) (hmono : ∀ k, StrictMono (pos' k))
    (hx : ∀ i a k b, ((x i).pos a < (r k).pos b ↔ (x i).pos a < pos' k b) ∧
      ((r k).pos b < (x i).pos a ↔ pos' k b < (x i).pos a))
    (hrr : ∀ k b l c, ((r k).pos b < (r l).pos c ↔ pos' k b < pos' l c))
    (σ : Cardinal.{u}) (hσ : #(α ⊕ κ) ≤ σ) :
    SameNaturalDiagram K E D σ hσ (Sum.elim x r)
      (Sum.elim x (fun k => (⟨(r k).label, pos' k, hmono k⟩ : SupportTerm E.lab E.arity I))) := by
  refine sameNaturalDiagram_of_pattern (K := K) (E := E) (D := D) _ _ ?_ ?_
  · rintro (i | k) <;> rfl
  · rintro (i | k) (j | l) a b ha hb ha' hb'
    · exact Iff.rfl
    · exact (hx i ⟨a, ha⟩ l ⟨b, hb⟩).1
    · exact (hx j ⟨b, hb⟩ k ⟨a, ha⟩).2
    · exact hrr k ⟨a, ha⟩ l ⟨b, hb⟩

end
end AEC
end

/-! ### From infra_12_6_ab_realize -/
section
/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:391-398
- step: realization inside a presentation of cardinality µ: z* is matched, jointly with a bounded list of terms on A, by a tuple of E(A), when E(A) and E(B) ⊇ E(A) both have the categoricity cardinality µ; entries equal to list terms are retained.
- excerpt: aec.tex 4760 "The subpresentation E(S ∪ V) is a strong submodel of E(J) and has cardinality µ. The complete list of elements generated by S is bounded ... Saturation for bounded K-diagrams in E(S ∪ V) therefore realizes the joint diagram of z* with this entire list, producing z. The diagram on that parameter list is the same in both presentations by naturalness. Equalities to its entries preserve the specified old assignments."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis beyond the lemma's own data. The saturation is read through the diagram-to-strong-map clause of Proposition 4.2 at the categoricity cardinality µ (StableDiagram.to_strong).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_6_ab_shrink -/
section
/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:360-361
- step: J together with the supports of z* has cardinality µ.
- excerpt: aec.tex 4756 "Shrink J* to J together with supports for z*, so its cardinality is still µ."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis beyond the lemma's own data.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_6_ab_side -/
section
/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:367-370
- step: a position outside the convex strip V lies on one side of all of V.
- excerpt: aec.tex 4756 "Since V is convex in J, this hull meets J in exactly V. Thus its old complement is still J \ V, and the side of this convex hull on the old complement is the side of the original strip."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis beyond the lemma's own data.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_6_ab_side {J : Type u} [LinearOrder J] {V : Set J} (hV : V.OrdConnected)
    {x : J} (hx : x ∉ V) : (∀ w ∈ V, x < w) ∨ (∀ w ∈ V, w < x) := by
  by_cases h₁ : ∀ w ∈ V, x < w
  · exact Or.inl h₁
  · refine Or.inr fun w₂ hw₂ => ?_
    obtain ⟨w₁, hw₁, hlt⟩ : ∃ w₁ ∈ V, ¬ x < w₁ := by simpa using h₁
    rcases lt_or_ge w₂ x with h | h
    · exact h
    · have h₁' : w₁ ≤ x := not_lt.mp hlt
      exact absurd (hV.out hw₁ hw₂ ⟨h₁', h⟩) hx

end
end AEC
end

/-! ### From infra_12_6_ab_terms_card -/
section
/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:392-393
- step: the support terms over an order X number at most max(#labels, #X, ℵ₀).
- excerpt: aec.tex 4760 "The complete list of elements generated by S is bounded, since the number of labels and |S| are below µ."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above` missed in the first split (needed to bound the list of all terms on S in the assembly); no hypothesis beyond the lemma's own data.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_6_ab_pattern_strip -/
section
/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:405-408
- step: for z with positions in S ∪ V, a query moved outside V keeping its comparisons with the positions of z in S and its side of V has the same natural diagram jointly with z.
- excerpt: aec.tex 4762 "The joint order pattern of the supports of (z, q) agrees with that of (z, q'): comparisons to T ∩ S are retained, and comparisons to T ∩ V are forced by the retained side of the convex strip."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_6_above`; no hypothesis beyond the lemma's own data.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_6_above -/
section
/-!
- result: Lemma 12.6 (Realization using an unoccupied strip)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:342-349
- step: Let E(J) be a pointed K-presentation of cardinality µ at a sufficiently closed uniform level.
- excerpt: Let E(J) be a pointed K-presentation of cardinality µ at a sufficiently closed uniform level. Let V ⊆ J be a convex substrip of cardinality µ. Let B ⊆ E(J) be a permitted parameter layout, with chosen representations of all its entries using positions in J \ V. Include the fixed point data among these represented parameters.
- note: INTERPRETATION (Dec 15): restated to the quoted text (aec.tex 4832): the parameters are a permitted layout B with chosen representations q0 in J minus V, entering through its testing bound (LayoutTestingBound, aec.tex 4750, 4756 "Choose a bounded test cardinal χ < µ at least the tuple length and the testing bound for this permitted layout", 4766 "its testing bound gives equality on every bounded test"); the level class may depend on that bound; the conclusion is over every bounded list from B at infinite bounds. The former form quantified over every list of terms avoiding V, which no testing bound covers when J minus V is not well-ordered. Pointedness of E(J) is not represented: the proof uses the point only as one more fixed parameter of B (4756 "S ... containing the supports of the fixed old entries and the point"), and in Theorem 12.2 the point data lie in the boundary layout.
- note: Split (Dec 15, REPAIR OF STUB DECOMPOSITION) into `infra_12_6_ab_levels` (sufficiently closed levels), `infra_12_6_ab_side`, `infra_12_6_ab_shrink` (4756 shrink J*), `infra_12_6_ab_close` (4756 Lemma 6.14), `infra_12_6_ab_pattern`, `infra_12_6_ab_pattern_strip` (4762 joint order patterns), `infra_12_6_ab_realize` (4760 realization in E(S ∪ V)), `infra_12_6_ab_extend` (4766 testing bound), `infra_12_6_ab_terms_card` (4760, added later: REPAIR OF STUB DECOMPOSITION); this theorem is the assembly. INTERPRETATION (Dec 15): `[CategoricalUnbounded K]` added to Lemma 12.6 and its chain (`infra_12_6_above`, `infra_12_6_remaining`, `infra_12_6_assemble`, `lemma_12_6`): it is the paper's standing hypothesis (aec.tex 519 "it suffices to fix one AEC K categorical in unboundedly many cardinals"), needed for the categoricity of the sufficiently closed level µ used by the saturation step (4760); the only caller (`infra_12_2_fw_realize`) already has it.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_6_above (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (E : OrderPresentation K)
    (D : StableDiagram K) :
    ∀ g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u}, ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ {J Jstar : Type u} [LinearOrder J] [LinearOrder Jstar]
        [Nonempty J] [Nonempty Jstar] (incl : J ↪o Jstar) (V : Set J),
        #J = μ → V.OrdConnected → #V = μ →
        ∀ {B : Type u} (q0 : B → SupportTerm E.lab E.arity J), (∀ b a, (q0 b).pos a ∉ V) →
        LayoutTestingBound K E D q0 μ g →
        ∀ {α : Type u} (σ : Cardinal.{u}), #α ≤ σ → σ < μ →
        ∀ (zStar : α → SupportTerm E.lab E.arity Jstar) (old : Set α),
          (∀ i ∈ old, ∃ t : SupportTerm E.lab E.arity J, (∀ a, t.pos a ∉ V) ∧
            zStar i = SupportTerm.along incl t) →
          ∃ z : α → SupportTerm E.lab E.arity J,
            (∀ i ∈ old, zStar i = SupportTerm.along incl (z i)) ∧
            ∀ {ι : Type u} (q : ι → B) (κ : Cardinal.{u}) (hq : #(α ⊕ ι) ≤ κ), aleph0 ≤ κ → κ < μ →
                SameNaturalDiagram K E D κ hq
                  (Sum.elim z (fun k => q0 (q k)))
                  (Sum.elim zStar (fun k => SupportTerm.along incl (q0 (q k)))) := by
  have infra_12_6_ab_close {J Jstar : Type u} [LinearOrder J] [LinearOrder Jstar]
      (incl : J ↪o Jstar) {V : Set J} (hV : V.OrdConnected) (χ lam : Cardinal.{u})
      (hχ : aleph0 ≤ χ) (hlam : χ ≤ lam) {τ : Type u} (Tstar : τ → Jstar) (hτ : #τ ≤ lam)
      (S0 : Set J) (hS0 : #S0 ≤ lam) (hS0V : ∀ x ∈ S0, x ∉ V) :
      ∃ S : Set J, S0 ⊆ S ∧ (∀ x ∈ S, x ∉ V) ∧ #S ≤ (2 : Cardinal.{u}) ^ lam ∧
        ∀ {ι : Type u} (_hι : #ι ≤ χ) (p : ι → J), (∀ i, p i ∈ S) →
          ∀ {ρ : Type u} (_hρ : #ρ ≤ χ) (q : ρ → J), (∀ i, q i ∉ V) →
            ∃ q' : ρ → J, (∀ i, q' i ∈ S) ∧
              SameOrderDiagram (Sum.elim (Sum.elim (fun i => incl (p i)) Tstar) (fun i => incl (q i)))
                (Sum.elim (Sum.elim (fun i => incl (p i)) Tstar) (fun i => incl (q' i))) ∧
              ∀ i, ((∀ w ∈ V, q i < w) ↔ (∀ w ∈ V, q' i < w)) := by
    classical
    let c : Jstar → ℕ := fun y =>
      if ∃ x ∈ V, incl x = y then 1 else
      if ∃ x, x ∉ V ∧ (∀ w ∈ V, x < w) ∧ incl x = y then 0 else
      if ∃ x, incl x = y then 2 else 3
    have hcV : ∀ x ∈ V, c (incl x) = 1 := fun x hx => by
      simp only [c]; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨x, hx, rfl⟩)]
    have hc0 : ∀ x, x ∉ V → (∀ w ∈ V, x < w) → c (incl x) = 0 := fun x hx hw => by
      have h1 : ¬ ∃ x' ∈ V, incl x' = incl x := fun ⟨x', hx', he⟩ => hx (incl.injective he ▸ hx')
      simp only [c]
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true ⟨x, hx, hw, rfl⟩)]
    have hc2 : ∀ x, x ∉ V → ¬ (∀ w ∈ V, x < w) → c (incl x) = 2 := fun x hx hw => by
      have h1 : ¬ ∃ x' ∈ V, incl x' = incl x := fun ⟨x', hx', he⟩ => hx (incl.injective he ▸ hx')
      have h2 : ¬ ∃ x', x' ∉ V ∧ (∀ w ∈ V, x' < w) ∧ incl x' = incl x :=
        fun ⟨x', _, hw', he⟩ => hw (incl.injective he ▸ hw')
      simp only [c]
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨x, rfl⟩)]
    have hc3 : ∀ y, y ∉ Set.range incl → c y = 3 := fun y hy => by
      have h1 : ¬ ∃ x' ∈ V, incl x' = y := fun ⟨x', _, he⟩ => hy ⟨x', he⟩
      have h2 : ¬ ∃ x', x' ∉ V ∧ (∀ w ∈ V, x' < w) ∧ incl x' = y := fun ⟨x', _, _, he⟩ => hy ⟨x', he⟩
      have h3 : ¬ ∃ x', incl x' = y := fun ⟨x', he⟩ => hy ⟨x', he⟩
      simp only [c]
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false h3)]
    have hcout : ∀ x, x ∉ V → c (incl x) = 0 ∨ c (incl x) = 2 := fun x hx => by
      by_cases hw : ∀ w ∈ V, x < w
      · exact Or.inl (hc0 x hx hw)
      · exact Or.inr (hc2 x hx hw)
    have hS0' : #↥(incl '' S0) ≤ lam := Cardinal.mk_image_le.trans hS0
    obtain ⟨Sst, hS0sub, hTsub, hSc, hmove⟩ := lemma_6_14 c χ lam hχ hlam Tstar hτ (incl '' S0) hS0'
    refine ⟨{x | incl x ∈ Sst ∧ x ∉ V}, fun x hx => ⟨hS0sub ⟨x, hx, rfl⟩, hS0V x hx⟩,
      fun x hx => hx.2, ?_, ?_⟩
    · refine le_trans ?_ hSc
      refine Cardinal.mk_le_of_injective (f := fun x : {x | incl x ∈ Sst ∧ x ∉ V} =>
        (⟨incl x.1, x.2.1⟩ : Sst)) ?_
      intro a b hab
      exact Subtype.ext (incl.injective (congrArg Subtype.val hab))
    · intro ι hι p hp ρ hρ q hq
      obtain ⟨q'', hq''S, hsame, hcolq⟩ := hmove hι (fun i => incl (p i)) (fun i => (hp i).1) hρ
        (fun i => incl (q i))
      have hrange : ∀ i, q'' i ∈ Set.range incl := fun i => by
        by_contra h
        have h1 := hcolq i
        rw [hc3 _ h] at h1
        rcases hcout _ (hq i) with h2 | h2 <;> omega
      choose x hx using hrange
      have hcx : ∀ i, c (incl (q i)) = c (incl (x i)) := fun i => by rw [hx i]; exact hcolq i
      have hxV : ∀ i, x i ∉ V := fun i hxi => by
        have h1 := hcx i
        rw [hcV _ hxi] at h1
        rcases hcout _ (hq i) with h2 | h2 <;> omega
      refine ⟨x, fun i => ⟨(hx i).symm ▸ hq''S i, hxV i⟩, ?_, fun i => ?_⟩
      · have : (fun i => incl (x i)) = q'' := funext hx
        rw [this]
        exact hsame
      · have h1 := hcx i
        constructor
        · intro h
          by_contra h'
          rw [hc0 _ (hq i) h, hc2 _ (hxV i) h'] at h1
          omega
        · intro h
          by_contra h'
          rw [hc2 _ (hq i) h', hc0 _ (hxV i) h] at h1
          omega
  have infra_12_6_ab_extend (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
      (E : OrderPresentation K) (D : StableDiagram K) {J : Type u} [LinearOrder J] [Nonempty J]
      {B : Type u} (q0 : B → SupportTerm E.lab E.arity J) {μ : Cardinal.{u}}
      {g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u}} (hg : LayoutTestingBound K E D q0 μ g)
      {Istar : Type u} [LinearOrder Istar] [Nonempty Istar] (incl : J ↪o Istar)
      {α : Type u} (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) (hα : #α ≤ σ) (hσμ : σ < μ)
      (t s : α → SupportTerm E.lab E.arity Istar)
      (hsmall : ∀ {ι : Type u} (q : ι → B), #ι ≤ g σ 0 → ∀ (h : #(α ⊕ ι) ≤ σ + g σ 0),
        SameNaturalDiagram K E D (σ + g σ 0) h
          (Sum.elim t (fun k => SupportTerm.along incl (q0 (q k))))
          (Sum.elim s (fun k => SupportTerm.along incl (q0 (q k))))) :
      ∀ {ι : Type u} (q : ι → B) (κ : Cardinal.{u}) (h : #(α ⊕ ι) ≤ κ), aleph0 ≤ κ → κ < μ →
        SameNaturalDiagram K E D κ h
          (Sum.elim t (fun k => SupportTerm.along incl (q0 (q k))))
          (Sum.elim s (fun k => SupportTerm.along incl (q0 (q k)))) := by
    intro ι q κ h hκ hκμ
    have key : ∀ {γ : Type u} {κ1 κ2 : Cardinal.{u}} (_e : κ1 = κ2) (h1 : #γ ≤ κ1) (h2 : #γ ≤ κ2)
        {X Y : γ → SupportTerm E.lab E.arity Istar},
        SameNaturalDiagram K E D κ1 h1 X Y → SameNaturalDiagram K E D κ2 h2 X Y := by
      rintro γ _ _ rfl h1 h2 X Y hh
      exact hh
    let c : PEmpty.{u+1} → SupportTerm E.lab E.arity J := PEmpty.elim
    have eqv : ∀ (ι : Type u), #((α ⊕ PEmpty.{u+1}) ⊕ ι) = #(α ⊕ ι) := fun ι =>
      Cardinal.mk_congr (Equiv.sumCongr (Equiv.sumEmpty α PEmpty) (Equiv.refl ι))
    have h0 : (0 : Cardinal.{u}) < μ := lt_of_le_of_lt bot_le hσμ
    have hadd : σ + 0 + g σ 0 = σ + g σ 0 := by rw [add_zero]
    have hfin := hg incl σ 0 hσ hα (by simp) hσμ h0 t s c ?_ q κ ((eqv ι).le.trans h) hκ hκμ
    · have h3 := SameNaturalDiagram.comp hκ hfin h (Sum.map Sum.inl id)
      convert h3 using 2 <;> (rename_i x; rcases x with x | x <;> rfl)
    · intro ι' q' hq' h'
      have h2 : #(α ⊕ ι') ≤ σ + g σ 0 := (eqv ι').symm.le.trans (h'.trans_eq hadd)
      have h4 := hsmall q' hq' h2
      have h5 := SameNaturalDiagram.comp (hσ.trans le_self_add) h4 (h'.trans_eq hadd)
        (Sum.elim (Sum.elim Sum.inl PEmpty.elim) Sum.inr)
      refine key hadd.symm (h'.trans_eq hadd) h' ?_
      convert h5 using 2 <;> (rename_i x; rcases x with (x | x) | x <;> first | rfl | exact x.elim)
  have infra_12_6_ab_levels (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
      (D : StableDiagram K) (g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u}) :
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
        ls K < μ ∧ aleph0 < μ ∧ Categorical K μ ∧ (∀ σ, σ < μ → D.t σ < μ) ∧
        (∀ l, l < μ → (2 : Cardinal.{u}) ^ l < μ) ∧ (∀ σ τ, σ < μ → τ < μ → g σ τ < μ) := by
    classical
    haveI : ArbitrarilyLarge K := arbitrarilyLarge_of_categoricalUnbounded K
    let bb : Cardinal.{u} := max (ls K) aleph0
    let G : Cardinal.{u} → Cardinal.{u} := fun c => ⨆ p : Set.Iic c × Set.Iic c, g p.1.1 p.2.1
    have hG : ∀ {c σ τ : Cardinal.{u}}, σ ≤ c → τ ≤ c → g σ τ ≤ G c := fun {c σ τ} hσ hτ =>
      le_ciSup (f := fun p : Set.Iic c × Set.Iic c => g p.1.1 p.2.1) bddAbove_of_small (⟨σ, hσ⟩, ⟨τ, hτ⟩)
    let P : Cardinal.{u} → Prop := fun μ => ls K < μ ∧ aleph0 < μ ∧ (∀ σ, σ < μ → D.t σ < μ) ∧
        (∀ l, l < μ → (2 : Cardinal.{u}) ^ l < μ) ∧ (∀ σ τ, σ < μ → τ < μ → g σ τ < μ)
    have h0 : EligibleSubclass Set.univ {μ | P μ} := by
      refine ⟨Set.subset_univ _, fun κ => ?_, ⟨fun f hf hmono => ?_⟩⟩
      · let s : ℕ → Cardinal.{u} := fun k =>
          Nat.rec (Order.succ (max κ bb))
            (fun _ c => Order.succ (max (max c (D.t c)) (max (2 ^ c) (G c)))) k
        have hs : ∀ k, s (k + 1) =
            Order.succ (max (max (s k) (D.t (s k))) (max (2 ^ (s k)) (G (s k)))) := fun k => rfl
        have hsmono : Monotone s := monotone_nat_of_le_succ fun k => by
          rw [hs]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
        have hle : ∀ k, s k ≤ ⨆ k, s k := fun k => le_ciSup (f := s) bddAbove_of_small k
        have hex : ∀ c, c < ⨆ k, s k → ∃ k, c < s k := fun c hc =>
          (lt_ciSup_iff bddAbove_of_small).1 hc
        have h0' : bb < ⨆ k, s k :=
          ((le_max_right κ bb).trans_lt (Order.lt_succ _)).trans_le (hle 0)
        refine ⟨⨆ k, s k, ((le_max_left κ bb).trans (Order.le_succ _)).trans (hle 0), ?_⟩
        refine ⟨(le_max_left _ _).trans_lt h0', (le_max_right _ _).trans_lt h0', fun c hc => ?_,
          fun c hc => ?_, fun σ τ hσ hτ => ?_⟩
        · obtain ⟨k, hk⟩ := hex c hc
          calc D.t c ≤ D.t (s k) := D.mono _ _ hk.le
            _ < s (k + 1) := by
              rw [hs]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _)
            _ ≤ _ := hle (k + 1)
        · obtain ⟨k, hk⟩ := hex c hc
          calc (2 : Cardinal.{u}) ^ c ≤ 2 ^ (s k) := Cardinal.power_le_power_left two_ne_zero hk.le
            _ < s (k + 1) := by
              rw [hs]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ _)
            _ ≤ _ := hle (k + 1)
        · obtain ⟨k1, hk1⟩ := hex σ hσ
          obtain ⟨k2, hk2⟩ := hex τ hτ
          have h1 : σ ≤ s (max k1 k2) := hk1.le.trans (hsmono (le_max_left _ _))
          have h2 : τ ≤ s (max k1 k2) := hk2.le.trans (hsmono (le_max_right _ _))
          calc g σ τ ≤ G (s (max k1 k2)) := hG h1 h2
            _ < s (max k1 k2 + 1) := by
              rw [hs]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ _)
            _ ≤ _ := hle (max k1 k2 + 1)
      · have hle : ∀ k, f k ≤ sSup (Set.range f) := fun k =>
          le_csSup bddAbove_of_small (Set.mem_range_self k)
        have hex : ∀ c, c < sSup (Set.range f) → ∃ k, c < f k := fun c hc => by
          obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (lt_csSup_iff bddAbove_of_small (Set.range_nonempty f)).1 hc
          exact ⟨k, hk⟩
        have hm : Monotone f := hmono.monotone
        have hf' : ∀ k, P (f k) := hf
        refine ⟨(hf' 0).1.trans_le (hle 0), (hf' 0).2.1.trans_le (hle 0), fun c hc => ?_,
          fun c hc => ?_, fun σ τ hσ hτ => ?_⟩
        · obtain ⟨k, hk⟩ := hex c hc
          exact ((hf' k).2.2.1 c hk).trans_le (hle k)
        · obtain ⟨k, hk⟩ := hex c hc
          exact ((hf' k).2.2.2.1 c hk).trans_le (hle k)
        · obtain ⟨k1, hk1⟩ := hex σ hσ
          obtain ⟨k2, hk2⟩ := hex τ hτ
          exact ((hf' (max k1 k2)).2.2.2.2 σ τ (hk1.trans_le (hm (le_max_left _ _)))
            (hk2.trans_le (hm (le_max_right _ _)))).trans_le (hle _)
    refine ⟨_, h0.countableCofinality, fun μ hμ => ?_⟩
    obtain ⟨⟨hls, hal, ht, h2, hg⟩, hcof⟩ := hμ
    exact ⟨hls, hal, (prop43_hull_back_and_forth K D μ hls hcof fun σ _ hσ => ht σ hσ).1, ht, h2, hg⟩
  have infra_12_6_ab_realize (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
      (D : StableDiagram K) {A B : Type u} [LinearOrder A] [LinearOrder B] [Nonempty A] [Nonempty B]
      (e : A ↪o B) {μ : Cardinal.{u}} (hcat : Categorical K μ)
      (hA : Model.card (E.obj A) = μ) (hB : Model.card (E.obj B) = μ)
      {α γ : Type u} (w : γ → SupportTerm E.lab E.arity A) (zStar : α → SupportTerm E.lab E.arity B)
      (κ : Cardinal.{u}) (hκ : #(α ⊕ γ) ≤ κ) (hκinf : aleph0 ≤ κ) (ht : D.t κ ≤ μ) :
      ∃ z : α → SupportTerm E.lab E.arity A,
        (∀ i j, zStar i = SupportTerm.along e (w j) → z i = w j) ∧
        SameNaturalDiagram K E D κ hκ (Sum.elim z w)
          (Sum.elim zStar (fun j => SupportTerm.along e (w j))) := by
    classical
    have hMA : K.Mem (E.obj A) := orderPresentation_obj_mem E A
    have hMB : K.Mem (E.obj B) := orderPresentation_obj_mem E B
    have hcA : D.t κ ≤ Model.card (E.obj A) := hA ▸ ht
    have hcB : D.t κ ≤ Model.card (E.obj B) := hB ▸ ht
    have hγ : #γ ≤ κ := (Cardinal.mk_le_of_injective Sum.inr_injective).trans hκ
    have h1 : D.same hγ hMA hMB hcA hcB (fun j => E.realize (w j))
        (fun j => E.realize (SupportTerm.along e (w j))) :=
      D.of_strong hγ hMA hMB hcA hcB _ _ (E.map e) hκinf (E.map_strong e)
        (fun j => E.realize_along e (w j))
    have h2 := D.symm hγ hMA hMB hcA hcB _ _ h1
    obtain ⟨F, hF, hFx⟩ := D.to_strong hγ hMB hMA _ _ hκinf (hB ▸ hcat) (hB.trans hA.symm) hcB hcA h2
    have hinj : ∀ t s : SupportTerm E.lab E.arity A,
        SupportTerm.along e t = SupportTerm.along e s → t = s := by
      rintro ⟨l1, p1, m1⟩ ⟨l2, p2, m2⟩ h
      simp only [SupportTerm.along, SupportTerm.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      have : p1 = p2 := funext fun a => e.injective (congrFun (eq_of_heq h2) a)
      subst this
      rfl
    let z : α → SupportTerm E.lab E.arity A := fun i =>
      if h : ∃ j, zStar i = SupportTerm.along e (w j) then w (Classical.choose h)
      else Classical.choose (E.realize_surjective (F (E.realize (zStar i))))
    have hz : ∀ i, E.realize (z i) = F (E.realize (zStar i)) := fun i => by
      simp only [z]
      split
      · rename_i h
        have hs := Classical.choose_spec h
        calc E.realize (w (Classical.choose h))
            = F (E.realize (SupportTerm.along e (w (Classical.choose h)))) := (hFx _).symm
          _ = F (E.realize (zStar i)) := by rw [← hs]
      · exact Classical.choose_spec (E.realize_surjective (F (E.realize (zStar i))))
    have hret : ∀ i j, zStar i = SupportTerm.along e (w j) → z i = w j := fun i j hij => by
      simp only [z]
      split
      · rename_i h
        exact hinj _ _ ((Classical.choose_spec h).symm.trans hij)
      · rename_i h
        exact absurd ⟨j, hij⟩ h
    refine ⟨z, hret, ?_⟩
    have h3 : D.same hκ hMB hMA hcB hcA
        (fun x => E.realize (Sum.elim zStar (fun j => SupportTerm.along e (w j)) x))
        (fun x => E.realize (Sum.elim z w x)) := by
      refine D.of_strong hκ hMB hMA hcB hcA _ _ F hκinf hF ?_
      rintro (i | j)
      · exact (hz i).symm
      · exact hFx j
    exact sameNaturalDiagram_of_same_realize (K := K) (E := E) (D := D) hκinf
      (OrderIso.refl A).toOrderEmbedding e _ _ hcA hcB hMA hMB
      (D.symm hκ hMB hMA hcB hcA _ _ h3)
  have infra_12_6_ab_shrink {lab : Type u} {arity : lab → ℕ} {J Jstar : Type u} [LinearOrder J]
      [LinearOrder Jstar] (incl : J ↪o Jstar) {α : Type u} (zStar : α → SupportTerm lab arity Jstar)
      {μ : Cardinal.{u}} (hJ : #J = μ) (hμ : aleph0 ≤ μ) (hα : #α ≤ μ) :
      #↥(Set.range incl ∪ tupleSupport zStar) = μ := by
    classical
    apply le_antisymm
    · have h1 : #↥(Set.range incl) ≤ μ := hJ ▸ Cardinal.mk_range_le
      have hfin : ∀ a, #↥(termSupport (zStar a)) ≤ aleph0 := fun a => by
        unfold termSupport
        exact (Set.finite_range _).lt_aleph0.le
      have h2 : #↥(tupleSupport zStar) ≤ μ := by
        unfold tupleSupport
        refine (Cardinal.mk_iUnion_le _).trans ?_
        have h3 : (⨆ a, #↥(termSupport (zStar a))) ≤ aleph0 := ciSup_le' hfin
        calc #α * ⨆ a, #↥(termSupport (zStar a)) ≤ μ * aleph0 := mul_le_mul' hα h3
          _ = μ := Cardinal.mul_eq_left hμ hμ Cardinal.aleph0_pos.ne'
      calc #↥(Set.range incl ∪ tupleSupport zStar) ≤ #↥(Set.range incl) + #↥(tupleSupport zStar) :=
            Cardinal.mk_union_le _ _
        _ ≤ μ + μ := add_le_add h1 h2
        _ = μ := Cardinal.add_eq_self hμ
    · calc μ = #↥(Set.range incl) := by rw [Cardinal.mk_range_eq _ incl.injective, hJ]
        _ ≤ _ := Cardinal.mk_le_mk_of_subset Set.subset_union_left
  have infra_12_6_ab_terms_card {lab : Type u} {arity : lab → ℕ} {X : Type u} [LinearOrder X] :
      #(SupportTerm lab arity X) ≤ max (max #lab #X) aleph0 := by
    classical
    let f : SupportTerm lab arity X → lab × List X := fun t => (t.label, List.ofFn t.pos)
    have hf : Function.Injective f := by
      rintro ⟨l1, p1, m1⟩ ⟨l2, p2, m2⟩ h
      simp only [f, Prod.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      have : p1 = p2 := List.ofFn_injective h2
      subst this
      rfl
    calc #(SupportTerm lab arity X) ≤ #(lab × List X) := Cardinal.mk_le_of_injective hf
      _ = #lab * #(List X) := by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      _ ≤ max (max #lab #(List X)) aleph0 := Cardinal.mul_le_max _ _
      _ ≤ max (max #lab #X) aleph0 := by
        have := Cardinal.mk_list_le_max X
        refine max_le (max_le (le_max_left _ _ |>.trans (le_max_left _ _)) ?_) (le_max_right _ _)
        exact this.trans (max_le (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _)))
  have infra_12_6_ab_pattern_strip (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
      (D : StableDiagram K) {J : Type u} [LinearOrder J] [Nonempty J] (V S : Set J)
      (hV : V.OrdConnected) {α κ : Type u}
      (z : α → SupportTerm E.lab E.arity J) (hz : ∀ i a, (z i).pos a ∈ S ∨ (z i).pos a ∈ V)
      (r : κ → SupportTerm E.lab E.arity J) (hrV : ∀ k b, (r k).pos b ∉ V)
      (pos' : ∀ k, Fin (E.arity (r k).label) → J) (hmono : ∀ k, StrictMono (pos' k))
      (hpV : ∀ k b, pos' k b ∉ V)
      (hS : ∀ i a k b, (z i).pos a ∈ S → (((z i).pos a < (r k).pos b ↔ (z i).pos a < pos' k b) ∧
        ((r k).pos b < (z i).pos a ↔ pos' k b < (z i).pos a)))
      (hrr : ∀ k b l c, ((r k).pos b < (r l).pos c ↔ pos' k b < pos' l c))
      (hside : ∀ k b, ((∀ w ∈ V, (r k).pos b < w) ↔ (∀ w ∈ V, pos' k b < w)))
      (σ : Cardinal.{u}) (hσ : #(α ⊕ κ) ≤ σ) :
      SameNaturalDiagram K E D σ hσ (Sum.elim z r)
        (Sum.elim z (fun k => (⟨(r k).label, pos' k, hmono k⟩ : SupportTerm E.lab E.arity J))) := by
    refine infra_12_6_ab_pattern K E D z r pos' hmono (fun i a k b => ?_) hrr σ hσ
    rcases hz i a with hzS | hzV
    · exact hS i a k b hzS
    · rcases infra_12_6_ab_side hV (hrV k b) with hr | hr
      · have hp : ∀ w ∈ V, pos' k b < w := (hside k b).1 hr
        exact ⟨⟨fun h => absurd h (lt_asymm (hr _ hzV)), fun h => absurd h (lt_asymm (hp _ hzV))⟩,
          ⟨fun _ => hp _ hzV, fun _ => hr _ hzV⟩⟩
      · have hp : ∀ w ∈ V, w < pos' k b := by
          rcases infra_12_6_ab_side hV (hpV k b) with h | h
          · exact absurd (hr _ hzV) (lt_asymm ((hside k b).2 h _ hzV))
          · exact h
        exact ⟨⟨fun _ => hp _ hzV, fun _ => hr _ hzV⟩,
          ⟨fun h => absurd h (lt_asymm (hr _ hzV)), fun h => absurd h (lt_asymm (hp _ hzV))⟩⟩
  classical
  intro g
  obtain ⟨T, hT, hTp⟩ := infra_12_6_ab_levels K D g
  refine ⟨T, hT, ?_⟩
  intro μ hμ J Jstar _ _ _ _ incl V hJ hVc hVμ B q0 hq0V hLTB α σ hασ hσμ zStar old hold
  obtain ⟨hls, hal, hcat, ht, h2μ, hgμ⟩ := hTp μ hμ
  have hμinf : aleph0 ≤ μ := hal.le
  obtain ⟨σ', hσ'def⟩ : ∃ σ', σ' = max σ aleph0 := ⟨_, rfl⟩
  have hσ'inf : aleph0 ≤ σ' := hσ'def ▸ le_max_right _ _
  have hσ'μ : σ' < μ := hσ'def ▸ max_lt hσμ hal
  have hα' : #α ≤ σ' := hσ'def ▸ hασ.trans (le_max_left _ _)
  have h0μ : (0 : Cardinal.{u}) < μ := lt_of_le_of_lt bot_le hal
  obtain ⟨χ, hχdef⟩ : ∃ χ, χ = σ' + g σ' 0 := ⟨_, rfl⟩
  have hχinf : aleph0 ≤ χ := hχdef ▸ hσ'inf.trans le_self_add
  have hχμ : χ < μ := hχdef ▸ Cardinal.add_lt_of_lt hμinf hσ'μ (hgμ σ' 0 hσ'μ h0μ)
  have hσ'χ : σ' ≤ χ := hχdef ▸ le_self_add
  -- the supporting positions T* of z*
  let τ := Σ i, Fin (E.arity (zStar i).label)
  let Tstar : τ → Jstar := fun x => (zStar x.1).pos x.2
  have hτ : #τ ≤ χ := by
    have h1 : #τ ≤ #(α × ULift.{u} ℕ) := Cardinal.mk_le_of_injective
      (f := fun x : τ => (x.1, ULift.up (x.2 : ℕ))) (by
        rintro ⟨i, a⟩ ⟨j, b⟩ h
        simp only [Prod.mk.injEq, ULift.up.injEq] at h
        obtain ⟨rfl, h2⟩ := h
        exact Sigma.ext rfl (heq_of_eq (Fin.ext h2)))
    have h2 : #(α × ULift.{u} ℕ) = #α * aleph0 := by simp
    rw [h2] at h1
    exact h1.trans ((mul_le_mul' hα' le_rfl).trans
      ((Cardinal.mul_eq_left hσ'inf hσ'inf Cardinal.aleph0_pos.ne').le.trans hσ'χ))
  -- the retained old entries and their supports S0
  have hold' : ∀ i : old, ∃ t : SupportTerm E.lab E.arity J, (∀ a, t.pos a ∉ V) ∧
      zStar i = SupportTerm.along incl t := fun i => hold i.1 i.2
  choose tOld htOldV htOld using hold'
  let S0 : Set J := ⋃ i : old, termSupport (tOld i)
  have hS0 : #S0 ≤ χ := by
    refine (Cardinal.mk_iUnion_le _).trans ?_
    have hfin : ∀ i : old, #↥(termSupport (tOld i)) ≤ aleph0 := fun i =>
      (Set.finite_range _).lt_aleph0.le
    calc #old * ⨆ i, #↥(termSupport (tOld i)) ≤ σ' * aleph0 :=
          mul_le_mul' ((Cardinal.mk_subtype_le _).trans hα') (ciSup_le' hfin)
      _ = σ' := Cardinal.mul_eq_left hσ'inf hσ'inf Cardinal.aleph0_pos.ne'
      _ ≤ χ := hσ'χ
  have hS0V : ∀ x ∈ S0, x ∉ V := by
    intro x hx
    obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp hx
    exact htOldV i a
  -- support closure (Lemma 6.14)
  obtain ⟨S, hS0S, hSV, hScard, hmove⟩ :=
    infra_12_6_ab_close incl hVc χ χ hχinf le_rfl Tstar hτ S0 hS0 hS0V
  have hSμ : #S < μ := hScard.trans_lt (h2μ χ hχμ)
  -- the presentations E(S ∪ V) and E(J*')
  let W : Set J := S ∪ V
  have hWμ : #W = μ := le_antisymm
    ((Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hμinf hSμ.le hVμ.le))
    (hVμ ▸ Cardinal.mk_le_mk_of_subset Set.subset_union_right)
  have hVne : Nonempty V := Cardinal.mk_ne_zero_iff.mp (hVμ ▸ h0μ.ne')
  haveI : Nonempty W := ⟨⟨hVne.some.1, Or.inr hVne.some.2⟩⟩
  let J' : Set Jstar := Set.range incl ∪ tupleSupport zStar
  haveI : Nonempty J' := ⟨⟨incl (Classical.arbitrary J), Or.inl ⟨_, rfl⟩⟩⟩
  have hJ' : #J' = μ := infra_12_6_ab_shrink incl zStar hJ hμinf (hασ.trans hσμ.le)
  let e : W ↪o J' := OrderEmbedding.ofStrictMono (fun x => ⟨incl x.1, Or.inl ⟨x.1, rfl⟩⟩)
    (fun a b h => incl.strictMono h)
  have hEW : Model.card (E.obj W) = μ := orderPresentation_obj_card E hWμ hls.le hμinf
  have hEJ' : Model.card (E.obj J') = μ := orderPresentation_obj_card E hJ' hls.le hμinf
  let iS : S ↪o W := OrderEmbedding.ofStrictMono (fun x => ⟨x.1, Or.inl x.2⟩) (fun a b h => h)
  let iW : W ↪o J := OrderEmbedding.subtype (· ∈ W)
  let γ := SupportTerm E.lab E.arity S
  let w : γ → SupportTerm E.lab E.arity W := fun j => SupportTerm.along iS j
  have hγ : #γ < μ := by
    refine (infra_12_6_ab_terms_card (lab := E.lab) (arity := E.arity) (X := S)).trans_lt ?_
    have hlab : #E.lab < μ := (E.lab_small.trans_eq E.ell_eq).trans_lt hls
    exact max_lt (max_lt hlab hSμ) hal
  have hsub : ∀ i, termSupport (zStar i) ⊆ J' := fun i =>
    (termSupport_subset_tupleSupport zStar i).trans Set.subset_union_right
  let zS' : α → SupportTerm E.lab E.arity J' := fun i => (zStar i).restrict J' (hsub i)
  obtain ⟨κr, hκrdef⟩ : ∃ κr, κr = #(α ⊕ γ) + aleph0 := ⟨_, rfl⟩
  have hκr : #(α ⊕ γ) ≤ κr := hκrdef ▸ le_self_add
  have hκrinf : aleph0 ≤ κr := hκrdef ▸ le_add_self
  have hκrμ : κr < μ := by
    rw [hκrdef, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμinf
      (Cardinal.add_lt_of_lt hμinf (hασ.trans_lt hσμ) hγ) hal
  obtain ⟨z', hz'ret, hz'⟩ :=
    infra_12_6_ab_realize K E D e hcat hEW hEJ' w zS' κr hκr hκrinf (ht κr hκrμ).le
  let z : α → SupportTerm E.lab E.arity J := fun i => SupportTerm.along iW (z' i)
  refine ⟨z, ?_, ?_⟩
  · intro i hi
    have hsubS : termSupport (tOld ⟨i, hi⟩) ⊆ S := fun x hx =>
      hS0S (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩)
    have key : ∀ (s : SupportTerm E.lab E.arity Jstar) (t : SupportTerm E.lab E.arity J)
        (hs : termSupport s ⊆ J') (ht : termSupport t ⊆ S), s = SupportTerm.along incl t →
        s.restrict J' hs = SupportTerm.along e (w (t.restrict S ht)) := by
      rintro s t hs ht rfl
      rfl
    have h1 := hz'ret i _ (key _ _ (hsub i) hsubS (htOld ⟨i, hi⟩))
    have h2 : z i = tOld ⟨i, hi⟩ := by
      show SupportTerm.along iW (z' i) = _
      rw [h1]
      rfl
    rw [h2]
    exact htOld ⟨i, hi⟩
  · intro ι q κ hq hκ hκμ
    have hsig : ∀ {β : Type u} (f : β → ℕ), #(Σ b, Fin (f b)) ≤ #β * aleph0 := fun {β} f => by
      have h1 : #(Σ b, Fin (f b)) ≤ #(β × ULift.{u} ℕ) := Cardinal.mk_le_of_injective
        (f := fun x => (x.1, ULift.up (x.2 : ℕ))) (by
          rintro ⟨i, a⟩ ⟨j, b⟩ h
          simp only [Prod.mk.injEq, ULift.up.injEq] at h
          obtain ⟨rfl, h2⟩ := h
          exact Sigma.ext rfl (heq_of_eq (Fin.ext h2)))
      have h2 : #(β × ULift.{u} ℕ) = #β * aleph0 := by simp
      exact h1.trans h2.le
    have hsmall : ∀ {ι' : Type u} (q' : ι' → B), #ι' ≤ g σ' 0 → ∀ (h : #(α ⊕ ι') ≤ σ' + g σ' 0),
        SameNaturalDiagram K E D (σ' + g σ' 0) h
          (Sum.elim (fun i => SupportTerm.along incl (z i))
            (fun k => SupportTerm.along incl (q0 (q' k))))
          (Sum.elim zStar (fun k => SupportTerm.along incl (q0 (q' k)))) := by
      intro ι' q' hq' hsz
      subst hχdef
      let r : ι' → SupportTerm E.lab E.arity J := fun k => q0 (q' k)
      have hrV : ∀ k b, (r k).pos b ∉ V := fun k b => hq0V _ b
      let ρ := Σ k, Fin (E.arity (r k).label)
      let qpos : ρ → J := fun x => (r x.1).pos x.2
      have hρ : #ρ ≤ σ' + g σ' 0 := (hsig _).trans ((mul_le_mul' (hq'.trans le_add_self) le_rfl).trans
        (Cardinal.mul_eq_left hχinf hχinf Cardinal.aleph0_pos.ne').le)
      let ιp := {x : Σ i, Fin (E.arity (z i).label) // (z x.1).pos x.2 ∈ S}
      let p : ιp → J := fun x => (z x.1.1).pos x.1.2
      have hιp : #ιp ≤ σ' + g σ' 0 := (Cardinal.mk_subtype_le _).trans ((hsig _).trans
        ((mul_le_mul' hα' le_rfl).trans
          ((Cardinal.mul_eq_left hσ'inf hσ'inf Cardinal.aleph0_pos.ne').le.trans hσ'χ)))
      obtain ⟨qpos', hq'S, hsame, hside⟩ := hmove hιp p (fun x => x.2) hρ qpos (fun x => hrV x.1 x.2)
      let pos' : ∀ k, Fin (E.arity (r k).label) → J := fun k b => qpos' ⟨k, b⟩
      have hrr : ∀ k b l c, ((r k).pos b < (r l).pos c ↔ pos' k b < pos' l c) := fun k b l c => by
        have h := hsame.2 (Sum.inr ⟨k, b⟩) (Sum.inr ⟨l, c⟩)
        simpa [incl.lt_iff_lt] using h
      have hmono : ∀ k, StrictMono (pos' k) := fun k a b hab => (hrr k a k b).1 ((r k).increasing hab)
      have hsz' : #(α ⊕ ι') ≤ σ' + g σ' 0 := hsz
      have hA := infra_12_6_ab_pattern_strip K E D V S hVc z (fun i a => ((z' i).pos a).2) r hrV pos'
        hmono (fun k b => hSV _ (hq'S _)) (fun i a k b hiS => by
          have h1 := hsame.2 (Sum.inl (Sum.inl ⟨⟨i, a⟩, hiS⟩)) (Sum.inr ⟨k, b⟩)
          have h2 := hsame.2 (Sum.inr ⟨k, b⟩) (Sum.inl (Sum.inl ⟨⟨i, a⟩, hiS⟩))
          simp only [Sum.elim_inl, Sum.elim_inr, incl.lt_iff_lt] at h1 h2
          exact ⟨h1, h2⟩) hrr (fun k b => hside ⟨k, b⟩) _ hsz'
      have hC := infra_12_6_ab_pattern K E D (I := Jstar) zStar (fun k => SupportTerm.along incl (r k))
        (fun k b => incl (pos' k b)) (fun k => incl.strictMono.comp (hmono k)) (fun i a k b => by
          have h1 := hsame.2 (Sum.inl (Sum.inr ⟨i, a⟩)) (Sum.inr ⟨k, b⟩)
          have h2 := hsame.2 (Sum.inr ⟨k, b⟩) (Sum.inl (Sum.inr ⟨i, a⟩))
          simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
          exact ⟨h1, h2⟩) (fun k b l c => by
          simp only [SupportTerm.along, incl.lt_iff_lt]
          exact hrr k b l c) _ hsz'
      let jk : ι' → γ := fun k => ⟨(r k).label, fun b => ⟨pos' k b, hq'S _⟩, fun a b hab => hmono k hab⟩
      have hB0 := (SameNaturalDiagram.relevel hκrinf hχinf hz' hsz' (Sum.map id jk)).along hχinf iW
        (OrderEmbedding.subtype (· ∈ J'))
      have hB : SameNaturalDiagram K E D (σ' + g σ' 0) hsz'
          (Sum.elim z (fun k => (⟨(r k).label, pos' k, hmono k⟩ : SupportTerm E.lab E.arity J)))
          (Sum.elim zStar (fun k => (⟨(r k).label, fun b => incl (pos' k b),
            incl.strictMono.comp (hmono k)⟩ : SupportTerm E.lab E.arity Jstar))) := by
        convert hB0 using 2 <;> (rename_i x; rcases x with x | x <;> rfl)
      have hAB := SameNaturalDiagram.trans hχinf hA hB
      have hABC := SameNaturalDiagram.trans hχinf hAB (sameNaturalDiagram_symm E D hC)
      have hfin := hABC.along hχinf incl (OrderIso.refl Jstar).toOrderEmbedding
      convert hfin using 2 <;> (rename_i x; rcases x with x | x <;> first | rfl | simp [SupportTerm.along_refl])
    have hext := infra_12_6_ab_extend K E D q0 hLTB incl σ' hσ'inf hα' hσ'μ
      (fun i => SupportTerm.along incl (z i)) zStar hsmall q κ hq hκ hκμ
    have h3 : SameNaturalDiagram K E D κ hq
        (fun a => SupportTerm.along incl (Sum.elim z (fun k => q0 (q k)) a))
        (fun a => SupportTerm.along (OrderIso.refl Jstar).toOrderEmbedding
          (Sum.elim zStar (fun k => SupportTerm.along incl (q0 (q k))) a)) := by
      convert hext using 2 <;> (rename_i x; rcases x with x | x <;> first | rfl | simp [SupportTerm.along_refl])
    exact (sameNaturalDiagram_along_iff (K := K) (E := E) (D := D)
      (t := Sum.elim z (fun k => q0 (q k)))
      (s := Sum.elim zStar (fun k => SupportTerm.along incl (q0 (q k)))) hκ incl
      (OrderIso.refl Jstar).toOrderEmbedding).mp h3

end
end AEC
end

/-! ### From infra_12_6_remaining -/
section
/-!
# Hole tip `infra_12_6_remaining`

The cardinals above the realization threshold are an unbounded class.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal Set

theorem infra_12_6_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (E : OrderPresentation K)
    (D : StableDiagram K) :
    ∀ g : Cardinal.{u} → Cardinal.{u} → Cardinal.{u}, ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ∀ {J Jstar : Type u} [LinearOrder J] [LinearOrder Jstar]
        [Nonempty J] [Nonempty Jstar] (incl : J ↪o Jstar) (V : Set J),
        #J = μ → V.OrdConnected → #V = μ →
        ∀ {B : Type u} (q0 : B → SupportTerm E.lab E.arity J), (∀ b a, (q0 b).pos a ∉ V) →
        LayoutTestingBound K E D q0 μ g →
        ∀ {α : Type u} (σ : Cardinal.{u}), #α ≤ σ → σ < μ →
        ∀ (zStar : α → SupportTerm E.lab E.arity Jstar) (old : Set α),
          (∀ i ∈ old, ∃ t : SupportTerm E.lab E.arity J, (∀ a, t.pos a ∉ V) ∧
            zStar i = SupportTerm.along incl t) →
          ∃ z : α → SupportTerm E.lab E.arity J,
            (∀ i ∈ old, zStar i = SupportTerm.along incl (z i)) ∧
            ∀ {ι : Type u} (q : ι → B) (κ : Cardinal.{u}) (hq : #(α ⊕ ι) ≤ κ), aleph0 ≤ κ → κ < μ →
                SameNaturalDiagram K E D κ hq
                  (Sum.elim z (fun k => q0 (q k)))
                  (Sum.elim zStar (fun k => SupportTerm.along incl (q0 (q k)))) := by
  exact infra_12_6_above K E D

end
end AEC
end
