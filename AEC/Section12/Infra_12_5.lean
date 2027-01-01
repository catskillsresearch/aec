module

public import AEC.Section12.TiledTesting
public import AEC.Section12.ResultsSupport

@[expose] public section
/-! ### From infra_12_5_cat -/
section
/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:306-309
- step: categoricity in unboundedly many cardinals, from the thresholds of the stabilized K-diagrams (needed to compare diagrams at different query sizes).
- excerpt: aec.tex 4746 "Diagrams on any particular set-sized query can be evaluated in a sufficiently large eligible padded presentation, as in Proposition 4.8."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; read off `StableDiagram.categoricity`/`above`; not a new hypothesis.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_5_col_mono -/
section
/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:223-225
- step: the tile colour (0 on J₀, i + 1 on tile i) is monotone on J = J₀ + Σ_{i<m} (H_i × ℚ).
- excerpt: aec.tex 4726 "J = J₀ + Σ_{i<m} (H_i × Q), with lexicographic order on each product."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis beyond the lemma's data.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_5_embed -/
section
/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:293-300
- step: coordinatewise domination of valid vectors gives a colour-preserving order embedding of the configurations fixing the frozen data: embed the shorter ordinal interval into the longer one and the identity on each rational fibre.
- excerpt: aec.tex 4744 "If two valid vectors satisfy α_{i,u} ≤ β_{i,u} at every coordinate, embed the shorter ordinal interval into the longer one at each coordinate, and send each full rational fiber by the identity on its rational coordinate. Together with the identity on F, these maps give an order embedding of the two configurations, fixing the candidate supports and the old frozen data. Every old position stays in its tile"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis beyond the lemma's data.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_5_embed {lab : Type u} {arity : lab → ℕ} {σ : Cardinal.{u}} {m : ℕ}
    {F : CFrozen lab arity σ m} {v w : LowerSet ↥F.F.T × Fin m → Ordinal.{u}} (W : RLayout F v)
    (W' : RLayout F w) (hvw : ∀ c, v c ≤ w c) :
    ∃ (hI : W.I ↪o W'.I) (hL : W.L ↪o W'.L),
      (∀ i, hL (W.e i) = W'.e (hI i)) ∧ (∀ t, hL (W.ιT t) = W'.ιT t) ∧
        ∀ i, W'.κ (hI i) = W.κ i := by
  classical
  -- the components embed slot by slot
  have hψ : ∀ c col, Nonempty
      ({i : W.I // W.e i ∉ Set.range W.ιT ∧ OrderAmalgam.cut W.ιT (W.e i) = c ∧ W.κ i = col} ↪o
        {i : W'.I // W'.e i ∉ Set.range W'.ιT ∧ OrderAmalgam.cut W'.ιT (W'.e i) = c ∧
          W'.κ i = col}) := by
    intro c col
    obtain ⟨a⟩ := W.comp c col
    obtain ⟨b⟩ := W'.comp c col
    have hle : Ordinal.type (α := (v (c, col)).ToType) (· < ·) ≤
        Ordinal.type (α := (w (c, col)).ToType) (· < ·) := by
      rw [Ordinal.type_toType, Ordinal.type_toType]
      exact hvw (c, col)
    obtain ⟨n⟩ := Ordinal.type_le_iff.mp hle
    let n' : ((v (c, col)).ToType ×ₗ ULift.{u} ℚ) ↪o ((w (c, col)).ToType ×ₗ ULift.{u} ℚ) :=
      OrderEmbedding.ofStrictMono (fun x => toLex (n (ofLex x).1, (ofLex x).2)) (by
        intro x y hxy
        rcases Prod.Lex.lt_iff.mp hxy with h | ⟨h1, h2⟩
        · exact Prod.Lex.lt_iff.mpr (Or.inl (n.map_rel_iff.mpr h))
        · exact Prod.Lex.lt_iff.mpr (Or.inr ⟨congrArg n h1, h2⟩))
    exact ⟨(a.toOrderEmbedding.trans n').trans b.symm.toOrderEmbedding⟩
  let ψ := fun c col => Classical.choice (hψ c col)
  -- the map of the base orders
  have hIex : ∀ i : W.I, ∃ i' : W'.I,
      (∀ t, W.ιT t = W.e i → W'.e i' = W'.ιT t) ∧
      (∀ (h : W.e i ∉ Set.range W.ιT) (c : LowerSet ↥F.F.T) (col : Fin m)
        (hc : OrderAmalgam.cut W.ιT (W.e i) = c) (hcol : W.κ i = col),
        i' = (ψ c col ⟨i, h, hc, hcol⟩).1) ∧ W'.κ i' = W.κ i := by
    intro i
    by_cases h : W.e i ∈ Set.range W.ιT
    · obtain ⟨t, ht⟩ := h
      have hb : t ∈ F.F.base := (W.base_iff t).mp ⟨i, ht.symm⟩
      obtain ⟨i', hi'⟩ := (W'.base_iff t).mpr hb
      refine ⟨i', fun t' ht' => ?_, fun h' => absurd ⟨t, ht⟩ h', ?_⟩
      · rw [hi', W.ιT.injective (ht'.trans ht.symm)]
      · rw [W'.base_col i' t hb hi', W.base_col i t hb ht.symm]
    · refine ⟨(ψ _ _ ⟨i, h, rfl, rfl⟩).1, fun t ht => absurd ⟨t, ht⟩ h,
        fun h' c col hc hcol => ?_, (ψ _ _ ⟨i, h, rfl, rfl⟩).2.2.2⟩
      subst hc
      subst hcol
      rfl
  choose hI hI_T hI_N hI_κ using hIex
  have hI_N' : ∀ i, W.e i ∉ Set.range W.ιT → W'.e (hI i) ∉ Set.range W'.ιT ∧
      OrderAmalgam.cut W'.ιT (W'.e (hI i)) = OrderAmalgam.cut W.ιT (W.e i) := by
    intro i h
    rw [hI_N i h _ _ rfl rfl]
    exact ⟨(ψ _ _ ⟨i, h, rfl, rfl⟩).2.1, (ψ _ _ ⟨i, h, rfl, rfl⟩).2.2.1⟩
  -- the map of the joint orders
  have hLex : ∀ x : W.L, ∃ y : W'.L,
      (∀ t, W.ιT t = x → y = W'.ιT t) ∧ (∀ i, W.e i = x → y = W'.e (hI i)) := by
    intro x
    by_cases hx : x ∈ Set.range W.ιT
    · obtain ⟨t, rfl⟩ := hx
      refine ⟨W'.ιT t, fun t' ht' => by rw [W.ιT.injective ht'], fun i hi => ?_⟩
      exact (hI_T i t hi.symm).symm
    · obtain ⟨i, rfl⟩ := (W.cover x).resolve_left hx
      refine ⟨W'.e (hI i), fun t ht => absurd ⟨t, ht⟩ hx, fun i' hi' => ?_⟩
      rw [W.e.injective hi']
  choose hL hL_T hL_e using hLex
  have hLmono : StrictMono hL := by
    intro x y hxy
    by_cases hx : x ∈ Set.range W.ιT <;> by_cases hy : y ∈ Set.range W.ιT
    · obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      rw [hL_T _ s rfl, hL_T _ t rfl]
      exact W'.ιT.lt_iff_lt.mpr (W.ιT.lt_iff_lt.mp hxy)
    · obtain ⟨s, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := (W.cover y).resolve_left hy
      rw [hL_T _ s rfl, hL_e _ j rfl]
      have hs : s ∈ OrderAmalgam.cut W.ιT (W.e j) := OrderAmalgam.mem_cut.mpr hxy
      rw [← (hI_N' j hy).2] at hs
      exact OrderAmalgam.mem_cut.mp hs
    · obtain ⟨i, rfl⟩ := (W.cover x).resolve_left hx
      obtain ⟨t, rfl⟩ := hy
      rw [hL_e _ i rfl, hL_T _ t rfl]
      have ht : t ∉ OrderAmalgam.cut W.ιT (W.e i) :=
        fun h => lt_asymm (OrderAmalgam.mem_cut.mp h) hxy
      rw [← (hI_N' i hx).2] at ht
      have hle : W'.e (hI i) ≤ W'.ιT t :=
        not_lt.mp fun h => ht (OrderAmalgam.mem_cut.mpr h)
      exact lt_of_le_of_ne hle fun heq => (hI_N' i hx).1 ⟨t, heq.symm⟩
    · obtain ⟨i, rfl⟩ := (W.cover x).resolve_left hx
      obtain ⟨j, rfl⟩ := (W.cover y).resolve_left hy
      rw [hL_e _ i rfl, hL_e _ j rfl]
      have hij : i < j := W.e.lt_iff_lt.mp hxy
      by_cases hc : OrderAmalgam.cut W.ιT (W.e i) = OrderAmalgam.cut W.ιT (W.e j)
      · by_cases hcol : W.κ i = W.κ j
        · rw [hI_N i hx _ _ rfl rfl, hI_N j hy _ _ hc.symm hcol.symm]
          refine W'.e.lt_iff_lt.mpr ?_
          exact (ψ (OrderAmalgam.cut W.ιT (W.e i)) (W.κ i)).lt_iff_lt.mpr
            (show (⟨i, hx, rfl, rfl⟩ : {x : W.I // W.e x ∉ Set.range W.ιT ∧
              OrderAmalgam.cut W.ιT (W.e x) = OrderAmalgam.cut W.ιT (W.e i) ∧
              W.κ x = W.κ i}) < ⟨j, hy, hc.symm, hcol.symm⟩ from hij)
        · have hκlt : W.κ i < W.κ j := lt_of_le_of_ne (W.κ_mono hij.le) hcol
          refine W'.e.lt_iff_lt.mpr ?_
          by_contra hge
          have hle := W'.κ_mono (not_lt.mp hge)
          rw [hI_κ, hI_κ] at hle
          exact absurd hκlt (not_lt.mpr hle)
      · have hle : OrderAmalgam.cut W.ιT (W.e i) ≤ OrderAmalgam.cut W.ιT (W.e j) :=
          OrderAmalgam.cut_mono W.ιT hxy.le
        have hex : ∃ t, t ∈ OrderAmalgam.cut W.ιT (W.e j) ∧
            t ∉ OrderAmalgam.cut W.ιT (W.e i) := by
          by_contra hne
          push Not at hne
          exact hc (le_antisymm hle fun t ht => hne t ht)
        obtain ⟨t, htj, hti⟩ := hex
        rw [← (hI_N' i hx).2] at hti
        rw [← (hI_N' j hy).2] at htj
        exact lt_of_le_of_lt (not_lt.mp fun h => hti (OrderAmalgam.mem_cut.mpr h))
          (OrderAmalgam.mem_cut.mp htj)
  have hcomm : ∀ i, hL (W.e i) = W'.e (hI i) := fun i => hL_e _ i rfl
  have hImono : StrictMono hI := by
    intro i j hij
    refine W'.e.lt_iff_lt.mp ?_
    rw [← hcomm, ← hcomm]
    exact hLmono (W.e.lt_iff_lt.mpr hij)
  exact ⟨OrderEmbedding.ofStrictMono hI hImono, OrderEmbedding.ofStrictMono hL hLmono,
    fun i => hcomm i, fun t => hL_T _ t rfl, fun i => hI_κ i⟩

end
end AEC
end

/-! ### From infra_12_5_exc_card -/
section
/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:260-262
- step: at most |S| old fibres are exceptional: each position of S hits or splits at most one old fibre.
- excerpt: aec.tex 4738 "Each position of T hits or splits at most one old fiber: two distinct fibers are disjoint convex suborders. Hence at most ζ fibers are exceptional."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis beyond the lemma's data.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_5_exc_cut -/
section
/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:278-280
- step: a nonexceptional old fibre lies wholly in one strict cut of F: every position of F lies below all or above all of its positions.
- excerpt: aec.tex 4742 "Every nonexceptional old fiber lies wholly in one strict cut of F: it contains no point of F, no candidate support splits it, and distinct exceptional fibers are convex and disjoint from it."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis beyond the lemma's data.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_5_freeze -/
section
/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:267-273
- step: the frozen record: a set-sized copy (on a fixed set of size ζ) of an ordered set X ⊇ supports with its old positions, their colours and both candidate lists.
- excerpt: aec.tex 4740 "Also freeze the following record: which positions of F are old, the tile label and rational coordinate of each old position in an exceptional fiber, the exceptional-fiber grouping, the labels and supporting lists of both candidates and c, and all order comparisons and equalities among these positions. ... Up to renaming the other positions on a set of size at most ζ, these records form a set."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; generic in the base order; the tile labels are recorded as colours.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_5_frozen_iff -/
section
/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:258
- step: an old position lies in F exactly when it lies in J₀ or in an exceptional fibre (a fibre containing a position of S is exceptional).
- excerpt: aec.tex 4738 "Call an old fiber exceptional if it contains a position of T"; 4740 "Freeze the entire initial order J₀, every rational position of every exceptional fiber, and all positions of T."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis beyond the lemma's data.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_5_query_out -/
section
/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:237-238
- step: agreement of the two placements on all designated terms is the conclusion of Lemma 12.5: the same comparison over B together with c, for queries of any size.
- excerpt: aec.tex 4730 "Two placements ... have the same comparison over B together with the fixed tuple c"; 4728 "Let B be the union of the designated term sets E(J_A)"
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis beyond `infra_12_5_raw`'s own.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_5_witness -/
section
/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:310-313
- step: Lemma 4.7 on the class of valid unequal vectors of a fixed frozen record: a set of witnesses, every valid unequal vector dominating one, with a common bound on their base orders.
- excerpt: aec.tex 4746 "Apply Lemma 4.7 to obtain a set of valid unequal vectors such that every valid unequal vector dominates one of them."; 4748 "The old parameter orders in this set of witnesses have a common cardinal bound."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; Lemma 4.7 in its type-theoretic form (`type_u_witness_set`) applies to every class of vectors, so the definability remark is not needed in Lean (INTERPRETATION recorded in HOLES-NOTES).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_5_query_in -/
section
/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:236-240
- step: the hypothesis of Lemma 12.5 (agreement on every parameter query from B of size at most γ, with c fixed) gives agreement of the two placements on every set of at most γ designated terms, at every query size (diagram levels compared by categoricity).
- excerpt: aec.tex 4730 "Two placements of tuples of length at most σ in arbitrary order enlargements of J have the same comparison over B together with the fixed tuple c if they agree on every parameter query from B of size at most g_A(σ, τ), with c retained as fixed data."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; no hypothesis beyond `infra_12_5_raw`'s own plus categoricity in unboundedly many cardinals, which `infra_12_5_cat` reads off D.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_5_freeze_card -/
section
/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:264-267
- step: the frozen set F (S, all of J₀, every rational position of every exceptional fibre) has cardinality at most max(|S|, |J₀|, ℵ₀).
- excerpt: aec.tex 4740 "Freeze the entire initial order J₀, every rational position of every exceptional fiber, and all positions of T. The resulting ordered set F has cardinality at most ζ, since every fiber is countable."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; uses `infra_12_5_exc_card`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_5_slot -/
section
/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:281-284
- step: for each strict cut u of F and colour, the nonfrozen old positions in u of that colour form (horizontal positions of nonexceptional fibres of the tile in u, a well-ordered set of ordinal length α_{i,u}) × ℚ.
- excerpt: aec.tex 4742 "For each tile label i and strict cut u of F, record the ordinal length α_{i,u} of the horizontal positions of nonexceptional fibers of tile i lying in that cut. These positions form an interval of the well-order H_i."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; uses `infra_12_5_frozen_iff`, `infra_12_5_exc_cut`; the interval property is not needed, only well-ordering.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_5_small -/
section
/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:314-317
- step: for a fixed frozen record, an unequal comparison in any valid configuration differs on designated parameter terms supported on a set of positions of bounded cardinality.
- excerpt: aec.tex 4746 "Coordinatewise domination between the two valid configurations gives the embedding just constructed, so the query witnessing inequality in the smaller configuration still witnesses inequality after that embedding."; 4748 "An unequal comparison in any valid configuration therefore differs on a designated parameter query of at most that bounded cardinality, retaining c as fixed data."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; uses `infra_12_5_embed`, `infra_12_5_witness`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_5_reduce -/
section
/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:250-254
- step: reduction of two candidates over the tiled order to a frozen record of size ζ and a valid configuration of the tiled form (base positions, colours, slots v × ℚ).
- excerpt: aec.tex 4734 "Let T be the union of the supporting positions of the two candidates and the chosen old supports of c. Put ζ = max σ, τ, |J₀|, |E|, ℵ₀."; 4744 "The vector and frozen record determine the parameter order and both candidate support patterns up to the specified order identifications."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; uses `infra_12_5_freeze_card`, `infra_12_5_slot`, `infra_12_5_freeze`; the retained tuple c is part of both candidate lists.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_5_bound -/
section
/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:324-330
- step: the uniform bound: supremum over frozen records of size at most ζ and over the descriptors (m, 𝒜), increased to dominate |E| and ℵ₀, monotone in ζ.
- excerpt: aec.tex 4748 "Bound this cardinal over the set of witnesses and then over the set of frozen records. ... Increase the bound to dominate the input cardinals and take monotone majorants in σ and τ. This defines the required g_A independently of the level. Taking the same supremum over a fixed set of bounded descriptors proves the last uniformity assertion."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; uses `infra_12_5_small`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_5_raw -/
section
/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:231-245
- step: Two placements of tuples of length at most σ in arbitrary order enlargements of J have the same comparison over B together with the fixed tuple c if they agree on every parameter query from B of size at most $ g_{A} $ (σ, τ), with c retained as fixed data.
- excerpt: Let c be a fixed tuple in E(J) of length at most τ, with fixed term representations. Two placements of tuples of length at most σ in arbitrary order enlargements of J have the same comparison over B together with the fixed tuple c if they agree on every parameter query from B of size at most $ g_{A} $ (σ, τ), with c retained as fixed data. Here σ and τ may be increased to infinite cardinals. The bound is independent of the horizontal order lengths and of µ, and is uniform over a fixed set of descriptors of bounded hereditary size.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_5_raw (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) : Lemma125Conclusion K E D := by
  have infra_12_5_freeze {lab : Type u} {arity : lab → ℕ} {I L α : Type u} [LinearOrder I]
      [LinearOrder L] {ζ : Cardinal.{u}} {m : ℕ} (hζ : aleph0 ≤ ζ) (hα : #α ≤ ζ) (e : I ↪o L)
      (κ : I → Fin m) (z z' : α → SupportTerm lab arity L) (X : Set L)
      (hX : tupleSupport z ∪ tupleSupport z' ⊆ X) (hXc : #X ≤ ζ) :
      ∃ (F : CFrozen lab arity ζ m) (ιT : ↥F.F.T ↪o L) (ε : α ≃ ↥F.F.A),
        Set.range ιT = X ∧ (∀ t, ιT t ∈ Set.range e ↔ t ∈ F.F.base) ∧
        (∀ (i : I) (t : ↥F.F.T) (ht : t ∈ F.F.base), e i = ιT t → κ i = F.col ⟨t, ht⟩) ∧
        (∀ a, SupportTerm.along ιT (F.F.z (ε a)) = z a) ∧
        ∀ a, SupportTerm.along ιT (F.F.z' (ε a)) = z' a := by
    classical
    obtain ⟨j₀⟩ : Nonempty (↥X ↪ ζ.out) := by
      rw [← Cardinal.le_def, Cardinal.mk_out]
      exact hXc
    obtain ⟨a₀⟩ : Nonempty (α ↪ ζ.out) := by
      rw [← Cardinal.le_def, Cardinal.mk_out]
      exact hα
    let k : ↥X ≃ ↥(Set.range j₀) := Equiv.ofInjective j₀ j₀.injective
    let ιfun : ↥(Set.range j₀) → L := fun t => (k.symm t).1
    have ιinj : Function.Injective ιfun := fun a b h => k.symm.injective (Subtype.ext h)
    letI ordT : LinearOrder ↥(Set.range j₀) := LinearOrder.lift' ιfun ιinj
    let ιT : ↥(Set.range j₀) ↪o L := ⟨⟨ιfun, ιinj⟩, Iff.rfl⟩
    have hrange : Set.range ιT = X := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        exact (k.symm t).2
      · intro hx
        refine ⟨k ⟨x, hx⟩, ?_⟩
        change (k.symm (k ⟨x, hx⟩)).1 = x
        rw [Equiv.symm_apply_apply]
    let ε : α ≃ ↥(Set.range a₀) := Equiv.ofInjective a₀ a₀.injective
    have hz : ∀ a, termSupport (z a) ⊆ Set.range ιT := fun a x hx => by
      rw [hrange]
      exact hX (Or.inl (termSupport_subset_tupleSupport z a hx))
    have hz' : ∀ a, termSupport (z' a) ⊆ Set.range ιT := fun a x hx => by
      rw [hrange]
      exact hX (Or.inr (termSupport_subset_tupleSupport z' a hx))
    let F0 : FrozenData lab arity ζ :=
      { A := Set.range a₀
        T := Set.range j₀
        ord := ordT
        base := {t | ιT t ∈ Set.range e}
        z := fun a => (z (ε.symm a)).pullback ιT (hz _)
        z' := fun a => (z' (ε.symm a)).pullback ιT (hz' _) }
    let col : ↥F0.base → Fin m := fun t => κ (Classical.choose t.2)
    refine ⟨⟨F0, col⟩, ιT, ε, hrange, fun t => Iff.rfl, ?_, fun a => ?_, fun a => ?_⟩
    · intro i t ht h
      have h0 : e (Classical.choose ht) = ιT t := Classical.choose_spec ht
      exact congrArg κ (e.injective (h.trans h0.symm))
    · change SupportTerm.along ιT ((z (ε.symm (ε a))).pullback ιT (hz _)) = z a
      rw [SupportTerm.along_pullback, Equiv.symm_apply_apply]
    · change SupportTerm.along ιT ((z' (ε.symm (ε a))).pullback ιT (hz' _)) = z' a
      rw [SupportTerm.along_pullback, Equiv.symm_apply_apply]
  have infra_12_5_freeze_card {J₀ L : Type u} [LinearOrder J₀] [LinearOrder L] {m : ℕ} {H : Fin m → Type u}
      [∀ i, LinearOrder (H i)] (e : TiledOrder J₀ H ↪o L) (S : Set L) :
      #(TiledTesting.frozenSet e S) ≤ max (max #S #J₀) aleph0 := by
    have infra_12_5_exc_card {J₀ L : Type u} [LinearOrder J₀] [LinearOrder L] {m : ℕ} {H : Fin m → Type u}
        [∀ i, LinearOrder (H i)] (e : TiledOrder J₀ H ↪o L) (S : Set L) :
        #{p : Σ i, H i // TiledTesting.Exc e S p} ≤ #S := by
      classical
      have lt_of : ∀ (i i' : Fin m) (h : H i) (h' : H i') (q q' : ℚ),
          (i < i' ∨ ∃ hi : i = i', hi ▸ h < h') →
          TiledTesting.fib (J₀ := J₀) i h q < TiledTesting.fib i' h' q' := by
        intro i i' h h' q q' hlt
        simp only [TiledTesting.fib, Sum.Lex.toLex_lt_toLex, Sum.lex_inr_inr]
        rcases hlt with hi | ⟨rfl, hh⟩
        · exact Sigma.Lex.lt_def.mpr (Or.inl hi)
        · exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (Or.inl hh)⟩)
      have sep : ∀ p p' : Σ i, H i, p ≠ p' →
          (∀ q q', TiledTesting.fib (J₀ := J₀) p.1 p.2 q < TiledTesting.fib p'.1 p'.2 q') ∨
          (∀ q q', TiledTesting.fib (J₀ := J₀) p'.1 p'.2 q' < TiledTesting.fib p.1 p.2 q) := by
        rintro ⟨i, h⟩ ⟨i', h'⟩ hne
        rcases lt_trichotomy i i' with hi | rfl | hi
        · exact Or.inl fun q q' => lt_of _ _ _ _ _ _ (Or.inl hi)
        · have hh : h ≠ h' := fun e => hne (by rw [e])
          rcases lt_or_gt_of_ne hh with hh | hh
          · exact Or.inl fun q q' => lt_of _ _ _ _ _ _ (Or.inr ⟨rfl, hh⟩)
          · exact Or.inr fun q q' => lt_of _ _ _ _ _ _ (Or.inr ⟨rfl, hh⟩)
        · exact Or.inr fun q q' => lt_of _ _ _ _ _ _ (Or.inl hi)
      choose q q' s hs hle hlt using fun p : {p : Σ i, H i // TiledTesting.Exc e S p} => p.2
      let f : {p : Σ i, H i // TiledTesting.Exc e S p} → S := fun p => ⟨s p, hs p⟩
      have hf : Function.Injective f := by
        intro a b hab
        have hab' : s a = s b := congrArg Subtype.val hab
        by_contra hne
        have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
        have ha := hlt a
        have hb := hle b
        rw [hab'] at ha
        have ha' := hle a
        have hb' := hlt b
        rw [hab'] at ha'
        rcases sep a.1 b.1 hne' with h | h
        · exact absurd ((e.lt_iff_lt.mpr (h (q' a) (q b))).trans_le hb |>.trans ha) (lt_irrefl _)
        · exact absurd ((e.lt_iff_lt.mpr (h (q a) (q' b))).trans_le ha' |>.trans hb') (lt_irrefl _)
      exact Cardinal.mk_le_of_injective hf
    classical
    let f : J₀ ⊕ ({p : Σ i, H i // TiledTesting.Exc e S p} × ℚ) → TiledOrder J₀ H :=
      Sum.elim (fun a => toLex (Sum.inl a)) (fun pq => TiledTesting.fib pq.1.1.1 pq.1.1.2 pq.2)
    have hsub : {x | TiledTesting.InFrozen e S x} ⊆ Set.range f := by
      intro x hx
      rcases hxx : ofLex x with a | p
      · refine ⟨Sum.inl a, ?_⟩
        have ex : x = toLex (Sum.inl a) := by rw [← hxx]; rfl
        rw [ex]
        rfl
      · refine ⟨Sum.inr (⟨⟨(ofLex p).1, (ofLex (ofLex p).2).1⟩, hx p hxx⟩,
          (ofLex (ofLex p).2).2.down), ?_⟩
        have ex : x = toLex (Sum.inr p) := by rw [← hxx]; rfl
        rw [ex]
        rfl
    have hM : aleph0 ≤ max (max #S #J₀) aleph0 := le_max_right _ _
    have hS : #S ≤ max (max #S #J₀) aleph0 := (le_max_left _ _).trans (le_max_left _ _)
    have hJ : #J₀ ≤ max (max #S #J₀) aleph0 := (le_max_right _ _).trans (le_max_left _ _)
    have hdom : #(J₀ ⊕ ({p : Σ i, H i // TiledTesting.Exc e S p} × ℚ)) ≤
        max (max #S #J₀) aleph0 := by
      simp only [mk_sum, mk_prod, lift_id, Cardinal.mkRat, lift_aleph0, lift_uzero]
      refine add_le_of_le hM ?_ ?_
      · simpa using hJ
      · have h1 := infra_12_5_exc_card e S
        calc #{p : Σ i, H i // TiledTesting.Exc e S p} * aleph0
            ≤ #S * aleph0 := mul_le_mul' h1 le_rfl
          _ ≤ max (max #S aleph0) aleph0 := mul_le_max _ _
          _ ≤ max (max #S #J₀) aleph0 := max_le (max_le hS hM) hM
    have h1 : #(e '' {x | TiledTesting.InFrozen e S x}) ≤ max (max #S #J₀) aleph0 :=
      mk_image_le.trans ((mk_le_mk_of_subset hsub).trans (mk_range_le.trans hdom))
    exact (mk_union_le _ _).trans (add_le_of_le hM hS h1)
  have infra_12_5_slot {J₀ L : Type u} [LinearOrder J₀] [LinearOrder L] {m : ℕ} {H : Fin m → Type u}
      [∀ i, LinearOrder (H i)] [∀ i, WellFoundedLT (H i)] (e : TiledOrder J₀ H ↪o L) (S : Set L)
      {T : Type u} [LinearOrder T] (ιT : T ↪o L) (hT : Set.range ιT = TiledTesting.frozenSet e S)
      (c : LowerSet T) (col : Fin (m + 1)) :
      ∃ o : Ordinal.{u}, Nonempty ({x : TiledOrder J₀ H // e x ∉ Set.range ιT ∧
        OrderAmalgam.cut ιT (e x) = c ∧ TiledTesting.tileCol x = col} ≃o (o.ToType ×ₗ ULift.{u} ℚ)) := by
    have infra_12_5_exc_cut {J₀ L : Type u} [LinearOrder J₀] [LinearOrder L] {m : ℕ} {H : Fin m → Type u}
        [∀ i, LinearOrder (H i)] (e : TiledOrder J₀ H ↪o L) (S : Set L)
        (p : Σ i, H i) (hp : ¬ TiledTesting.Exc e S p) (q q' : ℚ) (y : L)
        (hy : y ∈ TiledTesting.frozenSet e S) :
        y < e (TiledTesting.fib p.1 p.2 q) ↔ y < e (TiledTesting.fib p.1 p.2 q') := by
      have lt_of : ∀ (i i' : Fin m) (h : H i) (h' : H i') (q q' : ℚ),
          (i < i' ∨ ∃ hi : i = i', hi ▸ h < h') →
          TiledTesting.fib (J₀ := J₀) i h q < TiledTesting.fib i' h' q' := by
        intro i i' h h' q q' hlt
        simp only [TiledTesting.fib, Sum.Lex.toLex_lt_toLex, Sum.lex_inr_inr]
        rcases hlt with hi | ⟨rfl, hh⟩
        · exact Sigma.Lex.lt_def.mpr (Or.inl hi)
        · exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (Or.inl hh)⟩)
      have sep : ∀ p p' : Σ i, H i, p ≠ p' →
          (∀ q q', TiledTesting.fib (J₀ := J₀) p.1 p.2 q < TiledTesting.fib p'.1 p'.2 q') ∨
          (∀ q q', TiledTesting.fib (J₀ := J₀) p'.1 p'.2 q' < TiledTesting.fib p.1 p.2 q) := by
        rintro ⟨i, h⟩ ⟨i', h'⟩ hne
        rcases lt_trichotomy i i' with hi | rfl | hi
        · exact Or.inl fun q q' => lt_of _ _ _ _ _ _ (Or.inl hi)
        · have hh : h ≠ h' := fun e => hne (by rw [e])
          rcases lt_or_gt_of_ne hh with hh | hh
          · exact Or.inl fun q q' => lt_of _ _ _ _ _ _ (Or.inr ⟨rfl, hh⟩)
          · exact Or.inr fun q q' => lt_of _ _ _ _ _ _ (Or.inr ⟨rfl, hh⟩)
        · exact Or.inr fun q q' => lt_of _ _ _ _ _ _ (Or.inl hi)
      rcases hy with hS | ⟨x, hx, rfl⟩
      · constructor
        · intro h
          by_contra h'
          exact hp ⟨q', q, y, hS, not_lt.mp h', h⟩
        · intro h
          by_contra h'
          exact hp ⟨q, q', y, hS, not_lt.mp h', h⟩
      · rw [e.lt_iff_lt, e.lt_iff_lt]
        rcases hxx : ofLex x with a | p'
        · have ex : x = toLex (Sum.inl a) := by rw [← hxx]; rfl
          subst ex
          simp [TiledTesting.fib]
        · have ex : x = toLex (Sum.inr p') := by rw [← hxx]; rfl
          subst ex
          have hfx : TiledTesting.fib (J₀ := J₀) (ofLex p').1 (ofLex (ofLex p').2).1
              (ofLex (ofLex p').2).2.down = toLex (Sum.inr p') := rfl
          have hE := hx p' rfl
          have hne : p ≠ ⟨(ofLex p').1, (ofLex (ofLex p').2).1⟩ := fun h => hp (h ▸ hE)
          rw [← hfx]
          rcases sep _ _ hne with h | h
          · exact ⟨fun h1 => absurd (h q _) (not_lt.mpr h1.le),
              fun h1 => absurd (h q' _) (not_lt.mpr h1.le)⟩
          · exact ⟨fun _ => h q' _, fun _ => h q _⟩
    have infra_12_5_frozen_iff {J₀ L : Type u} [LinearOrder J₀] [LinearOrder L] {m : ℕ} {H : Fin m → Type u}
        [∀ i, LinearOrder (H i)] (e : TiledOrder J₀ H ↪o L) (S : Set L)
        (x : TiledOrder J₀ H) : e x ∈ TiledTesting.frozenSet e S ↔ TiledTesting.InFrozen e S x := by
      have fib_lt : ∀ (i : Fin m) (h : H i) (q q' : ℚ), q < q' →
          TiledTesting.fib (J₀ := J₀) i h q < TiledTesting.fib i h q' := by
        intro i h q q' hq
        simp only [TiledTesting.fib, Sum.Lex.toLex_lt_toLex, Sum.lex_inr_inr]
        exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr
          (Or.inr ⟨rfl, (show (ULift.up.{u} q : ULift.{u} ℚ) < ULift.up q' from hq)⟩)⟩)
      constructor
      · rintro (hS | ⟨y, hy, hxy⟩)
        · intro p hp
          have ex : x = toLex (Sum.inr p) := by rw [← hp]; rfl
          subst ex
          have hfx : TiledTesting.fib (J₀ := J₀) (ofLex p).1 (ofLex (ofLex p).2).1
              (ofLex (ofLex p).2).2.down = toLex (Sum.inr p) := rfl
          refine ⟨(ofLex (ofLex p).2).2.down, (ofLex (ofLex p).2).2.down + 1, _, hS, ?_, ?_⟩
          · exact le_of_eq (congrArg e hfx)
          · rw [← hfx]
            exact e.lt_iff_lt.mpr (fib_lt _ _ _ _ (lt_add_one _))
        · rw [e.injective hxy] at hy
          exact hy
      · intro h
        exact Or.inr ⟨x, h, rfl⟩
    have fib_lt : ∀ (i : Fin m) (h : H i) (q q' : ℚ), q < q' →
        TiledTesting.fib (J₀ := J₀) i h q < TiledTesting.fib i h q' := by
      intro i h q q' hq
      simp only [TiledTesting.fib, Sum.Lex.toLex_lt_toLex, Sum.lex_inr_inr]
      exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr
        (Or.inr ⟨rfl, (show (ULift.up.{u} q : ULift.{u} ℚ) < ULift.up q' from hq)⟩)⟩)
    have lt_of : ∀ (i i' : Fin m) (h : H i) (h' : H i') (q q' : ℚ),
        (i < i' ∨ ∃ hi : i = i', hi ▸ h < h') →
        TiledTesting.fib (J₀ := J₀) i h q < TiledTesting.fib i' h' q' := by
      intro i i' h h' q q' hlt
      simp only [TiledTesting.fib, Sum.Lex.toLex_lt_toLex, Sum.lex_inr_inr]
      rcases hlt with hi | ⟨rfl, hh⟩
      · exact Sigma.Lex.lt_def.mpr (Or.inl hi)
      · exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (Or.inl hh)⟩)
    have sep : ∀ p p' : Σ i, H i, p ≠ p' →
        (∀ q q', TiledTesting.fib (J₀ := J₀) p.1 p.2 q < TiledTesting.fib p'.1 p'.2 q') ∨
        (∀ q q', TiledTesting.fib (J₀ := J₀) p'.1 p'.2 q' < TiledTesting.fib p.1 p.2 q) := by
      rintro ⟨i, h⟩ ⟨i', h'⟩ hne
      rcases lt_trichotomy i i' with hi | rfl | hi
      · exact Or.inl fun q q' => lt_of _ _ _ _ _ _ (Or.inl hi)
      · have hh : h ≠ h' := fun e => hne (by rw [e])
        rcases lt_or_gt_of_ne hh with hh | hh
        · exact Or.inl fun q q' => lt_of _ _ _ _ _ _ (Or.inr ⟨rfl, hh⟩)
        · exact Or.inr fun q q' => lt_of _ _ _ _ _ _ (Or.inr ⟨rfl, hh⟩)
      · exact Or.inr fun q q' => lt_of _ _ _ _ _ _ (Or.inl hi)
    have hfr : ∀ x, e x ∈ Set.range ιT ↔ TiledTesting.InFrozen e S x := fun x => by
      rw [hT]
      exact infra_12_5_frozen_iff e S x
    have hcut : ∀ (i : Fin m) (h : H i), ¬ TiledTesting.Exc e S ⟨i, h⟩ → ∀ q q' : ℚ,
        OrderAmalgam.cut ιT (e (TiledTesting.fib i h q)) =
          OrderAmalgam.cut ιT (e (TiledTesting.fib i h q')) := by
      intro i h hp q q'
      ext t
      simp only [SetLike.mem_coe, OrderAmalgam.mem_cut]
      have ht : ιT t ∈ TiledTesting.frozenSet e S := hT ▸ Set.mem_range_self t
      exact infra_12_5_exc_cut e S ⟨i, h⟩ hp q q' (ιT t) ht
    rcases Fin.eq_zero_or_eq_succ col with rfl | ⟨i, rfl⟩
    · haveI : IsEmpty {x : TiledOrder J₀ H // e x ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e x) = c ∧
          TiledTesting.tileCol x = 0} := by
        refine ⟨fun x => ?_⟩
        obtain ⟨x, hx1, hx2, hx3⟩ := x
        rcases hxx : ofLex x with a | p
        · have ex : x = toLex (Sum.inl a) := by rw [← hxx]; rfl
          subst ex
          exact hx1 ((hfr _).mpr fun p hp => by cases hp)
        · have ex : x = toLex (Sum.inr p) := by rw [← hxx]; rfl
          subst ex
          simp [TiledTesting.tileCol] at hx3
      haveI : IsEmpty (Lex ((0 : Ordinal.{u}).ToType × ULift.{u} ℚ)) :=
        ⟨fun x => isEmptyElim (ofLex x).1⟩
      exact ⟨0, ⟨⟨Equiv.equivOfIsEmpty _ _, fun {a} => isEmptyElim a⟩⟩⟩
    · let Sc := {h : H i // ¬ TiledTesting.Exc e S ⟨i, h⟩ ∧
        OrderAmalgam.cut ιT (e (TiledTesting.fib i h 0)) = c}
      obtain ⟨φ⟩ := nonempty_orderIso_toType Sc
      refine ⟨Ordinal.type (α := Sc) (· < ·), ⟨?_⟩⟩
      have hmem : ∀ (h : Sc) (q : ℚ), e (TiledTesting.fib i h.1 q) ∉ Set.range ιT ∧
          OrderAmalgam.cut ιT (e (TiledTesting.fib i h.1 q)) = c ∧
          TiledTesting.tileCol (TiledTesting.fib (J₀ := J₀) i h.1 q) = i.succ := by
        intro h q
        refine ⟨fun hx => h.2.1 ((hfr _).mp hx _ rfl), (hcut i h.1 h.2.1 q 0).trans h.2.2, rfl⟩
      let g : Lex ((Ordinal.type (α := Sc) (· < ·)).ToType × ULift.{u} ℚ) →
          {x : TiledOrder J₀ H // e x ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e x) = c ∧
            TiledTesting.tileCol x = i.succ} :=
        fun a => ⟨TiledTesting.fib i (φ.symm (ofLex a).1).1 (ofLex a).2.down,
          hmem (φ.symm (ofLex a).1) (ofLex a).2.down⟩
      have hg : StrictMono g := by
        intro a b hab
        refine Subtype.coe_lt_coe.mp ?_
        change TiledTesting.fib i (φ.symm (ofLex a).1).1 (ofLex a).2.down <
          TiledTesting.fib i (φ.symm (ofLex b).1).1 (ofLex b).2.down
        rcases Prod.Lex.lt_iff.mp hab with h1 | ⟨h1, h2⟩
        · exact lt_of _ _ _ _ _ _ (Or.inr ⟨rfl, (φ.symm.lt_iff_lt.mpr h1)⟩)
        · rw [h1]
          exact fib_lt _ _ _ _ h2
      have hgs : Function.Surjective g := by
        rintro ⟨x, hx1, hx2, hx3⟩
        rcases hxx : ofLex x with a | p
        · have ex : x = toLex (Sum.inl a) := by rw [← hxx]; rfl
          subst ex
          exact absurd hx3 (Fin.succ_ne_zero i).symm
        · have ex : x = toLex (Sum.inr p) := by rw [← hxx]; rfl
          subst ex
          rcases hp : ofLex p with ⟨i', b⟩
          have ex2 : p = toLex ⟨i', b⟩ := by rw [← hp]; rfl
          subst ex2
          rcases hb : ofLex b with ⟨h, ⟨q⟩⟩
          have ex3 : b = toLex (h, ULift.up q) := by rw [← hb]; rfl
          subst ex3
          have hi : i' = i := Fin.succ_injective _ hx3
          subst hi
          have hE : ¬ TiledTesting.Exc e S ⟨i', h⟩ := fun hE => hx1 ((hfr _).mpr fun p hp => by
            cases hp
            exact hE)
          have hx : toLex (Sum.inr (toLex ⟨i', toLex (h, ULift.up q)⟩)) =
              TiledTesting.fib (J₀ := J₀) i' h q := rfl
          refine ⟨toLex (φ ⟨h, hE, (hcut i' h hE 0 q).trans (hx ▸ hx2)⟩, ULift.up q), ?_⟩
          apply Subtype.ext
          change TiledTesting.fib i' (φ.symm (φ _)).1 q = _
          rw [OrderIso.symm_apply_apply]
          rfl
      exact (StrictMono.orderIsoOfSurjective g hg hgs).symm
  have infra_12_5_small {K : AbstractElementaryClass.{u}} (E : OrderPresentation K)
      (D : StableDiagram K) {σ : Cardinal.{u}} {m : ℕ} (𝒜 : Set (Set E.lab × Set (Fin m)))
      (F : CFrozen E.lab E.arity σ m) :
      ∃ b : Cardinal.{u}, ∀ {I L : Type u} [LinearOrder I] [Nonempty I] [LinearOrder L] (κ : I → Fin m),
        Monotone κ → ∀ (e : I ↪o L) (ιT : ↥F.F.T ↪o L),
        (∀ t, ιT t ∈ Set.range e ↔ t ∈ F.F.base) →
        (∀ (i : I) (t : ↥F.F.T) (ht : t ∈ F.F.base), e i = ιT t → κ i = F.col ⟨t, ht⟩) →
        (∀ (c : LowerSet ↥F.F.T) (col : Fin m), ∃ o : Ordinal.{u},
          Nonempty ({i : I // e i ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e i) = c ∧ κ i = col} ≃o
            (o.ToType ×ₗ ULift.{u} ℚ))) →
        ¬ ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z a) } :
            Placement E.lab E.arity I ↥F.F.A).AgreeOnTerms E D
          { J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z' a) } {t | Designated 𝒜 κ t} →
        ∃ X : Set I, #X ≤ b ∧
          ¬ ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z a) } :
              Placement E.lab E.arity I ↥F.F.A).AgreeOnTerms E D
            { J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z' a) }
            {t | Designated 𝒜 κ t ∧ termSupport t ⊆ X} := by
    have infra_12_5_witness {K : AbstractElementaryClass.{u}} (E : OrderPresentation K)
        (D : StableDiagram K) {σ : Cardinal.{u}} {m : ℕ} (𝒜 : Set (Set E.lab × Set (Fin m)))
        (F : CFrozen E.lab E.arity σ m) :
        ∃ b : Cardinal.{u}, ∀ w, rBadVector E D 𝒜 F w →
          ∃ v, (∀ c, v c ≤ w c) ∧ ∃ W : RLayout F v,
            ¬ W.plc.AgreeOnTerms E D W.plc' {t | Designated 𝒜 W.κ t} ∧ #W.I ≤ b := by
      obtain ⟨ι, v, hv, hdom⟩ := type_u_witness_set (rBadVector E D 𝒜 F)
      choose W hW using hv
      refine ⟨⨆ i, #(W i).I, fun w hw => ?_⟩
      obtain ⟨i, hi⟩ := hdom w hw
      exact ⟨v i, hi, W i, hW i, le_ciSup (f := fun i => #(W i).I) Cardinal.bddAbove_of_small i⟩
    classical
    obtain ⟨b, hb⟩ := infra_12_5_witness E D 𝒜 F
    refine ⟨b, ?_⟩
    intro I L _ _ _ κ hκ e ιT hbase hcol hcomp hbad
    -- restrict the joint order to the union of `T` and of the base
    let L' : Set L := Set.range ιT ∪ Set.range e
    let incl : ↥L' ↪o L := OrderEmbedding.subtype (· ∈ L')
    let e' : I ↪o ↥L' :=
      OrderEmbedding.ofMapLEIff (fun i => (⟨e i, Or.inr ⟨i, rfl⟩⟩ : ↥L')) fun a b => e.le_iff_le
    let ιT' : ↥F.F.T ↪o ↥L' :=
      OrderEmbedding.ofMapLEIff (fun t => (⟨ιT t, Or.inl ⟨t, rfl⟩⟩ : ↥L')) fun a b => ιT.le_iff_le
    have hiff : ∀ (c : LowerSet ↥F.F.T) (col : Fin m) (i : I),
        (e' i ∉ Set.range ιT' ∧ OrderAmalgam.cut ιT' (e' i) = c ∧ κ i = col) ↔
          (e i ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e i) = c ∧ κ i = col) := by
      intro c col i
      have h1 : e' i ∈ Set.range ιT' ↔ e i ∈ Set.range ιT :=
        ⟨fun ⟨t, ht⟩ => ⟨t, congrArg Subtype.val ht⟩, fun ⟨t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
      have h2 : OrderAmalgam.cut ιT' (e' i) = OrderAmalgam.cut ιT (e i) := by
        ext t
        exact Iff.rfl
      rw [h1, h2]
    let W₀ : RLayout F (fun c => Classical.choose (hcomp c.1 c.2)) :=
      { I := I
        L := ↥L'
        e := e'
        ιT := ιT'
        κ := κ
        κ_mono := hκ
        cover := by
          rintro ⟨x, ⟨t, rfl⟩ | ⟨i, rfl⟩⟩
          · exact Or.inl ⟨t, rfl⟩
          · exact Or.inr ⟨i, rfl⟩
        base_iff := by
          intro t
          rw [← hbase t]
          constructor
          · rintro ⟨i, hi⟩
            exact ⟨i, congrArg Subtype.val hi⟩
          · rintro ⟨i, hi⟩
            exact ⟨i, Subtype.ext hi⟩
        base_col := fun i t ht h => hcol i t ht (congrArg Subtype.val h)
        comp := fun c col => by
          obtain ⟨φ⟩ := Classical.choose_spec (hcomp c col)
          exact ⟨({ toEquiv := Equiv.subtypeEquivRight (hiff c col), map_rel_iff' := Iff.rfl } :
            {i : I // e' i ∉ Set.range ιT' ∧ OrderAmalgam.cut ιT' (e' i) = c ∧ κ i = col} ≃o
              {i : I // e i ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e i) = c ∧ κ i = col}).trans φ⟩ }
    have hW₀ : ¬ W₀.plc.AgreeOnTerms E D W₀.plc' {t | Designated 𝒜 W₀.κ t} := by
      intro hag
      exact hbad (hag.along incl incl (fun i => rfl) (fun i => rfl) (fun a => rfl) (fun a => rfl))
    obtain ⟨v, hvw, W, hWbad, hWcard⟩ := hb _ ⟨W₀, hW₀⟩
    obtain ⟨hI, hL, hcomm, hT, hκI⟩ := infra_12_5_embed W W₀ hvw
    refine ⟨Set.range hI, mk_range_le.trans hWcard, fun hag => hWbad ?_⟩
    refine Placement.AgreeOnTerms.of_base_change hI (hL.trans incl) (hL.trans incl) ?_ ?_ ?_ ?_
      (Y₂ := {t | Designated 𝒜 κ t ∧ termSupport t ⊆ Set.range hI}) ?_ hag
    · intro i
      change incl (hL (W.e i)) = e (hI i)
      rw [hcomm]
      rfl
    · intro i
      change incl (hL (W.e i)) = e (hI i)
      rw [hcomm]
      rfl
    · intro a
      refine SupportTerm.ext_of_label_eq rfl fun k => ?_
      change incl (hL (W.ιT ((F.F.z a).pos k))) = ιT ((F.F.z a).pos k)
      rw [hT]
      rfl
    · intro a
      refine SupportTerm.ext_of_label_eq rfl fun k => ?_
      change incl (hL (W.ιT ((F.F.z' a).pos k))) = ιT ((F.F.z' a).pos k)
      rw [hT]
      rfl
    · intro t ht
      refine ⟨Designated.along hI (fun i => hκI i) ht, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact ⟨t.pos k, rfl⟩
  have infra_12_5_cat (K : AbstractElementaryClass.{u}) (D : StableDiagram K) :
      CategoricalUnbounded K := by
    refine ⟨fun κ => ⟨D.t (max κ aleph0), ?_, D.categoricity _ (le_max_right _ _)⟩⟩
    exact (le_max_left κ aleph0).trans
      (le_add_self.trans (D.above (max κ aleph0) (le_max_right _ _)).le)
  have infra_12_5_col_mono {J₀ : Type u} [LinearOrder J₀] {m : ℕ} {H : Fin m → Type u}
      [∀ i, LinearOrder (H i)] : Monotone (TiledTesting.tileCol (J₀ := J₀) (H := H)) := by
    intro x y hxy
    unfold TiledTesting.tileCol
    have ex : x = toLex (ofLex x) := rfl
    have ey : y = toLex (ofLex y) := rfl
    rcases hx : ofLex x with a | p <;> rcases hy : ofLex y with b | p' <;> rw [hx] at ex <;>
      rw [hy] at ey <;> subst ex <;> subst ey
    · simp
    · simp
    · simp at hxy
    · simp only [Sum.elim_inr]
      rw [Sum.Lex.toLex_le_toLex, Sum.lex_inr_inr] at hxy
      rw [Fin.succ_le_succ_iff]
      rcases (Sigma.Lex.le_def.mp hxy) with h | ⟨h, -⟩
      · exact h.le
      · exact h.le
  have infra_12_5_query_out (K : AbstractElementaryClass.{u}) (E : OrderPresentation K) (D : StableDiagram K)
      {J₀ : Type u} [LinearOrder J₀] [Nonempty J₀] {m : ℕ} (𝒜 : Finset (Finset (Fin m)))
      {H : Fin m → Type u} [∀ i, LinearOrder (H i)] {Istar : Type u} [LinearOrder Istar]
      [Nonempty Istar] (incl : TiledOrder J₀ H ↪o Istar) {α β : Type u} (σ τ : Cardinal.{u})
      (hσ : #α ≤ σ) (hτ : #β ≤ τ) (hσinf : aleph0 ≤ σ) (t s : α → SupportTerm E.lab E.arity Istar)
      (c : β → SupportTerm E.lab E.arity (TiledOrder J₀ H))
      (hag : ({ J := Istar, f := incl, z := Sum.elim t (fun b => SupportTerm.along incl (c b)) } :
          Placement E.lab E.arity (TiledOrder J₀ H) (α ⊕ β)).AgreeOnTerms E D ({ J := Istar, f := incl, z := Sum.elim s (fun b => SupportTerm.along incl (c b)) } :
          Placement E.lab E.arity (TiledOrder J₀ H) (α ⊕ β))
        {y | Designated (TiledTesting.designFam 𝒜) TiledTesting.tileCol y}) :
      ∀ (κ : Cardinal.{u}) (ι : Type u) (q : ι → Σ A : 𝒜, SupportTerm E.lab E.arity ↥(TiledOrder.part (J₀ := J₀) (H := H) A.1))
        (hquery : #((α ⊕ β) ⊕ ι) ≤ σ + τ + κ),
          SameNaturalDiagram K E D (σ + τ + κ) hquery
            (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl (c b)))
              (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl : _ ↪o Istar)) (q i).2))
            (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl (c b)))
              (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl : _ ↪o Istar)) (q i).2)) := by
    intro κ ι q hquery
    have hτ : aleph0 ≤ σ + τ + κ := hσinf.trans (le_self_add.trans le_self_add)
    refine hag (fun i => SupportTerm.along (OrderEmbedding.subtype _) (q i).2) (σ + τ + κ) hτ
      hquery ?_
    intro i
    refine ⟨(Set.univ, insert 0 (Fin.succ '' (↑(q i).1.1 : Set (Fin m)))),
      ⟨(q i).1.1, (q i).1.2, rfl⟩, trivial, fun k => ?_⟩
    have hk : ((q i).2.pos k).1 ∈ TiledOrder.part (J₀ := J₀) (H := H) (q i).1.1 :=
      ((q i).2.pos k).2
    change TiledTesting.tileCol ((q i).2.pos k).1 ∈ insert 0 (Fin.succ '' (↑(q i).1.1 : Set (Fin m)))
    revert hk
    generalize ((q i).2.pos k).1 = x
    intro hk
    rcases hxx : ofLex x with a | p
    · simp [TiledTesting.tileCol, hxx]
    · have h1 := hk p hxx
      simp [TiledTesting.tileCol, hxx, h1]
  have infra_12_5_query_in (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K] (E : OrderPresentation K) (D : StableDiagram K)
      {J₀ : Type u} [LinearOrder J₀] [Nonempty J₀] {m : ℕ} (𝒜 : Finset (Finset (Fin m)))
      {H : Fin m → Type u} [∀ i, LinearOrder (H i)] {Istar : Type u} [LinearOrder Istar]
      [Nonempty Istar] (incl : TiledOrder J₀ H ↪o Istar) {α β : Type u} (σ τ : Cardinal.{u})
      (hσ : #α ≤ σ) (hτ : #β ≤ τ) (hσinf : aleph0 ≤ σ) (t s : α → SupportTerm E.lab E.arity Istar)
      (c : β → SupportTerm E.lab E.arity (TiledOrder J₀ H)) (γ : Cardinal.{u})
      (hyp : ∀ (ι : Type u) (q : ι → Σ A : 𝒜, SupportTerm E.lab E.arity ↥(TiledOrder.part (J₀ := J₀) (H := H) A.1)) (hq : #ι ≤ γ) (hquery : #((α ⊕ β) ⊕ ι) ≤ σ + τ + γ),
          SameNaturalDiagram K E D (σ + τ + γ) hquery
            (Sum.elim (Sum.elim t (fun b => SupportTerm.along incl (c b)))
              (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl : _ ↪o Istar)) (q i).2))
            (Sum.elim (Sum.elim s (fun b => SupportTerm.along incl (c b)))
              (fun i => SupportTerm.along (((OrderEmbedding.subtype _).trans incl : _ ↪o Istar)) (q i).2)))
      (Y : Set (SupportTerm E.lab E.arity (TiledOrder J₀ H)))
      (hY : ∀ y ∈ Y, Designated (TiledTesting.designFam 𝒜) TiledTesting.tileCol y) (hYc : #Y ≤ γ) :
      ({ J := Istar, f := incl, z := Sum.elim t (fun b => SupportTerm.along incl (c b)) } :
          Placement E.lab E.arity (TiledOrder J₀ H) (α ⊕ β)).AgreeOnTerms E D ({ J := Istar, f := incl, z := Sum.elim s (fun b => SupportTerm.along incl (c b)) } :
          Placement E.lab E.arity (TiledOrder J₀ H) (α ⊕ β)) Y := by
    classical
    have hpart : ∀ y ∈ Y, ∃ A : 𝒜, termSupport y ⊆ TiledOrder.part (J₀ := J₀) (H := H) A.1 := by
      intro y hy
      obtain ⟨P, ⟨A, hA, rfl⟩, -, hk⟩ := hY y hy
      refine ⟨⟨A, hA⟩, ?_⟩
      rintro _ ⟨k, rfl⟩ p hp
      have h1 := hk k
      have hc : TiledTesting.tileCol (y.pos k) = (ofLex p).1.succ := by
        simp [TiledTesting.tileCol, hp]
      rw [hc] at h1
      rcases h1 with h1 | ⟨a, ha, h2⟩
      · exact absurd h1 (Fin.succ_ne_zero _)
      · rw [← Fin.succ_injective _ h2]
        exact ha
    let rep : ↥Y → Σ A : 𝒜, SupportTerm E.lab E.arity ↥(TiledOrder.part (J₀ := J₀) (H := H) A.1) :=
      fun y => ⟨Classical.choose (hpart y.1 y.2), y.1.pullback (OrderEmbedding.subtype _)
        (fun x hx => ⟨⟨x, Classical.choose_spec (hpart y.1 y.2) hx⟩, rfl⟩)⟩
    have hrep : ∀ y : ↥Y, SupportTerm.along (OrderEmbedding.subtype _) (rep y).2 = y.1 :=
      fun y => SupportTerm.along_pullback _ _
        (fun x hx => ⟨⟨x, Classical.choose_spec (hpart y.1 y.2) hx⟩, rfl⟩)
    have hinf : aleph0 ≤ σ + τ + γ := hσinf.trans (le_self_add.trans le_self_add)
    have hq0 : #((α ⊕ β) ⊕ ↥Y) ≤ σ + τ + γ := by
      rw [mk_sum, mk_sum, lift_id, lift_id, lift_id, lift_id]
      exact add_le_add (add_le_add hσ hτ) hYc
    have h0 := hyp ↥Y rep hYc hq0
    intro β' par τ' hτ' hj hpar
    have h1 := h0.relevel hinf hτ' hj (Sum.map id (fun b => (⟨par b, hpar b⟩ : ↥Y)))
    convert h1 using 1 <;> funext c <;> rcases c with a | b
    · rfl
    · exact (congrArg (SupportTerm.along incl) (hrep ⟨par b, hpar b⟩)).symm
    · rfl
    · exact (congrArg (SupportTerm.along incl) (hrep ⟨par b, hpar b⟩)).symm
  have infra_12_5_reduce {lab : Type u} {arity : lab → ℕ} {J₀ L : Type u} [LinearOrder J₀] [LinearOrder L] {m : ℕ} {H : Fin m → Type u}
      [∀ i, LinearOrder (H i)] [∀ i, WellFoundedLT (H i)]
      {α : Type u} {ζ : Cardinal.{u}} (hζ : aleph0 ≤ ζ) (hα : #α ≤ ζ) (hJ₀ : #J₀ ≤ ζ)
      (e : TiledOrder J₀ H ↪o L) (z z' : α → SupportTerm lab arity L) :
      ∃ (F : CFrozen lab arity ζ (m + 1)) (ιT : ↥F.F.T ↪o L) (ε : α ≃ ↥F.F.A),
        (∀ t, ιT t ∈ Set.range e ↔ t ∈ F.F.base) ∧
        (∀ (x : TiledOrder J₀ H) (t : ↥F.F.T) (ht : t ∈ F.F.base), e x = ιT t →
          TiledTesting.tileCol x = F.col ⟨t, ht⟩) ∧
        (∀ (c : LowerSet ↥F.F.T) (col : Fin (m + 1)), ∃ o : Ordinal.{u},
          Nonempty ({x : TiledOrder J₀ H // e x ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e x) = c ∧
            TiledTesting.tileCol x = col} ≃o (o.ToType ×ₗ ULift.{u} ℚ))) ∧
        (∀ a, SupportTerm.along ιT (F.F.z (ε a)) = z a) ∧
        ∀ a, SupportTerm.along ιT (F.F.z' (ε a)) = z' a := by
    classical
    let S : Set L := tupleSupport z ∪ tupleSupport z'
    have hS : #S ≤ ζ := (mk_union_le _ _).trans (add_le_of_le hζ
      ((mk_tupleSupport_le hα z).trans (max_le hζ le_rfl))
      ((mk_tupleSupport_le hα z').trans (max_le hζ le_rfl)))
    have hX : #(TiledTesting.frozenSet e S) ≤ ζ :=
      (infra_12_5_freeze_card e S).trans (max_le (max_le hS hJ₀) hζ)
    obtain ⟨F, ιT, ε, hrange, hbase, hcol, hz, hz'⟩ :=
      infra_12_5_freeze hζ hα e TiledTesting.tileCol z z' (TiledTesting.frozenSet e S)
        (fun x hx => Or.inl hx) hX
    exact ⟨F, ιT, ε, hbase, hcol, fun c col => infra_12_5_slot e S ιT hrange c col, hz, hz'⟩
  have infra_12_5_bound {K : AbstractElementaryClass.{u}} (E : OrderPresentation K)
      (D : StableDiagram K) :
      ∃ G : Cardinal.{u} → Cardinal.{u}, Monotone G ∧ (∀ ζ, aleph0 ≤ G ζ) ∧ (∀ ζ, #E.lab ≤ G ζ) ∧
        ∀ (m : ℕ) (𝒜 : Finset (Finset (Fin m))) (ζ : Cardinal.{u})
          (F : CFrozen E.lab E.arity ζ (m + 1)),
          let 𝒜 : Set (Set E.lab × Set (Fin (m + 1))) := TiledTesting.designFam 𝒜
          ∀ {I L : Type u} [LinearOrder I] [Nonempty I] [LinearOrder L] (κ : I → Fin (m + 1)),
        Monotone κ → ∀ (e : I ↪o L) (ιT : ↥F.F.T ↪o L),
        (∀ t, ιT t ∈ Set.range e ↔ t ∈ F.F.base) →
        (∀ (i : I) (t : ↥F.F.T) (ht : t ∈ F.F.base), e i = ιT t → κ i = F.col ⟨t, ht⟩) →
        (∀ (c : LowerSet ↥F.F.T) (col : Fin (m + 1)), ∃ o : Ordinal.{u},
          Nonempty ({i : I // e i ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e i) = c ∧ κ i = col} ≃o
            (o.ToType ×ₗ ULift.{u} ℚ))) →
        ¬ ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z a) } :
            Placement E.lab E.arity I ↥F.F.A).AgreeOnTerms E D
          { J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z' a) } {t | Designated 𝒜 κ t} →
        ∃ X : Set I, #X ≤ G ζ ∧
          ¬ ({ J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z a) } :
              Placement E.lab E.arity I ↥F.F.A).AgreeOnTerms E D
            { J := L, f := e, z := fun a => SupportTerm.along ιT (F.F.z' a) }
            {t | Designated 𝒜 κ t ∧ termSupport t ⊆ X} := by
    classical
    let bF : ∀ (m : ℕ) (𝒜 : Finset (Finset (Fin m))) (ζ : Cardinal.{u}),
        CFrozen E.lab E.arity ζ (m + 1) → Cardinal.{u} :=
      fun m 𝒜 ζ F => Classical.choose (infra_12_5_small E D (TiledTesting.designFam 𝒜) F)
    let bAt : (Σ m : ℕ, Finset (Finset (Fin m))) → Cardinal.{u} → Cardinal.{u} :=
      fun x ζ => ⨆ F : CFrozen E.lab E.arity ζ (x.1 + 1), bF x.1 x.2 ζ F
    let bD : Cardinal.{u} → Cardinal.{u} :=
      fun ζ => ⨆ x : (Σ m : ℕ, Finset (Finset (Fin m))), bAt x ζ
    refine ⟨fun ζ => max (max (sSup (bD '' Set.Iic ζ)) #E.lab) aleph0, ?_,
      fun ζ => le_max_right _ _, fun ζ => (le_max_right _ _).trans (le_max_left _ _), ?_⟩
    · intro σ τ h
      exact max_le_max (max_le_max (csSup_le_csSup (Cardinal.bddAbove_image _ bddAbove_Iic)
        ⟨_, Set.mem_image_of_mem _ (Set.mem_Iic.mpr le_rfl)⟩
        (Set.image_mono (Set.Iic_subset_Iic.mpr h))) le_rfl) le_rfl
    · intro m 𝒜 ζ F
      have hle : bF m 𝒜 ζ F ≤ max (max (sSup (bD '' Set.Iic ζ)) #E.lab) aleph0 := by
        have h1 : bF m 𝒜 ζ F ≤ bAt ⟨m, 𝒜⟩ ζ :=
          le_ciSup (f := fun F : CFrozen E.lab E.arity ζ (m + 1) => bF m 𝒜 ζ F)
            Cardinal.bddAbove_of_small F
        have h2 : bAt ⟨m, 𝒜⟩ ζ ≤ bD ζ :=
          le_ciSup (f := fun x => bAt x ζ) Cardinal.bddAbove_of_small ⟨m, 𝒜⟩
        have h3 : bD ζ ≤ sSup (bD '' Set.Iic ζ) :=
          le_csSup (Cardinal.bddAbove_image _ bddAbove_Iic)
            (Set.mem_image_of_mem _ (Set.mem_Iic.mpr le_rfl))
        exact h1.trans (h2.trans (h3.trans ((le_max_left _ _).trans (le_max_left _ _))))
      intro 𝒜' I L _ _ _ κ hκ e ιT hbase hcol hcomp hbad
      obtain ⟨X, hX, hXbad⟩ := Classical.choose_spec
        (infra_12_5_small E D (TiledTesting.designFam 𝒜) F) κ hκ e ιT hbase hcol hcomp hbad
      exact ⟨X, hX.trans hle, hXbad⟩
  -- Assembly (aec.tex 4734–4748): reduce the two candidates (with `c` retained) to a frozen
  -- record and a valid tiled configuration (`infra_12_5_reduce`), bound a disagreement by the
  -- uniform bound (`infra_12_5_bound`), and compare with the hypothesis (`infra_12_5_query_in`)
  -- and the conclusion (`infra_12_5_query_out`).
  classical
  intro J₀ _ _
  haveI : CategoricalUnbounded K := infra_12_5_cat K D
  obtain ⟨G, hGm, hG0, hGl, hG⟩ := infra_12_5_bound E D
  let ζ : Cardinal.{u} → Cardinal.{u} → Cardinal.{u} := fun σ τ => max (max (σ + τ) #J₀) aleph0
  refine ⟨fun σ τ => G (ζ σ τ), fun σ τ σ' τ' h1 h2 =>
      hGm (max_le_max (max_le_max (add_le_add h1 h2) le_rfl) le_rfl), Set.univ,
      ⟨subset_rfl, fun κ => ⟨κ, le_rfl, trivial⟩, ⟨fun _ _ _ => trivial⟩⟩, ?_⟩
  intro μ _ m 𝒜 H _ _ hJ Istar _ _ incl α β σ τ hσ hτ hσinf _ _ _ _ t s c hyp
  refine fun κ ι q hquery _ => infra_12_5_query_out K E D 𝒜 incl σ τ hσ hτ hσinf t s c ?_ κ ι q hquery
  by_contra hbad
  have hζ : aleph0 ≤ ζ σ τ := le_max_right _ _
  have hαζ : #(α ⊕ β) ≤ ζ σ τ := by
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add hσ hτ).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hJζ : #J₀ ≤ ζ σ τ := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨F, ιT, ε, hbase, hcol, hcomp, hz, hz'⟩ :=
    infra_12_5_reduce (lab := E.lab) (arity := E.arity) hζ hαζ hJζ incl
      (Sum.elim t (fun b => SupportTerm.along incl (c b)))
      (Sum.elim s (fun b => SupportTerm.along incl (c b)))
  have e1 : (fun a => SupportTerm.along ιT (F.F.z (ε a))) =
      Sum.elim t (fun b => SupportTerm.along incl (c b)) := funext hz
  have e2 : (fun a => SupportTerm.along ιT (F.F.z' (ε a))) =
      Sum.elim s (fun b => SupportTerm.along incl (c b)) := funext hz'
  have hQbad : ¬ ({ J := Istar, f := incl, z := fun a => SupportTerm.along ιT (F.F.z a) } :
        Placement E.lab E.arity (TiledOrder J₀ H) ↥F.F.A).AgreeOnTerms E D
      { J := Istar, f := incl, z := fun a => SupportTerm.along ιT (F.F.z' a) }
      {y | Designated (TiledTesting.designFam 𝒜) TiledTesting.tileCol y} := by
    intro hag
    have h := hag.reindex ε
    simp only [Placement.reindex, e1, e2] at h
    exact hbad h
  obtain ⟨X, hXc, hXbad⟩ := hG m 𝒜 (ζ σ τ) F TiledTesting.tileCol infra_12_5_col_mono incl ιT
    hbase hcol hcomp hQbad
  apply hXbad
  have hYc : #{y : SupportTerm E.lab E.arity (TiledOrder J₀ H) |
      Designated (TiledTesting.designFam 𝒜) TiledTesting.tileCol y ∧ termSupport y ⊆ X} ≤
      G (ζ σ τ) := by
    let f : ↥{y : SupportTerm E.lab E.arity (TiledOrder J₀ H) |
        Designated (TiledTesting.designFam 𝒜) TiledTesting.tileCol y ∧ termSupport y ⊆ X} →
        {y : SupportTerm E.lab E.arity (TiledOrder J₀ H) // termSupport y ⊆ X} :=
      fun y => ⟨y.1, y.2.2⟩
    have hf : Function.Injective f := fun a b h => by
      have h1 : (f a).1 = (f b).1 := congrArg (fun x => x.1) h
      exact Subtype.ext h1
    exact (Cardinal.mk_le_of_injective hf).trans
      ((mk_terms_le X).trans (max_le (max_le hXc (hGl _)) (hG0 _)))
  have hY := infra_12_5_query_in K E D 𝒜 incl σ τ hσ hτ hσinf t s c (G (ζ σ τ)) hyp
    {y | Designated (TiledTesting.designFam 𝒜) TiledTesting.tileCol y ∧ termSupport y ⊆ X}
    (fun y hy => hy.1) hYc
  have h := hY.reindex ε.symm
  have e1' : (fun a => (Sum.elim t (fun b => SupportTerm.along incl (c b))) (ε.symm a)) =
      fun a => SupportTerm.along ιT (F.F.z a) := by
    funext a
    rw [← hz, Equiv.apply_symm_apply]
  have e2' : (fun a => (Sum.elim s (fun b => SupportTerm.along incl (c b))) (ε.symm a)) =
      fun a => SupportTerm.along ιT (F.F.z' a) := by
    funext a
    rw [← hz', Equiv.apply_symm_apply]
  simp only [Placement.reindex, e1', e2'] at h
  exact h

end
end AEC
end

/-! ### From infra_12_5_remaining -/
section
/-!
# Hole tip `infra_12_5_remaining`

The testing bound of Lemma 12.5 on rationally tiled orders.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_5_remaining (K : AbstractElementaryClass.{u}) (E : OrderPresentation K)
    (D : StableDiagram K) : Lemma125Conclusion K E D :=
  infra_12_5_raw K E D

end
end AEC
end
