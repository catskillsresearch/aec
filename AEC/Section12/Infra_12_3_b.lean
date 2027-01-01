module

public import AEC.Section12.ResultsSupport
public import AEC.Section12.JointDiagram
public import AEC.Section10.ResultsSupport
public import AEC.Section12.Infra_12_2_s0
public import AEC.Section12.SplitLastAxis
public import AEC.Section11.GLObjectCode
public import AEC.Section12.StepOfShape
public import AEC.Section11.Results
public import AEC.Section11.Infra_11_5_a
public import AEC.Section12.UpperTree
public import AEC.Section12.Infra_12_3_a
public import AEC.Section11.Infra_11_10_s0_b_b
public import AEC.Section11.GLSchemeBase
public import AEC.Section11.Repiece
public import AEC.Section11.Claim1112Bounded
public import AEC.Section12.StrictTree
public import AEC.Section11.Infra_11_5_b
public import AEC.Section11.TiledRich
public import AEC.Section11.Claim1110Pos
public import AEC.Section11.Infra_11_9
public import AEC.Section11.Infra_11_10_s0_a
public import AEC.Section11.Infra_11_10_s1
public import AEC.Section12.BranchTree

@[expose] public section
/-! ### From infra_12_3_act_zero -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:49-50
- step: zero axes: the boundary is empty, so the only boundary list is empty; its diagrams in the two tops agree by pointed categoricity.
- excerpt: aec.tex 4676 "We prove the theorem by induction on the number of axes. At zero axes it is pointed categoricity."; 4680 "We may assume the top label is active."
- note: proved (Dec 15) from the zero-axis case of Theorem 12.2 (`infra_12_2_step_zero`, pointed categoricity): the strong top isomorphism compares the (empty) boundary lists.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the zero-axis instance of `infra_12_3_active` (the paper's splitting needs a last axis k, aec.tex 4682; at zero axes Lemma 12.3 is the comparison of the empty list, i.e. of the two tops).
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_3_fail_image_witness -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:145-147
- step: (b2) the image of a witnessing partition under a pointed system isomorphism (vertexwise strong K-isomorphisms commuting with the inclusions and the copies) is a witnessing partition; used for the e-images of the pieces of X⁻ in the lower layer of Y.
- excerpt: aec.tex 4710 "Transport the minus and plus extensions along this return isomorphism, using e on the plus base."; 4684 "The boundary prescription gives a full system isomorphism e: X⁻ ≃ X⁺"; 4360 (Lemma 11.4) "Replacing H_s by any basis of the same flat over its lower span".
- note: proved (Dec 15) from `GLObjectCode.imageWitnessEmb` (the image-witness lemma of Section 11, now stated for pointed system embeddings; `imageWitness` is its corollary). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_failing` (split into minus child, image witness, plus child, reindexing, failing lists and assembly); no hypothesis beyond `infra_12_3_up_failing`'s own.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_3_fail_minus -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:81-83
- step: (b1) the minus child: splitting off the last axis of X gives the pointed uniform lower layer X⁻, the pointed uniform upper layer Y⁻ and the layer arrow X⁻ → Y⁻, a step of shape Q whose complementary pieces are the upper pieces.
- excerpt: aec.tex 4682 "Split off the last axis k. The lower layer X⁻ and the upper layer Y⁻ form an arrow X⁻ → Y⁻ of G_L"; 4684 "The extension adds rank µ at a fixed upward closed Q ⊆ L and add no rank at the other labels. Call such a step a step of shape Q."; 4372 "put X_s = Z_s and Y_s = Z_{s∪{k}}".
- note: proved (Dec 15) from `infra_11_5_split` (Lemma 11.5 split); the complementary pieces are the upper pieces. Split (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_failing` (split into minus child, image witness, plus child, reindexing, failing lists and assembly); no hypothesis beyond `infra_12_3_up_failing`'s own.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_3_inactive -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:66-70
- step: top label inactive: every vertex is the vertex at its largest active lower label, contained in the largest active label u, so the prescribed map at u gives all comparisons.
- excerpt: aec.tex 4680 "If the top label is inactive, let u be the largest active label. It is a proper subset of the axis set, and the top vertex is $ X_{u}.$ Every vertex is the vertex at its largest active lower label, which is contained in u. Thus the map at u already gives all the comparisons in question."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): inactive-top case of `infra_12_3_above` (aec.tex 4680), as for `infra_12_2_succ_inactive`. Proof route: Corollary 10.10 (`infra_12_2_inactive_bij`) makes `X_{a(s)} → X_s` and `X_u → X_top` bijective above its threshold; every occurrence is moved to `X_u` along these bijections, the prescribed maps commute with the inclusions, and the bounded diagram is carried by the strong isomorphism `h_u` and by the strong inclusions into the tops.
- note: INTERPRETATION (Dec 15, restating an over-strong statement): the bound σ of the compared diagram is infinite (`hσinf`), as in Lemma 12.3 and `infra_12_3_above`; aec.tex 1745 (Proposition 4.2) "t(σ) > ℓ + σ a categoricity cardinal for every infinite σ" (bounded diagrams are only defined for infinite bounds), and 4696 "Choose an infinite cardinal σ < µ bounding the lengths of the lists." Proof: for n = 0 the top is the empty label, which is active; otherwise the lift of Theorem 12.2's inactive case (`infra_12_2_succ_inactive`, built from the map at u) is a strong isomorphism of the tops that carries each occurrence to its prescribed image, so the diagrams agree (Proposition 4.2, `of_strong`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_3_plus_face -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:153-167
- step: (d1) the lift at one proper face s of the plus child: given coherent pointed strong maps Y_t ≃ R'_t on the faces t ⊊ s extending b along the two steps, restrict both steps to the axes of s, glue each into an (|s|+1)-axis system (Lemma 11.5), and lift the induced boundary prescription by the induction hypothesis (|s|+1 ≤ m axes); its upper vertex gives Y_s ≃ R'_s.
- excerpt: aec.tex 4714 "It remains to extend (14) to the children; merely choosing arbitrary isomorphisms of the new worlds would not suffice. First do this for the plus child. Process all proper subsets s ⊊ a in increasing cardinality. Consider the restriction of the plus step to the axes s ∪ {k} and the corresponding restriction of R_i → R_{i+1}. On the base vertex, the prescribed map is (b_η)_s. On every other proper vertex it is either a restriction of that map or one of the upper maps already constructed at a proper subset of s. These maps commute on all indicated subfaces by construction. The restriction has at most n - 1 axes, so the induction hypothesis lifts this boundary prescription onto its upper vertex. This supplies the map at s, whether that vertex is active or repeated from a smaller active one. The resulting family is the required plus boundary map."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_plus` (split into the single-face lift, the induction over faces, and the assembly); no hypothesis beyond `infra_12_3_up_plus`'s own. Dec 15: split into `infra_12_3_pf_restrict` (restriction to the axes of s), `infra_12_3_pf_glue` (Lemma 11.5 glue), `infra_12_3_pf_boundary` (the boundary prescription), `infra_12_3_pf_readoff` (the upper vertex of the lift); this file is the assembly (REPAIR OF STUB DECOMPOSITION). The face s is the image of all axes under s.orderEmbOfFin; the two vertices are identified along the system's own inclusions (`GeometricSystem.leEquiv`), never by a cast.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The axes of a face s, in order, cover exactly s. -/
theorem faceAxes_map_univ {m : ℕ} (s : Finset (Fin m)) :
    (Finset.univ : Finset (Fin s.card)).map (s.orderEmbOfFin rfl).toEmbedding = s := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact Finset.orderEmbOfFin_mem s rfl j
  · intro hx
    have : x ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨j, rfl⟩ := this
    exact ⟨j, rfl⟩

/-- Every subface of a face s is the image of a set of its axes. -/
theorem faceAxes_exists_map {m : ℕ} {s t : Finset (Fin m)} (h : t ⊆ s) :
    ∃ t' : Finset (Fin s.card), t'.map (s.orderEmbOfFin rfl).toEmbedding = t := by
  refine ⟨Finset.univ.filter (fun j => s.orderEmbOfFin rfl j ∈ t), ?_⟩
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hx
    have : x ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact h hx
    obtain ⟨j, rfl⟩ := this
    exact ⟨j, hx, rfl⟩


end
end AEC
end

/-! ### From infra_12_3_ret_iso -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:142-150
- step: (c1) the return isomorphism: over a pointed uniform C receiving a pointed arrow g from X, a pointed isomorphism C ≃ X (vertexwise bijective) taking g(f) back to f, from bounded-tuple homogeneity of the working scheme G_L.
- excerpt: aec.tex 4708 "For each η ∈ i2, an isomorphism X⁻ ≃ C_η can be chosen to take f to f_η. Indeed arrows along the branch preserve its bounded diagram, and equality of bounded diagrams in the working scheme is implemented by an isomorphism. Transport the minus and plus extensions along this return isomorphism, using e on the plus base. They give children C_{η⌢0} and C_{η⌢1} over C_η, with opposite comparisons to f_η and with the given identification between their proper upper vertices."
- note: proved (Dec 15): X and C are realized as objects of G_L (`Gb.realize`); the map induced by g is a scheme arrow (`Gb.arrow_exists`, `Gb.permitted_iff`); `infra_11_10_tb_return_iso` (bounded-tuple homogeneity) gives a structural isomorphism back fixing the occurrences of f at the top vertex; read back as a pointed bijective system map (as in `infra_11_10_tb_transport`). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_return` (split into the return isomorphism and the transport of the children along it); no hypothesis beyond `infra_12_3_up_return`'s own.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_3_ret_transport -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:142-150
- step: (c2) transport of the children along the return isomorphism: precomposing the two child arrows with ψ : C ≃ X (re-piecing each child by the exchanged pieces, Lemma 11.4) gives children of C for the copy g(f) of f, with the same tests, identification and opposite comparisons.
- excerpt: aec.tex 4708 "For each η ∈ i2, an isomorphism X⁻ ≃ C_η can be chosen to take f to f_η. Indeed arrows along the branch preserve its bounded diagram, and equality of bounded diagrams in the working scheme is implemented by an isomorphism. Transport the minus and plus extensions along this return isomorphism, using e on the plus base. They give children C_{η⌢0} and C_{η⌢1} over C_η, with opposite comparisons to f_η and with the given identification between their proper upper vertices."; 4360 "Replacing H_s by any basis of the same flat over its lower span"
- note: proved (Dec 15): `imageWitnessEmb` (ψ-images of C's pieces) and `infra_11_10_tb_exchange` re-piece each child; the child arrows are precomposed with ψ, which returns g(f) to f, so tests, identification and opposite comparisons are those of the given children. Statement completed with `C.UniformAt µ` (REPAIR OF STUB DECOMPOSITION: the use in `infra_12_3_up_return` has it; needed for rank µ at the labels outside Q). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_return` (split into the return isomorphism and the transport of the children along it); no hypothesis beyond `infra_12_3_up_return`'s own. INTERPRETATION: ψ need not carry the named pieces of C onto those of X, so each transported child is the old child re-pieced by the ψ-images of C's pieces together with its complementary pieces over X (Lemma 11.4 exchange, as in `infra_11_10_tb_transport`).
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_3_tree_limit -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:172-178
- step: (t2) a limit level ℓ (ℓ.card < µ) over a stage of strict height ℓ: unions along each branch and in the reference chain (the chain-union property over Iio ℓ), with the union of the boundary maps (well defined by commutation and injectivity, onto by the cover clause); no reference step or test is needed at a limit.
- excerpt: aec.tex 4716 "At a limit i ≤ ϵ, take unions along each branch and in the reference chain. The lower-dimensional working scheme has the chain and common-upper-bound properties, and these unions have size µ. The coherent boundary maps have unions which are onto the reference boundary: each previous reference vertex was already the image of the corresponding branch vertex. Thus the invariant persists."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_tree` (t0 stages `StrictTree` in Section12/StrictTree.lean; t1 successor top level `infra_12_3_tree_succ`; t2 limit top level `infra_12_3_tree_limit`; t3 recursion: root `infra_12_3_tree_root`, adding a top level `infra_12_3_tree_extend`, unions of chains of stages `infra_12_3_tree_union`, Zorn `infra_12_3_tree_zorn`; t4 reading the stage of strict height succ ϵ as a BranchTree `infra_12_3_tree_out`, and the assembly); no hypothesis beyond `infra_12_3_up_tree`'s own. Split (Dec 15, REPAIR OF STUB DECOMPOSITION) into `infra_12_3_tree_limit_face` (union of a coherent family of isomorphisms on one face), `infra_12_3_tree_limit_bunion` (the union of the boundary maps, a prescribed boundary isomorphism), `infra_12_3_tree_limit_branch` (the union along each branch) and `infra_12_3_tree_limit_ref` (the union of the reference chain), with this assembly: the levels below ℓ are indexed by ℓ.ToType (in the systems' universe; Set.Iio ℓ is not) through `limIdx` (StrictTree.lean); the inclusion of level i into a union is the stage inclusion into level `limIdx (ToType.mk ⟨i, _⟩)` followed by the union arrow, so no casts are needed; the copy of f is the image of the root copy; the reference step and the tests are vacuous since a limit is not a successor.
-/

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false


end
end AEC
end

/-! ### From infra_12_3_tree_root -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:135-136
- step: (t3a) the root stage of strict height 1: C_∅ = R_0 = X⁻ with the copy f and the identity boundary map.
- excerpt: aec.tex 4706 "Start with C_∅ = R_0 = X⁻ and the identity boundary map. Suppose the objects at level i have been constructed."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_tree` (t0 stages `StrictTree` in Section12/StrictTree.lean; t1 successor top level `infra_12_3_tree_succ`; t2 limit top level `infra_12_3_tree_limit`; t3 recursion: root `infra_12_3_tree_root`, adding a top level `infra_12_3_tree_extend`, unions of chains of stages `infra_12_3_tree_union`, Zorn `infra_12_3_tree_zorn`; t4 reading the stage of strict height succ ϵ as a BranchTree `infra_12_3_tree_out`, and the assembly); no hypothesis beyond `infra_12_3_up_tree`'s own.
-/

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

/-- The identity prescribed boundary isomorphism of a system (aec.tex 4706 "the identity boundary
map"). -/
def PrescribedBoundaryIso.refl {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) : PrescribedBoundaryIso K X X where
  onFace s _ := FirstOrder.Language.Equiv.refl K.τ (X.vertex s).carrier
  onFace_strong s _ := by simpa using K.strong_refl (X.vertex s) (X.inK s)
  comm _ _ _ _ _ := by ext x; rfl


end
end AEC
end

/-! ### From infra_12_3_tree_succ -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:136-140
- step: (t1) the successor level i+1 over a stage of strict height i+1: the reference step R_i → R_{i+1} is the minus child of the return transport over R_i (arrow from X⁻ = R_0); the two children of each C_η are the return transport over C_η (arrow from C_∅ = X⁻); their boundary maps onto ∂R_{i+1} come from the plus-child boundary extension; the upper test and the opposite comparisons are those of the children.
- excerpt: aec.tex 4706 "Choose a reference step R_i → R_{i+1} of shape Q. Such a step exists: categoricity of G_L identifies R_i with X⁻, and we transport the given extension X⁻ → Y⁻ along that identification."; aec.tex 4710 "For each η ∈ 2, an isomorphism X⁻ ≃ C_η can be chosen to take f to f_η. ... Transport the minus and plus extensions along this return isomorphism, using e on the plus base. They give children ... over C_η, with opposite comparisons to f_η and with the given identification between their proper upper vertices."; 4714 "It remains to extend (14) to the children; merely choosing arbitrary isomorphisms of the new worlds would not suffice."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_tree` (t0 stages `StrictTree` in Section12/StrictTree.lean; t1 successor top level `infra_12_3_tree_succ`; t2 limit top level `infra_12_3_tree_limit`; t3 recursion: root `infra_12_3_tree_root`, adding a top level `infra_12_3_tree_extend`, unions of chains of stages `infra_12_3_tree_union`, Zorn `infra_12_3_tree_zorn`; t4 reading the stage of strict height succ ϵ as a BranchTree `infra_12_3_tree_out`, and the assembly); no hypothesis beyond `infra_12_3_up_tree`'s own. Split (Dec 15, REPAIR OF STUB DECOMPOSITION) into `infra_12_3_tree_succ_ref` (the reference step), `infra_12_3_tree_succ_children` (the children of each branch world for its copy of f) and this assembly (inclusions by composition, boundary maps from the plus-child boundary extension, the test and its opposite comparisons transported along the node identity (η⌢c)↾i = η, (η⌢c)(i) = c by congrArg).
-/

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

/-- Arrows with the same vertex maps are equal. -/
theorem GeometricArrow.ext_onVertex' {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} {g g' : GeometricArrow K X Y}
    (h : ∀ t x, g.onVertex t x = g'.onVertex t x) : g = g' := by
  obtain ⟨o, _, _, _, _⟩ := g
  obtain ⟨o', _, _, _, _⟩ := g'
  obtain rfl : o = o' := funext fun t => FirstOrder.Language.Embedding.ext (h t)
  rfl

/-- A composite of pointed arrows is pointed. -/
theorem GeometricArrow.IsPointed.compArrow' {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
    {n : ℕ} {L : Set (Finset (Fin n))} {X Y Z : GeometricSystem K n L} {PX : X.IsPointed D}
    {PY : Y.IsPointed D} {PZ : Z.IsPointed D} {g : GeometricArrow K X Y} {h : GeometricArrow K Y Z}
    (hg : g.IsPointed PX PY) (hh : h.IsPointed PY PZ) : (g.compArrow h).IsPointed PX PZ := by
  intro t
  rw [GeometricArrow.compArrow_onVertex, FirstOrder.Language.Embedding.comp_assoc, hg t, hh t]


end
end AEC
end

/-! ### From infra_12_3_up_limit -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:172-177
- step: (e) limit stage: a coherent chain of fewer than µ pointed systems uniform at µ in G_L on a has a pointed union uniform at µ (chain property of the working scheme, Lemma 11.5).
- excerpt: aec.tex 4716 "At a limit i ≤ ϵ, take unions along each branch and in the reference chain. The lower-dimensional working scheme has the chain and common-upper-bound properties, and these unions have size µ. The coherent boundary maps have unions which are onto the reference boundary: each previous reference vertex was already the image of the corresponding branch vertex."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of its file note). The union of the coherent boundary maps is built from these unions in `infra_12_3_up_tree`.
- note: proved (Dec 15): the union of Lemma 11.5 (`infra_11_5_union_system_inf`, pieces the unions of the images of the pieces), whose cocone maps carry pieces into pieces and so are geometric arrows (`PointedSystemEmb.toGeometricArrow`), as in `infra_11_10_tb_limit`. INTERPRETATION (Dec 15): `ChainUnionAt` is stated for any well-ordered index type of size below µ (the stages i < ℓ are reindexed by `ℓ.ToType` in the tree).
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_3_up_scale -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:78-80
- step: (a) levels and scale: the working scheme G_L on a (categoricity by Theorem 11.9, working package by Proposition 11.7) with its presentation, at strong-limit levels; for every infinite σ < µ a scale χ < µ with χ^σ = χ above the template labels, and ϵ least with 2^ϵ > χ, 2^ϵ < µ.
- excerpt: aec.tex 4692 "Its categoricity is supplied by Theorem 11.9; after refining the levels, Proposition 11.7 supplies its working package."; 4696 "Choose an infinite cardinal σ < µ bounding the lengths of the lists. Enlarge a cardinal χ < µ so that χ^σ = χ, it bounds the relevant labels and parameter-orbit constants, so that Lemma 6.1 gives at most χ orbits of σ-lists over χ parameters. Choose µ closed far enough that all the following tree costs are below it. Let ϵ be the least infinite cardinal with 2^ϵ > χ."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of its file note). INTERPRETATION: the scale is `TreeScale` of Claim 11.10 (same choice, aec.tex 4490); "closed far enough" is a strong limit in an eligible subclass of the scheme's levels.
- note: proved (Dec 15): `infra_11_9_remaining` (Theorem 11.9) with `infra_11_9_sc_root_iso` gives `GLCategoricalAt` (`infra_11_9_sc_categorical`); `proposition_11_7` gives the working package and the faces (`GLSchemeBase`); levels are the strong limits of its eligible class above the template labels (`infra_11_10_strong_part`); the scale is `exists_treeScale_of_strongLimit`.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_3_vertex_card -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:7-9
- step: every vertex of a pointed system uniform at a level µ above the Corollary 10.10 threshold has cardinality µ: its points are spanned by finitely many independent pieces of size µ, and rank equals size.
- excerpt: aec.tex 4660 "Unless otherwise stated, every active basis piece in this section has cardinality equal to the uniform level µ."; 4700 "All these objects have level µ."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): internal lemma for `infra_12_3_act_lower` (the comparison passes through the lower top, which needs the same size bound as the top). Generalizes `infra_11_10_zero_card` (zero axes) to any number of axes by the same Corollary 10.10 rank argument, with the spanning set the union of the piece images below t (`GeometricSystem.lower`).
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_vertex_card (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) :
    ∃ lam : Cardinal.{u}, ∀ {n : ℕ} {L : Set (Finset (Fin n))} (μ : Cardinal.{u}), lam < μ →
      ∀ (Y : GeometricSystem K n L), Y.IsPointed D → Y.UniformAt μ →
        ∀ t, Model.card (Y.vertex t) = μ := by
  classical
  obtain ⟨lam, hlam0, -, -, hrank⟩ := corollary_10_10 K D hD hD0 hls0
  refine ⟨max lam ℵ₀, ?_⟩
  intro n L μ hμ Y PY hY t
  have hlamμ : lam < μ := (le_max_left _ _).trans_lt hμ
  have hμω : ℵ₀ ≤ μ := ((le_max_right _ _).trans_lt hμ).le
  have hμ0 : D.lam0 ≤ μ := hlam0.le.trans hlamμ.le
  have hcard : ∀ t, D.lam0 ≤ Model.card (Y.vertex t) := infra_11_5_card_vertex Y.admissible hY hμ0
  let M : PointedModel K D := ⟨Y.vertex t, PY.copy t, PY.copy_strong _, PY.copy_delta _⟩
  set B : Set (Y.vertex t).carrier := Y.lower t with hB
  have hpc : ∀ s (hs : s ∈ L), #(Y.piece s hs) = μ := fun s hs => (Y.piece_card _ hs).trans (hY.2 _ hs)
  have hL0 : (∅ : Finset (Fin n)) ∈ L := Y.admissible.empty_mem
  have hge : μ ≤ #B := by
    rw [← hpc ∅ hL0, ← Cardinal.mk_image_eq (Y.le (Finset.empty_subset t)).injective]
    refine Cardinal.mk_le_mk_of_subset ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨∅, hL0, Finset.empty_subset t, z, hz, rfl⟩
  have hle : #B ≤ μ := by
    let ι := {s : Finset (Fin n) // s ∈ L ∧ s ⊆ t}
    let g : (Σ p : ι, Y.piece p.1 p.2.1) → (Y.vertex t).carrier := fun x => Y.le x.1.2.2 x.2.1
    have hBg : B ⊆ Set.range g := by
      rintro _ ⟨s, hs, hst, z, hz, rfl⟩
      exact ⟨⟨⟨s, hs, hst⟩, ⟨z, hz⟩⟩, rfl⟩
    refine (Cardinal.mk_le_mk_of_subset hBg).trans (Cardinal.mk_range_le.trans ?_)
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ => μ) fun p => (hpc _ _).le).trans ?_
    rw [Cardinal.sum_const, Cardinal.lift_uzero]
    have hfin : Cardinal.lift.{u} #ι ≤ μ :=
      (Cardinal.lift_le_aleph0.2 (Cardinal.mk_le_aleph0 (α := ι))).trans hμω
    exact (mul_le_mul_left hfin μ).trans (Cardinal.mul_eq_self hμω).le
  have hBμ : #B = μ := le_antisymm hle hge
  have hind : ∀ F : Set M.M.carrier, F.Finite → F ⊆ B → pointIndep D M.M M.copy F := by
    intro F hF hFs
    refine (PY.indep_eq t F).1 ((infra_11_5_indep_le K D hD hls0 PY hcard (Finset.subset_univ t) F).2
      ((PY.indep_eq _ _).2 (PY.piece_indep _ (hF.image _) ?_)))
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hst, z, hz, rfl⟩ := hFs hx
    exact ⟨s, hs, z, hz, (infra_11_5_le_le Y hst (Finset.subset_univ t) _ z).symm⟩
  have hspan : {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) B := by
    have h := Y.span_lower t
    rw [PY.inP_eq] at h
    have hI : Y.indep t = pointIndep D M.M M.copy := funext fun S => propext (PY.indep_eq _ S)
    rw [hI] at h
    exact h
  have hMμ : μ ≤ Model.card M.M := hBμ ▸ Cardinal.mk_set_le _
  have := hrank M (Y.inK _) (lt_of_lt_of_le hlamμ hMμ) _ hind hspan
  exact this.symm.trans hBμ

end
end AEC
end

/-! ### From infra_12_3_fail_plus -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:83-84
- step: (b3) the plus child: Y's upper layer, re-pieced by the images of the pieces of X⁻ under e followed by Y's layer map, together with Y's upper pieces, is pointed and uniform, and X⁻ →e X⁺ → Y⁺ is a pointed step of shape Q into it.
- excerpt: aec.tex 4684 "The boundary prescription gives a full system isomorphism e: X⁻ ≃ X⁺"; 4710 "using e on the plus base"; 4494 "Extend chosen basis pieces at every step"; 4360 "Replacing H_s by any basis of the same flat over its lower span".
- note: proved (Dec 15) from `infra_11_5_split` (Lemma 11.5 split of Y), `infra_12_3_fail_image_witness` (e-images of X⁻'s pieces) and `infra_11_10_tb_exchange` (Lemma 11.4 exchange). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_failing` (split into minus child, image witness, plus child, reindexing, failing lists and assembly); no hypothesis beyond `infra_12_3_up_failing`'s own. INTERPRETATION: e need not carry the named pieces of X⁻ to those of Y's lower layer, so the plus child is Y⁺ with the exchanged pieces (Lemma 11.4, 4360); its vertices and inclusions are Y⁺'s.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_3_plus_family -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:153-167
- step: (d2) the plus boundary map: processing the proper faces in increasing cardinality with the single-face lift gives a pointed prescribed boundary isomorphism ∂Y ≃ ∂R' extending b along the two steps.
- excerpt: aec.tex 4714 "It remains to extend (14) to the children; merely choosing arbitrary isomorphisms of the new worlds would not suffice. First do this for the plus child. Process all proper subsets s ⊊ a in increasing cardinality. Consider the restriction of the plus step to the axes s ∪ {k} and the corresponding restriction of R_i → R_{i+1}. On the base vertex, the prescribed map is (b_η)_s. On every other proper vertex it is either a restriction of that map or one of the upper maps already constructed at a proper subset of s. These maps commute on all indicated subfaces by construction. The restriction has at most n - 1 axes, so the induction hypothesis lifts this boundary prescription onto its upper vertex. This supplies the map at s, whether that vertex is active or repeated from a smaller active one. The resulting family is the required plus boundary map."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_plus` (split into the single-face lift, the induction over faces, and the assembly); no hypothesis beyond `infra_12_3_up_plus`'s own.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_3_up_return -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:142-150
- step: (c) successor stage: over a branch world C receiving an arrow from X⁻ (taking f to f_η), a return isomorphism X⁻ ≃ C taking f to f_η, and the minus and plus extensions transported along it: children of C with opposite comparisons to f_η and the given identification of their proper upper vertices.
- excerpt: aec.tex 4708 "For each η ∈ i2, an isomorphism X⁻ ≃ C_η can be chosen to take f to f_η. Indeed arrows along the branch preserve its bounded diagram, and equality of bounded diagrams in the working scheme is implemented by an isomorphism. Transport the minus and plus extensions along this return isomorphism, using e on the plus base. They give children C_{η⌢0} and C_{η⌢1} over C_η, with opposite comparisons to f_η and with the given identification between their proper upper vertices."; 4706 "Choose a reference step R_i → R_{i+1} of shape Q. Such a step exists: categoricity of G_L identifies R_i with X⁻, and we transport the given extension X⁻ → Y⁻ along that identification."
- note: assembly proved (Dec 15) from `infra_12_3_ret_iso` (return isomorphism) and `infra_12_3_ret_transport` (transport of the children). REPAIR OF STUB DECOMPOSITION (Dec 15, restated): now takes the working scheme W, its package and the G_L base Gb of `infra_12_3_up_scale` (the return isomorphism is homogeneity in that scheme, 4708), and asks the level µ to be eligible for W; its use in `infra_12_3_act_upper` passes them. Originally a piece of `infra_12_3_act_upper` (split (a)–(h) of its file note). The reference step R_i → R_{i+1} (4706) is the minus child of this transport over R_i, so it needs no separate node.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_up_return (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    (SD : StabilizedTypeDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} (hL : Admissible m L)
    (hQ : Q ⊆ L) (hup : UpwardClosed L Q)
    (W : WorkingScheme K (glShape m)) (hpack : IsWorkingPackage W) (Gb : GLSchemeBase W D m L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T, μ ∈ W.eligible →
      ∀ {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D), X.UniformAt μ →
        ∀ (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f),
          #α < μ → ReturnTransport D SD Q μ PX f ch0 := by
  have infra_12_3_ret_iso {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K]
      {D : MinimalTypeData K} (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {m : ℕ}
      {L : Set (Finset (Fin m))} (W : WorkingScheme K (glShape m)) (Gb : GLSchemeBase W D m L)
      {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) {α : Type u} {X C : GeometricSystem K m L}
      (PX : X.IsPointed D) (PC : C.IsPointed D) (hX : X.UniformAt μ) (hC : C.UniformAt μ)
      (g : GeometricArrow K X C) (hg : g.IsPointed PX PC)
      (f : α → (X.vertex Finset.univ).carrier) (hα : #α < μ) :
      ∃ ψ : PointedSystemEmb PC PX, (∀ t, Function.Bijective (ψ.onVertex t)) ∧
        ∀ a, ψ.onVertex Finset.univ (g.onVertex Finset.univ (f a)) = f a := by
    classical
    -- realize X and C as objects of the working scheme (aec.tex 4332, 4428)
    obtain ⟨Xh, φX, hφXp, hφXb, hφXpc⟩ := Gb.realize μ hμ X PX hX
    obtain ⟨Ch, φC, hφCp, hφCb, hφCpc⟩ := Gb.realize μ hμ C PC hC
    obtain ⟨ψX, hψXb, hψXpc, hψφ, hφψ⟩ := GeometricArrow.exists_inverse φX hφXb hφXpc
    have hψXp : ∀ t a, ψX.onVertex t ((Gb.P Xh).copy t a) = PX.copy t a := fun t a => by
      rw [← show φX.onVertex t (PX.copy t a) = (Gb.P Xh).copy t a from
        DFunLike.congr_fun (hφXp t) a, hψφ]
    -- the pointed map Xh → Ch induced by g
    let m1 : PointedSystemMap (Gb.P Xh) (Gb.P Ch) :=
      { onVertex := fun t => (φC.onVertex t).comp ((g.onVertex t).comp (ψX.onVertex t))
        onVertex_strong := fun t => K.strong_trans _ _
          (K.strong_trans _ _ (ψX.onVertex_strong t) (g.onVertex_strong t)) (φC.onVertex_strong t)
        comm := fun {s t} hst => by
          ext x
          show φC.onVertex t (g.onVertex t (ψX.onVertex t ((Gb.G Xh).le hst x))) =
            (Gb.G Ch).le hst (φC.onVertex s (g.onVertex s (ψX.onVertex s x)))
          rw [show ψX.onVertex t ((Gb.G Xh).le hst x) = X.le hst (ψX.onVertex s x) from
              DFunLike.congr_fun (ψX.comm hst) x,
            show g.onVertex t (X.le hst (ψX.onVertex s x)) = C.le hst (g.onVertex s (ψX.onVertex s x))
              from DFunLike.congr_fun (g.comm hst) _]
          exact DFunLike.congr_fun (φC.comm hst) _
        pointed := fun t => by
          ext a
          show φC.onVertex t (g.onVertex t (ψX.onVertex t ((Gb.P Xh).copy t a))) = (Gb.P Ch).copy t a
          rw [hψXp, show g.onVertex t (PX.copy t a) = PC.copy t a from DFunLike.congr_fun (hg t) a]
          exact DFunLike.congr_fun (hφCp t) a
        extends_witness := ⟨(Gb.G Xh).piece, (Gb.G Ch).piece, (Gb.P Xh).piece_witnessing,
          (Gb.P Ch).piece_witnessing, fun s hs => by
            rintro _ ⟨x, hx, rfl⟩
            rw [← hφCpc s hs]
            refine ⟨g.onVertex s (ψX.onVertex s x), g.extends_piece s hs ⟨_, ?_, rfl⟩, rfl⟩
            rw [← hψXpc s hs]; exact ⟨x, hx, rfl⟩⟩ }
    obtain ⟨sf, hag⟩ := Gb.arrow_exists μ μ hμ hμ Xh Ch m1
    have hsf : W.permitted (X := Xh) (Y := Ch) sf := (Gb.permitted_iff μ μ hμ hμ Xh Ch sf).2 ⟨m1, hag⟩
    -- the list f as occurrences at the top vertex of Xh
    let v0 := (Gb.F Xh).vertex.symm Finset.univ
    have hv0 : (Gb.F Xh).vertex v0 = Finset.univ := (Gb.F Xh).vertex.apply_symm_apply _
    let f' : α → Occurrence K (glShape m) (W.asSystem hμ Xh) := fun a =>
      ⟨v0, ((Gb.F Xh).carrier v0).symm (castCarrier hv0.symm (φX.onVertex Finset.univ (f a)))⟩
    -- the return isomorphism (aec.tex 4708; Claim 11.10's bounded-tuple homogeneity)
    obtain ⟨d, hdi, hdf⟩ := infra_11_10_tb_return_iso W sf hsf f' hα
    have hdp : W.permitted (X := Ch) (Y := Xh) d := W.structural_iso Ch Xh d hdi
    have hdb := W.isStructIso_bijective Ch Xh d hdi
    obtain ⟨dP, hdag⟩ := (Gb.permitted_iff μ μ hμ hμ Ch Xh d).1 hdp
    have hcb : ∀ {Z : GeometricSystem K m L} {s t : Finset (Fin m)} (h : s = t),
        Function.Bijective (castCarrier (Y := Z) h) := by
      intro Z s t h; subst h; exact ⟨fun a b hab => hab, fun y => ⟨y, rfl⟩⟩
    have hdPb : ∀ t, Function.Bijective (dP.onVertex t) := by
      intro t
      obtain ⟨v, rfl⟩ := (Gb.F Ch).vertex.surjective t
      obtain ⟨h1, e1⟩ := hdag v
      have hcomp : (castCarrier h1 ∘ dP.onVertex ((Gb.F Ch).vertex v)) ∘ ((Gb.F Ch).carrier v) =
          ((Gb.F Xh).carrier v) ∘ d.onVertex v := by
        funext x; exact (e1 x).symm
      have hb : Function.Bijective (((Gb.F Xh).carrier v) ∘ d.onVertex v) :=
        ((Gb.F Xh).carrier v).bijective.comp (hdb v)
      rw [← hcomp, Function.Bijective.of_comp_iff _ ((Gb.F Ch).carrier v).bijective,
        Function.Bijective.of_comp_iff' (hcb h1)] at hb
      exact hb
    -- dP undoes m1 on the list
    have hret : ∀ a, dP.onVertex Finset.univ (m1.onVertex Finset.univ
        (φX.onVertex Finset.univ (f a))) = φX.onVertex Finset.univ (f a) := by
      intro a
      obtain ⟨h1, e1⟩ := hag v0
      obtain ⟨h2, e2⟩ := hdag v0
      have hd := hdf a
      simp only [SystemArrow.mapOcc, f', Sigma.mk.inj_iff, heq_eq_eq, true_and] at hd
      have hx0 := congrArg ((Gb.F Xh).carrier v0) hd
      have hx := (congrArg (fun z => castCarrier h2 (dP.onVertex _ z)) (e1 _)).symm.trans
        ((e2 _).symm.trans hx0)
      have key : ∀ (a' b : Finset (Fin m)) (k1 : Finset.univ = a') (k2 : a' = b) (k3 : b = a')
          (y : ((Gb.G Xh).vertex Finset.univ).carrier) (z : ((Gb.G Xh).vertex a').carrier),
          z = castCarrier k1 y →
          castCarrier k3 (dP.onVertex b (castCarrier k2 (m1.onVertex a' z))) = z →
            dP.onVertex Finset.univ (m1.onVertex Finset.univ y) = y := by
        intro a' b k1 k2 k3 y z hz hy
        subst hz; subst k1; subst k2
        exact hy
      exact key _ _ hv0.symm h1 h2 _ _ (Equiv.apply_symm_apply _ _) hx
    let ψE : PointedSystemEmb PC PX :=
      { onVertex := fun t => (ψX.onVertex t).comp ((dP.onVertex t).comp (φC.onVertex t))
        onVertex_strong := fun t => K.strong_trans _ _
          (K.strong_trans _ _ (φC.onVertex_strong t) (dP.onVertex_strong t)) (ψX.onVertex_strong t)
        comm := fun {s t} hst => by
          ext x
          show ψX.onVertex t (dP.onVertex t (φC.onVertex t (C.le hst x))) =
            X.le hst (ψX.onVertex s (dP.onVertex s (φC.onVertex s x)))
          rw [show φC.onVertex t (C.le hst x) = (Gb.G Ch).le hst (φC.onVertex s x) from
              DFunLike.congr_fun (φC.comm hst) x,
            show dP.onVertex t ((Gb.G Ch).le hst (φC.onVertex s x)) =
              (Gb.G Xh).le hst (dP.onVertex s (φC.onVertex s x)) from
              DFunLike.congr_fun (dP.comm hst) _]
          exact DFunLike.congr_fun (ψX.comm hst) _
        pointed := fun t => by
          ext a
          show ψX.onVertex t (dP.onVertex t (φC.onVertex t (PC.copy t a))) = PX.copy t a
          rw [show φC.onVertex t (PC.copy t a) = (Gb.P Ch).copy t a from
              DFunLike.congr_fun (hφCp t) a,
            show dP.onVertex t ((Gb.P Ch).copy t a) = (Gb.P Xh).copy t a from
              DFunLike.congr_fun (dP.pointed t) a]
          exact hψXp t a }
    refine ⟨ψE, fun t => (hψXb t).comp ((hdPb t).comp (hφCb t)), fun a => ?_⟩
    show ψX.onVertex _ (dP.onVertex _ (φC.onVertex _ (g.onVertex _ (f a)))) = f a
    have hm : m1.onVertex Finset.univ (φX.onVertex Finset.univ (f a)) =
        φC.onVertex _ (g.onVertex _ (f a)) := by
      show φC.onVertex _ (g.onVertex _ (ψX.onVertex _ (φX.onVertex _ (f a)))) = _
      rw [hψφ]
    rw [← hm, hret, hψφ]
  have infra_12_3_ret_transport (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      {D : MinimalTypeData K} (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) (SD : StabilizedTypeDiagram K)
      {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) {α β : Type u}
      {X C : GeometricSystem K m L} {PX : X.IsPointed D} {PC : C.IsPointed D} (hC : C.UniformAt μ)
      (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f)
      (g : GeometricArrow K X C) (ψ : PointedSystemEmb PC PX)
      (hψb : ∀ t, Function.Bijective (ψ.onVertex t))
      (hψf : ∀ a, ψ.onVertex Finset.univ (g.onVertex Finset.univ (f a)) = f a) :
      Nonempty (BranchChildren D SD Q μ β PC (fun a => g.onVertex Finset.univ (f a))) := by
    classical
    have hcC : C.LargeVertices D := fun t => by
      rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PC.copy t).injective
    have hR : X.IsWitnessingPartition (fun s hs => ψ.onVertex s '' C.piece s hs) :=
      GLObjectCode.imageWitnessEmb hD hls0 hcC ψ hψb PC.piece_witnessing
    let ex : ∀ c, ∀ s, s ∈ L → Set ((ch0.child c).vertex s).carrier := fun c s hs =>
      (ch0.child c).piece s hs \ (ch0.inc c).onVertex s '' X.piece s hs
    have hpe : ∀ c, IsPieceExtension (ch0.inc c) (ex c) := fun c s hs =>
      ⟨Set.disjoint_sdiff_right, Set.union_sdiff_cancel ((ch0.inc c).extends_piece s hs)⟩
    have hex := fun c => infra_11_10_tb_exchange K hD hls0 PX (ch0.P c) (ch0.inc c)
      (ch0.inc_pointed c) (ex c) (hpe c) _ hR
    let N : ∀ c, ∀ s, s ∈ L → Set ((ch0.child c).vertex s).carrier := fun c s hs =>
      (ch0.inc c).onVertex s '' (ψ.onVertex s '' C.piece s hs) ∪ ex c s hs
    let child' : Bool → GeometricSystem K m L := fun c => (ch0.child c).repiece (N c)
    let P' : ∀ c, (child' c).IsPointed D := fun c => (ch0.P c).repiece (N c) (hex c).1
    let incE : ∀ c, PointedSystemEmb PC (P' c) := fun c =>
      { onVertex := fun t => ((ch0.inc c).onVertex t).comp (ψ.onVertex t)
        onVertex_strong := fun t =>
          K.strong_trans _ _ (ψ.onVertex_strong t) ((ch0.inc c).onVertex_strong t)
        comm := fun {s t} hst => by
          ext x
          show (ch0.inc c).onVertex t (ψ.onVertex t (C.le hst x)) =
            (ch0.child c).le hst ((ch0.inc c).onVertex s (ψ.onVertex s x))
          rw [show ψ.onVertex t (C.le hst x) = X.le hst (ψ.onVertex s x) from
            DFunLike.congr_fun (ψ.comm hst) x]
          exact DFunLike.congr_fun ((ch0.inc c).comm hst) _
        pointed := fun t => by
          ext a
          show (ch0.inc c).onVertex t (ψ.onVertex t (PC.copy t a)) = (ch0.P c).copy t a
          rw [show ψ.onVertex t (PC.copy t a) = PX.copy t a from DFunLike.congr_fun (ψ.pointed t) a]
          exact DFunLike.congr_fun (ch0.inc_pointed c t) a }
    have himg : ∀ c s (hs : s ∈ L), (incE c).onVertex s '' C.piece s hs =
        (ch0.inc c).onVertex s '' (ψ.onVertex s '' C.piece s hs) := fun c s hs => by
      rw [← Set.image_comp]; rfl
    let inc' : ∀ c, GeometricArrow K C (child' c) := fun c =>
      (incE c).toGeometricArrow hD hls0 hcC (fun s hs => by
        erw [himg c s hs]; exact Set.subset_union_left)
    have hcp : ∀ c s (hs : s ∈ L), (inc' c).complementaryPiece s hs = ex c s hs := fun c s hs => by
      show N c s hs \ (incE c).onVertex s '' C.piece s hs = _
      erw [himg c s hs]
      exact Set.union_sdiff_cancel_left (Set.disjoint_iff.mp ((hex c).2 s hs))
    have e : ∀ c, (fun a => (inc' c).onVertex Finset.univ (g.onVertex Finset.univ (f a))) =
        fun a => (ch0.inc c).onVertex Finset.univ (f a) := fun c => funext fun a => by
      show (ch0.inc c).onVertex _ (ψ.onVertex _ (g.onVertex _ (f a))) = _
      rw [hψf]
    refine ⟨{
      child := child'
      P := P'
      uniform := fun c => ⟨(ch0.uniform c).1, fun s hs => ?_⟩
      inc := inc'
      inc_pointed := fun c => (incE c).pointed
      inc_step := fun c => ?_
      testFace := ch0.testFace
      test := ch0.test
      ident :=
        { onFace := ch0.ident.onFace
          onFace_strong := ch0.ident.onFace_strong
          comm := ch0.ident.comm }
      ident_pointed := fun s hs a => ch0.ident_pointed s hs a
      ident_inc := fun s hs x => ch0.ident_inc s hs (ψ.onVertex s x)
      ident_test := ch0.ident_test
      opposite := ?_ }⟩
    · show #(N c s hs) = μ
      have hA : #((ch0.inc c).onVertex s '' (ψ.onVertex s '' C.piece s hs)) = μ := by
        rw [Cardinal.mk_image_eq ((ch0.inc c).onVertex s).injective,
          Cardinal.mk_image_eq (ψ.onVertex s).injective, C.piece_card, hC.2 s hs]
      have hB : #(ex c s hs) ≤ μ :=
        (Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans
          (((ch0.child c).piece_card s hs).trans ((ch0.uniform c).2 s hs)).le
      apply le_antisymm
      · calc #(N c s hs) ≤ _ + _ := Cardinal.mk_union_le _ _
          _ ≤ μ + μ := add_le_add hA.le hB
          _ = μ := Cardinal.add_eq_self hμ
      · exact hA.symm.le.trans (Cardinal.mk_le_mk_of_subset Set.subset_union_left)
    · obtain ⟨h1, h2, h3, h4⟩ := ch0.inc_step c
      refine ⟨h1, h2, fun s hs hq => ?_, fun s hs hq => ?_⟩
      · rw [GeometricArrow.complementaryRank, hcp]; exact h3 s hs hq
      · rw [GeometricArrow.complementaryRank, hcp]; exact h4 s hs hq
    · show TopListsDiffer SD (child' false) (child' true)
        (topTestList _ (fun a => (inc' false).onVertex Finset.univ (g.onVertex Finset.univ (f a)))
          ch0.testFace (ch0.test false))
        (topTestList _ (fun a => (inc' true).onVertex Finset.univ (g.onVertex Finset.univ (f a)))
          ch0.testFace (ch0.test true))
      rw [e false, e true]
      have := ch0.opposite
      unfold TopListsDiffer topTestList at this ⊢
      exact this
  have hUniv : EligibleSubclass (Set.univ : Set Cardinal.{u}) Set.univ :=
    ⟨subset_rfl, fun κ => ⟨κ, le_rfl, trivial⟩, ⟨fun _ _ _ => trivial⟩⟩
  refine ⟨Set.univ, hUniv, fun μ _ hμ α β X PX hX f ch0 hα C PC hC g hg => ?_⟩
  obtain ⟨ψ, hψb, hψf⟩ := infra_12_3_ret_iso hD hls0 W Gb hμ PX PC hX hC g hg f hα
  exact infra_12_3_ret_transport K hD hls0 SD (W.eligible_infinite μ hμ) hC f ch0 g ψ hψb hψf

end
end AEC
end

/-! ### From infra_12_3_tree_zorn -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:136
- step: (t3) the recursion: a stage of strict height succ ϵ exists, by Zorn's lemma on stages of strict heights in [1, succ ϵ] ordered by agreement (chains: unions; a maximal stage of height ℓ ≤ ϵ would extend by a successor or limit top level).
- excerpt: aec.tex 4706 "Suppose the objects at level i have been constructed."; 4716 "Thus the invariant persists."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_tree` (t0 stages `StrictTree` in Section12/StrictTree.lean; t1 successor top level `infra_12_3_tree_succ`; t2 limit top level `infra_12_3_tree_limit`; t3 recursion: root `infra_12_3_tree_root`, adding a top level `infra_12_3_tree_extend`, unions of chains of stages `infra_12_3_tree_union`, Zorn `infra_12_3_tree_zorn`; t4 reading the stage of strict height succ ϵ as a BranchTree `infra_12_3_tree_out`, and the assembly); no hypothesis beyond `infra_12_3_up_tree`'s own.
-/

namespace AEC
section

universe u

open FirstOrder Cardinal

set_option linter.unusedVariables false

theorem infra_12_3_tree_zorn (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K)
    (SD : StabilizedTypeDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D) (hX : X.UniformAt μ)
    (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f)
    (hret : ReturnTransport D SD Q μ PX f ch0)
    (hplus : ∀ {C : GeometricSystem K m L} {PC : C.IsPointed D}
      {f' : α → (C.vertex Finset.univ).carrier}, C.UniformAt μ →
      ∀ (ch : BranchChildren D SD Q μ β PC f'), PlusBoundaryExt ch)
    (hlim : ChainUnionAt D m L μ) (ϵ : Ordinal.{u}) (hϵ : ϵ.card < μ) :
    Nonempty (StrictTree K D SD L Q μ (Order.succ ϵ) β X PX f) := by
  have infra_12_3_tree_limit (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K)
      (SD : StabilizedTypeDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
      {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
      {f : α → (X.vertex Finset.univ).carrier} (hlim : ChainUnionAt D m L μ)
      {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f) (hℓ : Order.IsSuccLimit ℓ)
      (hcard : ℓ.card < μ) : Nonempty T.TopData := by
    classical
    have hcomp : ∀ {A B C : GeometricSystem K m L} (p : GeometricArrow K A B)
        (q : GeometricArrow K B C) t x, (p.compArrow q).onVertex t x = q.onVertex t (p.onVertex t x) := by
      intro A B C p q t x; rw [GeometricArrow.compArrow_onVertex]; rfl
    have hcompP : ∀ {A B C : GeometricSystem K m L} {PA : A.IsPointed D} {PB : B.IsPointed D}
        {PC : C.IsPointed D} {p : GeometricArrow K A B} {q : GeometricArrow K B C},
        p.IsPointed PA PB → q.IsPointed PB PC → (p.compArrow q).IsPointed PA PC := by
      intro A B C PA PB PC p q hp hq t
      rw [GeometricArrow.compArrow_onVertex, FirstOrder.Language.Embedding.comp_assoc, hp t, hq t]
    have hℓ0 : (0 : Ordinal.{u}) < ℓ := pos_iff_ne_zero.2 hℓ.ne_bot
    choose U PU hU g hgP hgc hgcov using infra_12_3_tree_limit_branch K D SD hlim T hℓ hcard
    obtain ⟨R, PR, hR, gR, hgRP, hgRc, hgRcov⟩ := infra_12_3_tree_limit_ref K D SD hlim T hℓ hcard
    let κ : ∀ {i : Ordinal.{u}}, i < ℓ → ℓ.ToType := fun {i} hi => Ordinal.ToType.mk ⟨i, hi⟩
    have hκ : ∀ {i : Ordinal.{u}} (hi : i < ℓ), i ≤ limIdx (κ hi) := by
      intro i hi; simp [κ, limIdx]
    let incC : ∀ {i : Ordinal.{u}} (hi : i < ℓ) (η : Set.Iio ℓ → Bool),
        GeometricArrow K (T.C i hi (branchRestrict hi.le η)) (U η) := fun {i} hi η =>
      (T.incC (hκ hi) (limIdx_lt (κ hi)) (branchRestrict (limIdx_lt (κ hi)).le η)).compArrow
        (g η (κ hi))
    let incR : ∀ {i : Ordinal.{u}} (hi : i < ℓ), GeometricArrow K (T.R i hi) R := fun {i} hi =>
      (T.incR (hκ hi) (limIdx_lt (κ hi))).compArrow (gR (κ hi))
    -- the arrow from level i agrees with the route through any level above i
    have hinc : ∀ {i : Ordinal.{u}} (hi : i < ℓ) (η : Set.Iio ℓ → Bool) (k : ℓ.ToType)
        (hk : i ≤ limIdx k) t x, (incC hi η).onVertex t x =
          (g η k).onVertex t ((T.incC hk (limIdx_lt k) (branchRestrict (limIdx_lt k).le η)).onVertex t x) := by
      intro i hi η k hk t x
      show ((T.incC (hκ hi) (limIdx_lt (κ hi)) (branchRestrict (limIdx_lt (κ hi)).le η)).compArrow
        (g η (κ hi))).onVertex t x = _
      refine (hcomp _ _ t x).trans ?_
      rcases le_total (κ hi) k with h | h
      · exact (hgc η (κ hi) k h t _).symm.trans (congrArg ((g η k).onVertex t)
          (T.incC_comp (hκ hi) (limIdx_le h) (limIdx_lt k) (branchRestrict (limIdx_lt k).le η) t x))
      · exact (congrArg ((g η (κ hi)).onVertex t) (T.incC_comp hk (limIdx_le h) (limIdx_lt (κ hi))
          (branchRestrict (limIdx_lt (κ hi)).le η) t x).symm).trans (hgc η k (κ hi) h t _)
    have hincR : ∀ {i : Ordinal.{u}} (hi : i < ℓ) (k : ℓ.ToType) (hk : i ≤ limIdx k) t x,
        (incR hi).onVertex t x = (gR k).onVertex t ((T.incR hk (limIdx_lt k)).onVertex t x) := by
      intro i hi k hk t x
      show ((T.incR (hκ hi) (limIdx_lt (κ hi))).compArrow (gR (κ hi))).onVertex t x = _
      refine (hcomp _ _ t x).trans ?_
      rcases le_total (κ hi) k with h | h
      · exact (hgRc (κ hi) k h t _).symm.trans (congrArg ((gR k).onVertex t)
          (T.incR_comp (hκ hi) (limIdx_le h) (limIdx_lt k) t x))
      · exact (congrArg ((gR (κ hi)).onVertex t)
          (T.incR_comp hk (limIdx_le h) (limIdx_lt (κ hi)) t x).symm).trans (hgRc k (κ hi) h t _)
    have hincC_comp : ∀ {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j < ℓ) (η : Set.Iio ℓ → Bool)
        (t : Finset (Fin m))
        (x : ((T.C i (hij.trans_lt hj) (branchRestrict (hij.trans hj.le) η)).vertex t).carrier),
        (incC hj η).onVertex t ((T.incC hij hj (branchRestrict hj.le η)).onVertex t x) =
          (incC (hij.trans_lt hj) η).onVertex t x := by
      intro i j hij hj η t x
      exact (hinc hj η (κ hj) (hκ hj) t _).trans ((congrArg ((g η (κ hj)).onVertex t)
        (T.incC_comp hij (hκ hj) (limIdx_lt (κ hj)) (branchRestrict (limIdx_lt (κ hj)).le η) t x)).trans
        (hinc (hij.trans_lt hj) η (κ hj) (hij.trans (hκ hj)) t x).symm)
    have hincR_comp : ∀ {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j < ℓ) (t : Finset (Fin m))
        (x : ((T.R i (hij.trans_lt hj)).vertex t).carrier),
        (incR hj).onVertex t ((T.incR hij hj).onVertex t x) = (incR (hij.trans_lt hj)).onVertex t x := by
      intro i j hij hj t x
      exact (hincR hj (κ hj) (hκ hj) t _).trans ((congrArg ((gR (κ hj)).onVertex t)
        (T.incR_comp hij (hκ hj) (limIdx_lt (κ hj)) t x)).trans
        (hincR (hij.trans_lt hj) (κ hj) (hij.trans (hκ hj)) t x).symm)
    -- the unions of the boundary maps
    have hB : ∀ η : Set.Iio ℓ → Bool, ∃ B : PrescribedBoundaryIso K (U η) R,
        ∀ k (s : Finset (Fin m)) (hs : s ≠ Finset.univ) x,
          B.onFace s hs ((g η k).onVertex s x) =
            (gR k).onVertex s ((T.b (limIdx k) (limIdx_lt k)
              (branchRestrict (limIdx_lt k).le η)).onFace s hs x) := by
      intro η
      haveI : Nonempty ℓ.ToType := ⟨κ hℓ0⟩
      exact infra_12_3_tree_limit_bunion K (fun i j h => T.branchInc η h) (fun i j h => T.refInc h)
        (g η) gR (hgc η) hgRc (hgcov η) hgRcov
        (fun k => T.b (limIdx k) (limIdx_lt k) (branchRestrict (limIdx_lt k).le η))
        (fun i j h s hs x => T.b_comm (limIdx_le h) (limIdx_lt j)
          (branchRestrict (limIdx_lt j).le η) s hs x)
    choose B hBg using hB
    refine ⟨{
      C := U
      R := R
      PC := PU
      PR := PR
      C_uniform := hU
      R_uniform := hR
      incC := incC
      incR := incR
      incC_pointed := fun {i} hi η => hcompP (T.incC_pointed _ _ _) (hgP η (κ hi))
      incR_pointed := fun {i} hi => hcompP (T.incR_pointed _ _) (hgRP (κ hi))
      incC_comp := hincC_comp
      incR_comp := hincR_comp
      copyF := fun η a => (incC hℓ0 η).onVertex Finset.univ (T.copyF 0 hℓ0 (branchRestrict hℓ0.le η) a)
      copyF_inc := ?_
      b := B
      b_pointed := ?_
      b_comm := ?_
      R_step := fun i h => absurd h (hℓ.succ_ne i)
      testFace := fun i h => absurd h (hℓ.succ_ne i)
      test := fun i h => absurd h (hℓ.succ_ne i)
      test_same := fun i h => absurd h (hℓ.succ_ne i)
      splits := fun i h => absurd h (hℓ.succ_ne i) }⟩
    · intro i hi η a
      have h0i : (0 : Ordinal.{u}) ≤ i := zero_le
      rw [← T.copyF_inc h0i hi (branchRestrict hi.le η) a]
      exact hincC_comp h0i hi η Finset.univ _
    · intro η s hs a
      have h1 := DFunLike.congr_fun (hgP η (κ hℓ0) s) a
      have h2 := DFunLike.congr_fun (hgRP (κ hℓ0) s) a
      simp only [FirstOrder.Language.Embedding.comp_apply] at h1 h2
      rw [← h1, hBg, ← h2]
      congr 1
      exact T.b_pointed _ _ _ s hs a
    · intro i hi η s hs x
      show (B η).onFace s hs ((incC hi η).onVertex s x) = (incR hi).onVertex s _
      exact (congrArg ((B η).onFace s hs) (hinc hi η (κ hi) (hκ hi) s x)).trans
        ((hBg η (κ hi) s hs _).trans ((congrArg ((gR (κ hi)).onVertex s)
          (T.b_comm (hκ hi) (limIdx_lt (κ hi)) (branchRestrict (limIdx_lt (κ hi)).le η) s hs x)).trans
          (hincR hi (κ hi) (hκ hi) s _).symm))
  have infra_12_3_tree_root (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K)
      (SD : StabilizedTypeDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
      {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D) (hX : X.UniformAt μ)
      (f : α → (X.vertex Finset.univ).carrier) :
      Nonempty (StrictTree K D SD L Q μ 1 β X PX f) := by
    have no : ∀ {i : Ordinal.{u}}, ¬ Order.succ i < 1 := fun h =>
      absurd h (not_lt.mpr (by simpa using Order.succ_le_succ (zero_le : (0 : Ordinal.{u}) ≤ _)))
    exact ⟨{ C := fun _ _ _ => X
             R := fun _ _ => X
             PC := fun _ _ _ => PX
             PR := fun _ _ => PX
             C_uniform := fun _ _ _ => hX
             R_uniform := fun _ _ => hX
             incC := fun _ _ _ => GeometricArrow.idArrow X
             incR := fun _ _ => GeometricArrow.idArrow X
             incC_pointed := fun _ _ _ t => by ext a; rfl
             incR_pointed := fun _ _ t => by ext a; rfl
             incC_refl := fun _ _ _ _ => rfl
             incR_refl := fun _ _ _ => rfl
             incC_comp := fun _ _ _ _ _ _ => rfl
             incR_comp := fun _ _ _ _ _ => rfl
             R_step := fun _ hi => (no hi).elim
             copyF := fun _ _ _ => f
             copyF_inc := fun _ _ _ _ => rfl
             b := fun _ _ _ => PrescribedBoundaryIso.refl X
             b_pointed := fun _ _ _ _ _ _ => rfl
             b_comm := fun _ _ _ _ _ _ => rfl
             testFace := fun _ hi => (no hi).elim
             test := fun _ hi => (no hi).elim
             test_same := fun _ hi => (no hi).elim
             splits := fun _ hi => (no hi).elim
             C_root := fun _ _ => rfl
             R_root := fun _ => rfl
             PC_root := fun _ _ => HEq.rfl
             PR_root := fun _ => HEq.rfl
             copyF_root := fun _ _ _ => HEq.rfl
             b_root := fun _ _ _ _ _ => HEq.rfl }⟩
  have infra_12_3_tree_succ (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K)
      (SD : StabilizedTypeDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
      {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D) (hX : X.UniformAt μ)
      (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f)
      (hret : ReturnTransport D SD Q μ PX f ch0)
      (hplus : ∀ {C : GeometricSystem K m L} {PC : C.IsPointed D}
        {f' : α → (C.vertex Finset.univ).carrier}, C.UniformAt μ →
        ∀ (ch : BranchChildren D SD Q μ β PC f'), PlusBoundaryExt ch)
      {i : Ordinal.{u}} (T : StrictTree K D SD L Q μ (Order.succ i) β X PX f) :
      Nonempty T.TopData := by
    classical
    have hi : i < Order.succ i := Order.lt_succ i
    obtain ⟨R', PR', hR', r, hr, hrs⟩ := infra_12_3_tree_succ_ref K D SD PX hX f ch0 hret T i hi
    have chs : ∀ ρ : Set.Iio i → Bool, BranchChildren D SD Q μ β (T.PC i hi ρ) (T.copyF i hi ρ) :=
      fun ρ => Classical.choice (infra_12_3_tree_succ_children K D SD PX hX f ch0 hret T i hi ρ)
    have hb := fun ρ : Set.Iio i → Bool => hplus (T.C_uniform i hi ρ) (chs ρ) (T.R i hi) R'
      (T.PR i hi) PR' (T.R_uniform i hi) hR' r hr hrs (T.b i hi ρ) (T.b_pointed i hi ρ)
    choose bG hbP hbE hbT using hb
    have E : ∀ {k : Ordinal.{u}} (h : Order.succ k = Order.succ i) (η : Set.Iio k → Bool) (c : Bool),
        (branchRestrict (Order.le_succ i) (nodeCast h (branchSnoc η c)),
          (nodeCast h (branchSnoc η c)) ⟨i, hi⟩) = (nodeCast (Order.succ_injective h) η, c) := by
      intro k h η c
      obtain rfl := Order.succ_injective h
      refine Prod.ext (funext fun x => ?_) ?_
      · show branchSnoc η c ⟨x.1, _⟩ = η ⟨x.1, _⟩
        exact dite_eq_left (show (x : Ordinal.{u}) < k from x.2)
      · show branchSnoc η c ⟨k, _⟩ = c
        simp [branchSnoc]
    have trb : ∀ (p q : (Set.Iio i → Bool) × Bool) (E' : q = p) (s : Finset (Fin m))
        (hs : s ≠ Finset.univ) (x : (((chs q.1).child q.2).vertex s).carrier),
        (bG p.1 p.2).onFace s hs
          (cast (congrArg (fun p : (Set.Iio i → Bool) × Bool => (((chs p.1).child p.2).vertex s).carrier) E') x) =
          (bG q.1 q.2).onFace s hs x := by
      intro p q E' s hs x
      subst E'
      rfl
    have trs : ∀ (ρ : Set.Iio i → Bool) (pf pt : (Set.Iio i → Bool) × Bool) (Ef : (ρ, false) = pf)
        (Et : (ρ, true) = pt),
        TopListsDiffer SD ((chs pf.1).child pf.2) ((chs pt.1).child pt.2)
          (topTestList _ (fun a => ((chs pf.1).inc pf.2).onVertex Finset.univ (T.copyF i hi pf.1 a))
            (chs ρ).testFace (fun j => cast (congrArg (fun p : (Set.Iio i → Bool) × Bool =>
              (((chs p.1).child p.2).vertex ((chs ρ).testFace j).1).carrier) Ef) ((chs ρ).test false j)))
          (topTestList _ (fun a => ((chs pt.1).inc pt.2).onVertex Finset.univ (T.copyF i hi pt.1 a))
            (chs ρ).testFace (fun j => cast (congrArg (fun p : (Set.Iio i → Bool) × Bool =>
              (((chs p.1).child p.2).vertex ((chs ρ).testFace j).1).carrier) Et) ((chs ρ).test true j))) := by
      intro ρ pf pt Ef Et
      subst Ef Et
      exact (chs ρ).opposite
    exact ⟨{
      C := fun θ => (chs (branchRestrict (Order.le_succ i) θ)).child (θ ⟨i, hi⟩)
      R := R'
      PC := fun θ => (chs _).P _
      PR := PR'
      C_uniform := fun θ => (chs _).uniform _
      R_uniform := hR'
      incC := fun hk θ => (T.incC (Order.lt_succ_iff.mp hk) hi (branchRestrict (Order.le_succ i) θ)).compArrow
        ((chs _).inc _)
      incR := fun hk => (T.incR (Order.lt_succ_iff.mp hk) hi).compArrow r
      incC_pointed := fun hk θ => (T.incC_pointed _ hi _).compArrow' ((chs _).inc_pointed _)
      incR_pointed := fun hk => (T.incR_pointed _ hi).compArrow' hr
      incC_comp := fun hkj hj θ t x => by
        simp only [GeometricArrow.compArrow_onVertex, FirstOrder.Language.Embedding.comp_apply]
        exact congrArg _ (T.incC_comp hkj (Order.lt_succ_iff.mp hj) hi
          (branchRestrict (Order.le_succ i) θ) t x)
      incR_comp := fun hkj hj t x => by
        simp only [GeometricArrow.compArrow_onVertex, FirstOrder.Language.Embedding.comp_apply]
        exact congrArg _ (T.incR_comp hkj (Order.lt_succ_iff.mp hj) hi t x)
      copyF := fun θ a => ((chs _).inc _).onVertex Finset.univ (T.copyF i hi _ a)
      copyF_inc := fun hk θ a => by
        simp only [GeometricArrow.compArrow_onVertex, FirstOrder.Language.Embedding.comp_apply]
        exact congrArg _ (T.copyF_inc _ hi (branchRestrict (Order.le_succ i) θ) a)
      b := fun θ => bG _ _
      b_pointed := fun θ => hbP _ _
      b_comm := fun hk θ s hs x => by
        simp only [GeometricArrow.compArrow_onVertex]
        exact (hbE _ _ s hs _).trans
          (congrArg _ (T.b_comm _ hi (branchRestrict (Order.le_succ i) θ) s hs x))
      R_step := fun k h => by
        obtain rfl := Order.succ_injective h
        have : (T.incR (le_refl k) hi).compArrow r = r :=
          GeometricArrow.ext_onVertex' fun t x => by
            rw [GeometricArrow.compArrow_onVertex, FirstOrder.Language.Embedding.comp_apply,
              T.incR_refl hi t x]
        simpa only [this] using hrs
      testFace := fun k h η j => (chs (nodeCast (Order.succ_injective h) η)).testFace j
      test := fun k h η c j => cast (congrArg (fun p : (Set.Iio i → Bool) × Bool =>
          (((chs p.1).child p.2).vertex ((chs (nodeCast (Order.succ_injective h) η)).testFace j).1).carrier)
          (E h η c).symm) ((chs (nodeCast (Order.succ_injective h) η)).test c j)
      test_same := fun k h η j => by
        refine (trb _ _ (E h η false).symm _ _ _).trans ?_
        refine Eq.trans ?_ (trb _ _ (E h η true).symm _ _ _).symm
        exact hbT _ j
      splits := fun k h η => trs _ _ _ (E h η false).symm (E h η true).symm }⟩
  classical
  have trans : ∀ {a b c : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f},
      StrictTree.Agrees a b → StrictTree.Agrees b c → StrictTree.Agrees a c := by
    rintro ⟨la, a⟩ ⟨lb, b⟩ ⟨lc, c⟩ ⟨h1, e1⟩ ⟨h2, e2⟩
    refine ⟨h1.trans h2, ?_⟩
    simp only at h1 h2 e1 e2 ⊢
    rw [← StrictTree.restrict_restrict h1 h2 c, e2, e1]
  obtain ⟨T1⟩ := infra_12_3_tree_root K D SD PX hX f (β := β) (Q := Q)
  have bound : ∀ c : Set {a : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f //
      1 ≤ a.1 ∧ a.1 ≤ Order.succ ϵ},
      IsChain (fun x y => StrictTree.Agrees x.1 y.1) c →
      ∃ ub : {a : Σ ℓ : Ordinal.{u}, StrictTree K D SD L Q μ ℓ β X PX f //
        1 ≤ a.1 ∧ a.1 ≤ Order.succ ϵ}, ∀ a ∈ c, StrictTree.Agrees a.1 ub.1 := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⟨⟨1, T1⟩, le_rfl, by simpa using Order.succ_le_succ (zero_le : (0 : Ordinal.{u}) ≤ ϵ)⟩,
        fun a ha => ha.elim⟩
    have hS : IsChain StrictTree.Agrees (Subtype.val '' c) :=
      IsChain.image_of_map_rel _ _ Subtype.val (fun _ _ h => h) hc
    obtain ⟨v, hv⟩ := infra_12_3_tree_union (Subtype.val '' c) hS (hne.image _) (Order.succ ϵ)
      (by rintro _ ⟨a, -, rfl⟩; exact a.2.2)
    obtain ⟨a0, ha0⟩ := hne
    refine ⟨⟨⟨min v.1 (Order.succ ϵ), v.2.restrict (min_le_left _ _)⟩,
      le_min ((a0.2.1).trans (hv a0.1 ⟨a0, ha0, rfl⟩).1) (a0.2.1.trans a0.2.2), min_le_right _ _⟩, ?_⟩
    intro a ha
    obtain ⟨h0, e⟩ := hv a.1 ⟨a, ha, rfl⟩
    exact ⟨le_min h0 a.2.2, e⟩
  obtain ⟨⟨⟨ℓ, T⟩, h1, h2⟩, hm⟩ := exists_maximal_of_chains_bounded bound (fun h h' => trans h h')
  simp only at h1 h2 hm
  have hpos : 0 < ℓ := lt_of_lt_of_le zero_lt_one h1
  by_cases hle : ℓ ≤ ϵ
  · exfalso
    have top : Nonempty T.TopData := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit ℓ with h0 | ⟨i, rfl⟩ | hlimℓ
      · exact absurd h0 hpos.ne'
      · exact infra_12_3_tree_succ K D SD PX hX f ch0 hret hplus T
      · exact infra_12_3_tree_limit K D SD hlim T hlimℓ ((Ordinal.card_le_card hle).trans_lt hϵ)
    obtain ⟨top⟩ := top
    obtain ⟨T', hT'⟩ := infra_12_3_tree_extend T hpos top
    have := hm ⟨⟨Order.succ ℓ, T'⟩, h1.trans (Order.le_succ ℓ), Order.succ_le_succ hle⟩
      ⟨Order.le_succ ℓ, hT'⟩
    exact absurd this.1 (not_le.mpr (Order.lt_succ ℓ))
  · exact ⟨T.restrict (Order.succ_le_of_lt (not_le.mp hle))⟩

end
end AEC
end

/-! ### From infra_12_3_act_lower -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:102-104
- step: no upper test: every occurrence lies on a lower face (not containing the last axis k); the base isomorphism e on the lower top and the strong inclusions give equality.
- excerpt: aec.tex 4694 "If there is no upper test $ d^{-},$ the base isomorphism and the strong arrows already give equality, so this case cannot witness failure."; 4690 "All occurrences from the lower layer may be included in f"
- note: REPAIR OF STUB DECOMPOSITION (Dec 15, split): proved from `infra_12_3_vertex_card` (the lower top has the size of the top, so diagrams can be compared there): top ↔ lower top (strong inclusion), lower tops by the base isomorphism e = h at the lower top, lower top ↔ top of Y.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): case of `infra_12_3_active` on one more axis (shape `extendFamily m L Q`, Definition 11.1) in which no occurrence face contains the last axis.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_3_up_failing -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:90-101
- step: (b) failing lists (13): from a failure of joint comparison with an upper occurrence, the lower layer X⁻ (pointed, uniform), a bounded list f of its top, an upper test d⁻ in the proper upper vertices with d⁺ = h(d⁻), and the two children Y⁻, Y⁺ over X⁻ (the plus one through e) whose comparisons (13) differ.
- excerpt: aec.tex 4690 "If joint comparison fails, choose bounded lists f from X⁻ and d⁻ from the proper vertices of Y⁻ witnessing failure, and put d⁺ = h(d⁻). All occurrences from the lower layer may be included in f; all the remaining occurrences lie in these upper proper vertices. The comparisons of (f, d⁻) in Y⁻ and (e(f), d⁺) in Y⁺ (13) differ."; 4694 "Choose an infinite cardinal σ < µ bounding the lengths of the lists."
- note: assembly proved (Dec 15) from `infra_12_3_fail_minus` (minus child), `infra_12_3_fail_plus` (plus child, re-pieced by the e-images of X⁻'s pieces), `infra_12_3_fail_lists` (the failing lists (13)) and `infra_12_3_vertex_card`; REPAIR OF STUB DECOMPOSITION (split, Dec 15). Originally a piece of `infra_12_3_act_upper` (split (a)–(h) of its file note). The two children of X⁻ are the paper's minus and plus extensions X⁻ → Y⁻ and X⁻ →e X⁺ → Y⁺ (4710 "using e on the plus base"), with the identification h on the proper upper vertices (`splitUpper`).
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_up_failing (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    (SD : StabilizedTypeDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} (hL : Admissible m L)
    (hQ : Q ⊆ L) (hup : UpwardClosed L Q) (htop : Finset.univ ∈ extendFamily m L Q) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
      ∀ (X Y : GeometricSystem K (m + 1) (extendFamily m L Q))
        (PX : X.IsPointed D) (PY : Y.IsPointed D), X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin (m + 1)) // s ≠ Finset.univ},
            (X.vertex s.1).carrier),
          #α < μ → (∃ i, Fin.last m ∈ (occ i).1.1) → ¬ h.JointDiagramAt SD occ →
          ∃ (PXm : (X.lowerLayer hL).IsPointed D) (_ : (X.lowerLayer hL).UniformAt μ)
            (αf β : Type u) (f : αf → ((X.lowerLayer hL).vertex Finset.univ).carrier)
            (σ : Cardinal.{u}), ℵ₀ ≤ σ ∧ σ < μ ∧ #αf ≤ σ ∧ #β ≤ σ ∧
            Nonempty (BranchChildren D SD Q μ β PXm f) := by
  have infra_12_3_fail_plus (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {m : ℕ}
      {L Q : Set (Finset (Fin m))} (hL : Admissible m L) (hQ : Q ⊆ L) (hup : UpwardClosed L Q) :
      ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ →
        ∀ (X Y : GeometricSystem K (m + 1) (extendFamily m L Q))
          (PX : X.IsPointed D) (PY : Y.IsPointed D), X.UniformAt μ → Y.UniformAt μ →
          ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
          ∀ (PXm : (X.lowerLayer hL).IsPointed D), (∀ t, PXm.copy t = PX.copy (castUp m t)) →
            (X.lowerLayer hL).UniformAt μ →
            ∃ (P : ∀ s, s ∈ L → Set ((Y.upperLayer hL hQ).vertex s).carrier)
              (PYp : ((Y.upperLayer hL hQ).repiece P).IsPointed D),
              (∀ t, PYp.copy t = PY.copy (withLast m t)) ∧
              ((Y.upperLayer hL hQ).repiece P).UniformAt μ ∧
              ∃ g : GeometricArrow K (X.lowerLayer hL) ((Y.upperLayer hL hQ).repiece P),
                (∀ s x, g.onVertex s x = Y.layerMap hL hQ s (h.splitLower hL s x)) ∧
                g.IsPointed PXm PYp ∧ g.IsStepOfShape Q μ := by
    have infra_12_3_fail_image_witness (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
        {D : MinimalTypeData K} (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
        {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (PX : X.IsPointed D)
        (PY : Y.IsPointed D) (e : ∀ t, (X.vertex t).carrier ≃[K.τ] (Y.vertex t).carrier)
        (he_strong : ∀ t, K.Strong (e t).toEmbedding)
        (he_comm : ∀ (s t : Finset (Fin n)) (hst : s ⊆ t) (x : (X.vertex s).carrier),
          e t (X.le hst x) = Y.le hst (e s x))
        (he_pt : ∀ t (a : D.M0.carrier), e t (PX.copy t a) = PY.copy t a)
        {R : ∀ s, s ∈ L → Set (X.vertex s).carrier} (hR : X.IsWitnessingPartition R) :
        Y.IsWitnessingPartition (fun s hs => e s '' R s hs) := by
      have hcX : X.LargeVertices D := fun t => by
        rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PX.copy t).injective
      let f : PointedSystemEmb PX PY :=
        { onVertex := fun t => (e t).toEmbedding
          onVertex_strong := he_strong
          comm := fun {s t} hst => by ext x; exact he_comm s t hst x
          pointed := fun t => by ext a; exact he_pt t a }
      exact GLObjectCode.imageWitnessEmb hD hls0 hcX f (fun t => (e t).bijective) hR
    classical
    obtain ⟨θ, hθ⟩ := infra_11_5_split K D hD hls0 hL
    refine ⟨max θ ℵ₀, fun μ hμ X Y PX PY hX hY h hh PXm hcm hXm => ?_⟩
    have hμθ : θ ≤ μ := (le_max_left _ _).trans hμ
    have hμinf : ℵ₀ ≤ μ := (le_max_right _ _).trans hμ
    obtain ⟨PYm, PYp, hcYm, hcYp, hYm, hYp, gY, hgY, hgYp, hpe, hQc, hnQ⟩ :=
      hθ μ hμθ Q hQ hup Y PY hY
    let e := h.splitLower hL
    have he_comm : ∀ (s t : Finset (Fin m)) (hst : s ⊆ t) (x : ((X.lowerLayer hL).vertex s).carrier),
        e t ((X.lowerLayer hL).le hst x) = (Y.lowerLayer hL).le hst (e s x) := fun s t hst x =>
      DFunLike.congr_fun (h.comm _ _ (castUp_ne_univ s) (castUp_ne_univ t) (castUp_mono hst)) x
    have he_pt : ∀ t (a : D.M0.carrier), e t (PXm.copy t a) = PYm.copy t a := fun t a => by
      rw [hcm, hcYm]; exact hh _ _ a
    let R := fun s (hs : s ∈ L) => e s '' (X.lowerLayer hL).piece s hs
    have hR : (Y.lowerLayer hL).IsWitnessingPartition R :=
      infra_12_3_fail_image_witness K hD hls0 PXm PYm e (fun s => h.onFace_strong _ _) he_comm
        he_pt PXm.piece_witnessing
    obtain ⟨hw, hdisj⟩ := infra_11_10_tb_exchange K hD hls0 PYm PYp gY hgYp
      (fun s hs => Y.upperComplement s hs) hpe R hR
    let P := fun s (hs : s ∈ L) => gY.onVertex s '' R s hs ∪ Y.upperComplement s hs
    let PYp' : ((Y.upperLayer hL hQ).repiece P).IsPointed D := PYp.repiece P hw
    have hcXm : (X.lowerLayer hL).LargeVertices D := fun t => by
      rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PXm.copy t).injective
    let f : PointedSystemEmb PXm PYp' :=
      { onVertex := fun t => (gY.onVertex t).comp (e t).toEmbedding
        onVertex_strong := fun t => K.strong_trans _ _ (h.onFace_strong _ _) (gY.onVertex_strong t)
        comm := fun {s t} hst => by
          ext x
          show gY.onVertex t (e t ((X.lowerLayer hL).le hst x)) =
            (Y.upperLayer hL hQ).le hst (gY.onVertex s (e s x))
          rw [he_comm]
          exact DFunLike.congr_fun (gY.comm hst) (e s x)
        pointed := fun t => by
          ext a
          show gY.onVertex t (e t (PXm.copy t a)) = PYp.copy t a
          rw [he_pt]
          exact DFunLike.congr_fun (hgYp t) a }
    have himg : ∀ s (hs : s ∈ L), f.onVertex s '' (X.lowerLayer hL).piece s hs =
        gY.onVertex s '' R s hs := fun s hs => by
      rw [← Set.image_comp]; rfl
    let g := f.toGeometricArrow hD hls0 hcXm (fun s hs => by
      rw [himg]; exact Set.subset_union_left)
    have hcp : ∀ s (hs : s ∈ L), g.complementaryPiece s hs = Y.upperComplement s hs := by
      intro s hs
      show P s hs \ f.onVertex s '' (X.lowerLayer hL).piece s hs = _
      erw [himg s hs]
      exact Set.union_sdiff_cancel_left (Set.disjoint_iff.mp (hdisj s hs))
    refine ⟨P, PYp', fun t => hcYp t, ⟨hYp.1, fun s hs => ?_⟩, g, fun s x => ?_, fun t => f.pointed t,
      ⟨hQ, hup, fun s hs hq => ?_, fun s hs hq => ?_⟩⟩
    · show #(P s hs) = μ
      have hA : #(gY.onVertex s '' R s hs) = μ := by
        rw [Cardinal.mk_image_eq (gY.onVertex s).injective, Cardinal.mk_image_eq (e s).injective,
          (X.lowerLayer hL).piece_card, hXm.2 s hs]
      have hB : #(Y.upperComplement s hs) ≤ μ := by
        by_cases hq : s ∈ Q
        · exact (hQc s hs hq).le
        · rw [hnQ s hs hq]; simp
      apply le_antisymm
      · calc #(P s hs) ≤ #(gY.onVertex s '' R s hs) + #(Y.upperComplement s hs) :=
              Cardinal.mk_union_le _ _
          _ ≤ μ + μ := add_le_add hA.le hB
          _ = μ := Cardinal.add_eq_self hμinf
      · rw [← hA]; exact Cardinal.mk_le_mk_of_subset Set.subset_union_left
    · show gY.onVertex s (e s x) = _
      rw [hgY]
    · rw [GeometricArrow.complementaryRank, hcp s hs]
      exact hQc s hs hq
    · rw [GeometricArrow.complementaryRank, hcp s hs, hnQ s hs hq]
      simp
  have infra_12_3_fail_minus (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {m : ℕ}
      {L Q : Set (Finset (Fin m))} (hL : Admissible m L) (hQ : Q ⊆ L) (hup : UpwardClosed L Q) :
      ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ →
        ∀ (X : GeometricSystem K (m + 1) (extendFamily m L Q)) (PX : X.IsPointed D), X.UniformAt μ →
          ∃ (PXm : (X.lowerLayer hL).IsPointed D) (PXp : (X.upperLayer hL hQ).IsPointed D),
            (∀ t, PXm.copy t = PX.copy (castUp m t)) ∧ (∀ t, PXp.copy t = PX.copy (withLast m t)) ∧
            (X.lowerLayer hL).UniformAt μ ∧ (X.upperLayer hL hQ).UniformAt μ ∧
            ∃ g : GeometricArrow K (X.lowerLayer hL) (X.upperLayer hL hQ),
              (∀ s, g.onVertex s = X.layerMap hL hQ s) ∧ g.IsPointed PXm PXp ∧
              g.IsStepOfShape Q μ ∧ IsPieceExtension g (fun s hs => X.upperComplement s hs) := by
    obtain ⟨θ, hθ⟩ := infra_11_5_split K D hD hls0 hL
    refine ⟨θ, fun μ hμ X PX hX => ?_⟩
    obtain ⟨PXm, PXp, hcm, hcp, hXm, hXp, g, hg, hgp, hpe, hQc, hnQ⟩ := hθ μ hμ Q hQ hup X PX hX
    have e : ∀ s (hs : s ∈ L), g.complementaryPiece s hs = X.upperComplement s hs := by
      intro s hs
      obtain ⟨hd, hu⟩ := hpe s hs
      show (X.upperLayer hL hQ).piece s hs \ _ = _
      rw [← hu]
      exact Set.union_sdiff_cancel_left (Set.disjoint_iff.mp hd)
    refine ⟨PXm, PXp, hcm, hcp, hXm, hXp, g, hg, hgp, ⟨hQ, hup, fun s hs hq => ?_, fun s hs hq => ?_⟩, hpe⟩
    · rw [GeometricArrow.complementaryRank, e s hs]
      exact hQc s hs hq
    · rw [GeometricArrow.complementaryRank, e s hs, hnQ s hs hq]
      simp
  classical
  obtain ⟨θ1, hθ1⟩ := infra_12_3_fail_minus K D hD hls0 hL hQ hup
  obtain ⟨θ2, hθ2⟩ := infra_12_3_fail_plus K D hD hls0 hL hQ hup
  obtain ⟨lam, hlam⟩ := infra_12_3_vertex_card K D hD hD0 hls0
  have hUniv : EligibleSubclass (Set.univ : Set Cardinal.{u}) Set.univ :=
    ⟨subset_rfl, fun κ => ⟨κ, le_rfl, trivial⟩, ⟨fun _ _ _ => trivial⟩⟩
  refine ⟨eligibleTail Set.univ (Order.succ (max (max θ1 θ2) (max lam (SD.t (lsNumber K))))),
    hUniv.tail _, ?_⟩
  rintro μ ⟨-, hμ⟩ X Y PX PY hX hY h hh α occ hα hu hfail
  have hb : max (max θ1 θ2) (max lam (SD.t (lsNumber K))) < μ := Order.succ_le_iff.mp hμ
  have h1 : θ1 ≤ μ := ((le_max_left _ _).trans (le_max_left _ _)).trans hb.le
  have h2 : θ2 ≤ μ := ((le_max_right _ _).trans (le_max_left _ _)).trans hb.le
  have hl : lam < μ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hb
  have ht : SD.t (lsNumber K) ≤ μ := ((le_max_right _ _).trans (le_max_right _ _)).trans hb.le
  obtain ⟨PXm, PXp, hcm, hcp, hXm, hXp, gm, hgm, hgmp, hgms, -⟩ := hθ1 μ h1 X PX hX
  obtain ⟨P, PYp, hcy, hYp, gp, hgp, hgpp, hgps⟩ := hθ2 μ h2 X Y PX PY hX hY h hh PXm hcm hXm
  obtain ⟨αf, β, f, tf, d, σ, hσ, hσμ, hαf, hβ, hdiff⟩ := infra_12_3_fail_lists K SD hL hQ X Y h
    (hlam μ hl X PX hX _) (hlam μ hl Y PY hY _) ht occ hfail
  refine ⟨PXm, hXm, αf, β, f, σ, hσ, hσμ, hαf, hβ, ⟨?_⟩⟩
  let Yp := (Y.upperLayer hL hQ).repiece P
  let ident : PrescribedBoundaryIso K (X.upperLayer hL hQ) Yp :=
    { onFace := (h.splitUpper hL hQ).onFace
      onFace_strong := (h.splitUpper hL hQ).onFace_strong
      comm := (h.splitUpper hL hQ).comm }
  refine
    { child := fun c => cond c Yp (X.upperLayer hL hQ)
      P := fun c => match c with | false => PXp | true => PYp
      uniform := fun c => match c with | false => hXp | true => hYp
      inc := fun c => match c with | false => gm | true => gp
      inc_pointed := fun c => match c with | false => hgmp | true => hgpp
      inc_step := fun c => match c with | false => hgms | true => hgps
      testFace := tf
      test := fun c => match c with | false => d | true => fun j => ident.onFace _ (tf j).2 (d j)
      ident := ident
      ident_pointed := ?_
      ident_inc := ?_
      ident_test := fun j => rfl
      opposite := ?_ }
  · intro s hs a
    change (h.splitUpper hL hQ).onFace s hs (PXp.copy s a) = PYp.copy s a
    rw [hcp, hcy]
    exact hh _ _ a
  · intro s hs x
    change (h.splitUpper hL hQ).onFace s hs (gm.onVertex s x) = gp.onVertex s x
    rw [hgm, hgp]
    exact h.splitUpper_layerMap hL hQ s hs x
  · show TopListsDiffer SD (X.upperLayer hL hQ) Yp
      (topTestList _ (fun a => gm.onVertex _ (f a)) tf d)
      (topTestList _ (fun a => gp.onVertex _ (f a)) tf (fun j => ident.onFace _ (tf j).2 (d j)))
    simp only [hgm, hgp]
    unfold TopListsDiffer topTestList at hdiff ⊢
    exact hdiff

end
end AEC
end

/-! ### From infra_12_3_up_plus -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:153-163
- step: (d) plus-child boundary extension: processing s ⊊ a by increasing cardinality, the induction hypothesis on the restriction to s ∪ {k} of the plus step and of the reference step lifts the boundary prescription onto the upper vertex; composing with the identification gives the minus boundary map; both extend b_η and the two test copies have equal reference images.
- excerpt: aec.tex 4714 "It remains to extend (14) to the children; merely choosing arbitrary isomorphisms of the new worlds would not suffice. First do this for the plus child. Process all proper subsets s ⊊ a in increasing cardinality. Consider the restriction of the plus step to the axes s ∪ {k} and the corresponding restriction of R_i → R_{i+1}. ... The restriction has at most n - 1 axes, so the induction hypothesis lifts this boundary prescription onto its upper vertex. ... Compose it with the given minus-to-plus boundary identification to obtain the minus boundary map. Both extend b_η, and the two copies of the test have equal reference images."
- note: assembly proved (Dec 15) from `infra_12_3_plus_family` (the plus boundary map) composed with the given identification for the minus child (4714 "Compose it with the given minus-to-plus boundary identification to obtain the minus boundary map"). REPAIR OF STUB DECOMPOSITION (Dec 15, restated): the branch world C is asked to be uniform at µ (4702 "All these objects have level µ"), which the restriction and gluing of the steps need; `infra_12_3_up_tree`'s hypothesis and its use in `infra_12_3_act_upper` are restated to match. Originally a piece of `infra_12_3_act_upper` (split (a)–(h) of its file note).
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_up_plus (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    (SD : StabilizedTypeDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} (hL : Admissible m L)
    (hQ : Q ⊆ L) (hup : UpwardClosed L Q) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
      (∀ m' < m + 1, ∀ L' : Set (Finset (Fin m')), Admissible m' L' →
          ExactBoundaryLiftingAt D m' L' μ) →
      ∀ {α β : Type u} {C : GeometricSystem K m L} {PC : C.IsPointed D}
        {f : α → (C.vertex Finset.univ).carrier}, C.UniformAt μ →
        ∀ (ch : BranchChildren D SD Q μ β PC f),
        PlusBoundaryExt ch := by
  have infra_12_3_plus_face (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
      {m : ℕ} {L Q : Set (Finset (Fin m))} (hL : Admissible m L) (hQ : Q ⊆ L)
      (hup : UpwardClosed L Q) :
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
        (∀ m' < m + 1, ∀ L' : Set (Finset (Fin m')), Admissible m' L' →
            ExactBoundaryLiftingAt D m' L' μ) →
        ∀ {C Y R R' : GeometricSystem K m L} (PC : C.IsPointed D) (PY : Y.IsPointed D)
          (PR : R.IsPointed D) (PR' : R'.IsPointed D), C.UniformAt μ → Y.UniformAt μ →
          R.UniformAt μ → R'.UniformAt μ →
          ∀ (i : GeometricArrow K C Y), i.IsPointed PC PY → i.IsStepOfShape Q μ →
          ∀ (r : GeometricArrow K R R'), r.IsPointed PR PR' → r.IsStepOfShape Q μ →
          ∀ (b : PrescribedBoundaryIso K C R), b.IsPointed PC PR →
          ∀ (s : Finset (Fin m)) (hs : s ≠ Finset.univ)
            (β : ∀ t, t ⊂ s → (Y.vertex t).carrier ≃[K.τ] (R'.vertex t).carrier),
            (∀ t ht, K.Strong (β t ht).toEmbedding) →
            (∀ t ht (a : D.M0.carrier), β t ht (PY.copy t a) = PR'.copy t a) →
            (∀ t ht (htu : t ≠ Finset.univ) (x : (C.vertex t).carrier),
              β t ht (i.onVertex t x) = r.onVertex t (b.onFace t htu x)) →
            (∀ t t' (ht : t ⊂ s) (ht' : t' ⊂ s) (htt : t ⊆ t') (y : (Y.vertex t).carrier),
              β t' ht' (Y.le htt y) = R'.le htt (β t ht y)) →
            ∃ βs : (Y.vertex s).carrier ≃[K.τ] (R'.vertex s).carrier,
              K.Strong βs.toEmbedding ∧ (∀ a : D.M0.carrier, βs (PY.copy s a) = PR'.copy s a) ∧
              (∀ x : (C.vertex s).carrier, βs (i.onVertex s x) = r.onVertex s (b.onFace s hs x)) ∧
              ∀ t (ht : t ⊂ s) (y : (Y.vertex t).carrier),
                βs (Y.le ht.subset y) = R'.le ht.subset (β t ht y) := by
    have hTu : EligibleSubclass Set.univ (Set.univ : Set Cardinal.{u}) :=
      ⟨fun _ _ => trivial, fun κ => ⟨κ, le_rfl, trivial⟩, ⟨fun _ _ _ => trivial⟩⟩
    refine ⟨eligibleTail Set.univ D.lam0, hTu.tail D.lam0, fun μ hμT hlift => ?_⟩
    have hμ : D.lam0 ≤ μ := hμT.2
    intro C Y R R' PC PY PR PR' hC hY hR hR' i hi hiQ r hr hrQ b hb s hs β hβs hβp hβe hβc
    let ι : Fin s.card ↪o Fin m := s.orderEmbOfFin rfl
    have hιs : (Finset.univ : Finset (Fin s.card)).map ι.toEmbedding = s := faceAxes_map_univ s
    have hk : s.card < m := by
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hs)
      simpa using this
    have hA : Admissible s.card (restrictFamily ι L) := infra_11_5_restrict_admissible hL ι
    have hQ' : restrictFamily ι Q ⊆ restrictFamily ι L := fun t ht => hQ ht
    have hup' : UpwardClosed (restrictFamily ι L) (restrictFamily ι Q) := fun t t' ht htt ht' =>
      hup _ _ ht (Finset.map_subset_map.2 htt) ht'
    have hne : ∀ t : Finset (Fin s.card), t.map ι.toEmbedding ≠ Finset.univ := fun t h =>
      hs (Finset.eq_univ_of_forall fun x => by
        have hx : x ∈ t.map ι.toEmbedding := h ▸ Finset.mem_univ x
        rw [← hιs]; exact Finset.map_subset_map.2 (Finset.subset_univ t) hx)
    have hlt : ∀ t : Finset (Fin s.card), t ≠ Finset.univ → t.map ι.toEmbedding ⊂ s := fun t ht =>
      by
        have h1 := (Finset.map_ssubset_map (f := ι.toEmbedding)).2 (Finset.ssubset_univ_iff.2 ht)
        rwa [hιs] at h1
    obtain ⟨i', hi'v, hi'p, hi'Q⟩ := infra_12_3_pf_restrict K D hD hls0 hμ PC PY hC hY i hi hiQ ι hA
    obtain ⟨r', hr'v, hr'p, hr'Q⟩ := infra_12_3_pf_restrict K D hD hls0 hμ PR PR' hR hR' r hr hrQ ι hA
    obtain ⟨Z1, PZ1, hZ1, a1, b1, ha1, hb1, hab1, hpa1, hpb1⟩ :=
      infra_12_3_pf_glue K D hD hls0 hA hQ' hup' _ _ ⟨hC.1, fun t ht => hC.2 _ _⟩
        ⟨hY.1, fun t ht => hY.2 _ _⟩ i' hi'p hi'Q
    obtain ⟨Z2, PZ2, hZ2, a2, b2, ha2, hb2, hab2, hpa2, hpb2⟩ :=
      infra_12_3_pf_glue K D hD hls0 hA hQ' hup' _ _ ⟨hR.1, fun t ht => hR.2 _ _⟩
        ⟨hR'.1, fun t ht => hR'.2 _ _⟩ r' hr'p hr'Q
    let α : ∀ t, ((C.restrictAxes ι hA).vertex t).carrier ≃[K.τ] ((R.restrictAxes ι hA).vertex t).carrier :=
      fun t => b.onFace (t.map ι.toEmbedding) (hne t)
    let β' : ∀ t, t ≠ Finset.univ →
        ((Y.restrictAxes ι hA).vertex t).carrier ≃[K.τ] ((R'.restrictAxes ι hA).vertex t).carrier :=
      fun t ht => β (t.map ι.toEmbedding) (hlt t ht)
    obtain ⟨h, hhp, hcast, hwith⟩ := infra_12_3_pf_boundary K D _ _ _ _ i' r' PZ1 PZ2 a1 b1 a2 b2
      ha1 hb1 hab1 hpa1 hpb1 ha2 hb2 hab2 hpa2 hpb2 α (fun t c => hb _ _ c)
      (fun {t t'} htt x => DFunLike.congr_fun (b.comm _ _ (hne t) (hne t') _) x) β'
      (fun t ht c => hβp _ _ c) (fun t t' ht ht' htt y => hβc _ _ _ _ _ y)
      (fun t ht x => by
        show β _ _ (i'.onVertex t x) = r'.onVertex t (b.onFace _ _ x)
        rw [hi'v, hr'v]
        exact hβe _ _ (hne t) x)
    obtain ⟨e, hes, hep, heh, hec⟩ := hlift (s.card + 1) (by omega) _ (Admissible.step hA hQ' hup')
      Z1 Z2 PZ1 PZ2 hZ1 hZ2 h hhp
    obtain ⟨βt, hβts, hβtp, hβtf, hβtc⟩ := infra_12_3_pf_readoff K D _ _ _ _ i' r' PZ1 PZ2 a1 b1 a2 b2
      ha1 hb1 hab1 hpa1 hpb1 ha2 hb2 hab2 hpa2 hpb2 α (fun t c => hb _ _ c)
      (fun {t t'} htt x => DFunLike.congr_fun (b.comm _ _ (hne t) (hne t') _) x) β'
      (fun t ht c => hβp _ _ c) (fun t t' ht ht' htt y => hβc _ _ _ _ _ y)
      (fun t ht x => by
        show β _ _ (i'.onVertex t x) = r'.onVertex t (b.onFace _ _ x)
        rw [hi'v, hr'v]
        exact hβe _ _ (hne t) x) h hcast hwith e hep heh hec
    let βu : (Y.vertex (Finset.univ.map ι.toEmbedding)).carrier ≃[K.τ]
        (R'.vertex (Finset.univ.map ι.toEmbedding)).carrier := βt
    let βs : (Y.vertex s).carrier ≃[K.τ] (R'.vertex s).carrier :=
      (R'.leEquiv hιs).comp (βu.comp (Y.leEquiv hιs).symm)
    have hβs : ∀ y, βs y = R'.le hιs.le (βt (Y.le hιs.ge y)) := fun y => rfl
    refine ⟨βs, strong_of_equiv K βs (Y.inK s), fun a => ?_, fun x => ?_, fun t ht y => ?_⟩
    · rw [hβs, show Y.le hιs.ge (PY.copy s a) = PY.copy _ a from
        DFunLike.congr_fun (PY.copy_comm hιs.ge) a]
      rw [show βt (PY.copy _ a) = PR'.copy _ a from hβtp a]
      exact DFunLike.congr_fun (PR'.copy_comm hιs.le) a
    · rw [hβs]
      have h1 : Y.le hιs.ge (i.onVertex s x) = i'.onVertex Finset.univ (C.le hιs.ge x) := by
        rw [hi'v]
        exact (DFunLike.congr_fun (i.comm hιs.ge) x).symm
      rw [h1]
      erw [hβtf (C.le hιs.ge x)]
      have h2 : α Finset.univ (C.le hιs.ge x) = R.le hιs.ge (b.onFace s hs x) :=
        DFunLike.congr_fun (b.comm _ _ hs (hne _) hιs.ge) x
      rw [h2, hr'v]
      erw [show r.onVertex _ (R.le hιs.ge (b.onFace s hs x)) =
        R'.le hιs.ge (r.onVertex s (b.onFace s hs x)) from DFunLike.congr_fun (r.comm hιs.ge) _]
      rw [infra_11_5_le_le R' hιs.ge hιs.le (Finset.Subset.refl s), R'.le_refl]
      rfl
    · obtain ⟨t', rfl⟩ := faceAxes_exists_map ht.subset
      have ht' : t' ≠ Finset.univ := by
        rintro rfl
        exact (ne_of_ssubset ht) hιs
      rw [hβs, infra_11_5_le_le Y ht.subset hιs.ge (Finset.map_subset_map.2 (Finset.subset_univ t'))]
      rw [show βt (Y.le (Finset.map_subset_map.2 (Finset.subset_univ t')) y) =
        R'.le (Finset.map_subset_map.2 (Finset.subset_univ t')) (β _ ht y) from hβtc t' ht' y]
      exact infra_11_5_le_le R' _ _ _ _
  have infra_12_3_plus_family (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
      {m : ℕ} {L Q : Set (Finset (Fin m))} (hL : Admissible m L) (hQ : Q ⊆ L)
      (hup : UpwardClosed L Q) :
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T,
        (∀ m' < m + 1, ∀ L' : Set (Finset (Fin m')), Admissible m' L' →
            ExactBoundaryLiftingAt D m' L' μ) →
        ∀ {C Y R R' : GeometricSystem K m L} (PC : C.IsPointed D) (PY : Y.IsPointed D)
          (PR : R.IsPointed D) (PR' : R'.IsPointed D), C.UniformAt μ → Y.UniformAt μ →
          R.UniformAt μ → R'.UniformAt μ →
          ∀ (i : GeometricArrow K C Y), i.IsPointed PC PY → i.IsStepOfShape Q μ →
          ∀ (r : GeometricArrow K R R'), r.IsPointed PR PR' → r.IsStepOfShape Q μ →
          ∀ (b : PrescribedBoundaryIso K C R), b.IsPointed PC PR →
          ∃ b' : PrescribedBoundaryIso K Y R', b'.IsPointed PY PR' ∧
            ∀ (s : Finset (Fin m)) (hs : s ≠ Finset.univ) (x : (C.vertex s).carrier),
              b'.onFace s hs (i.onVertex s x) = r.onVertex s (b.onFace s hs x) := by
    obtain ⟨T, hT, hface⟩ := infra_12_3_plus_face K D hD hD0 hls0 hL hQ hup
    refine ⟨T, hT, fun μ hμ hlift => ?_⟩
    intro C Y R R' PC PY PR PR' hC hY hR hR' i hi hiQ r hr hrQ b hb
    have hne : ∀ {t t' : Finset (Fin m)}, t' ⊂ t → t' ≠ Finset.univ := fun h =>
      (lt_of_lt_of_le h (Finset.subset_univ _)).ne
    have hstage : ∀ n : ℕ, ∃ G : ∀ t : Finset (Fin m), t ≠ Finset.univ → t.card < n →
        (Y.vertex t).carrier ≃[K.τ] (R'.vertex t).carrier,
        (∀ t ht hn a, G t ht hn (PY.copy t a) = PR'.copy t a) ∧
        (∀ t ht hn x, G t ht hn (i.onVertex t x) = r.onVertex t (b.onFace t ht x)) ∧
        (∀ t t' ht ht' hn hn' (htt : t ⊆ t') y,
          G t' ht' hn' (Y.le htt y) = R'.le htt (G t ht hn y)) := by
      intro n
      induction n with
      | zero =>
        exact ⟨fun t _ hn => absurd hn (Nat.not_lt_zero _), fun t _ hn => absurd hn (Nat.not_lt_zero _),
          fun t _ hn => absurd hn (Nat.not_lt_zero _), fun t _ _ _ hn => absurd hn (Nat.not_lt_zero _)⟩
      | succ n ih =>
        obtain ⟨G, hGp, hGe, hGc⟩ := ih
        have hβ : ∀ t (ht : t ≠ Finset.univ) (hle : t.card ≤ n), ∃ βs : (Y.vertex t).carrier ≃[K.τ] (R'.vertex t).carrier,
            K.Strong βs.toEmbedding ∧ (∀ a : D.M0.carrier, βs (PY.copy t a) = PR'.copy t a) ∧
            (∀ x : (C.vertex t).carrier, βs (i.onVertex t x) = r.onVertex t (b.onFace t ht x)) ∧
            ∀ t' (ht' : t' ⊂ t) (y : (Y.vertex t').carrier),
              βs (Y.le ht'.subset y) = R'.le ht'.subset
                (G t' (hne ht') (lt_of_lt_of_le (Finset.card_lt_card ht') hle) y) := by
          intro t ht hle
          exact hface μ hμ hlift PC PY PR PR' hC hY hR hR' i hi hiQ r hr hrQ b hb t ht
            (fun t' ht' => G t' (hne ht') (lt_of_lt_of_le (Finset.card_lt_card ht') hle))
            (fun t' ht' => strong_of_equiv K _ (Y.inK t'))
            (fun t' ht' a => hGp _ _ _ a) (fun t' ht' htu x => hGe _ _ _ x)
            (fun t₁ t₂ h₁ h₂ h₁₂ y => hGc _ _ _ _ _ _ h₁₂ y)
        let G' : ∀ t : Finset (Fin m), t ≠ Finset.univ → t.card < n + 1 →
            (Y.vertex t).carrier ≃[K.τ] (R'.vertex t).carrier := fun t ht hn =>
          if h : t.card < n then G t ht h else Classical.choose (hβ t ht (Nat.lt_succ_iff.mp hn))
        have hold : ∀ t ht hn (h : t.card < n), G' t ht hn = G t ht h := fun t ht hn h => by
          dsimp only [G']
          rw [dite_eq_left_of_eq_true (eq_true h)]
        have hnew : ∀ t ht hn (h : ¬ t.card < n),
            G' t ht hn = Classical.choose (hβ t ht (Nat.lt_succ_iff.mp hn)) := fun t ht hn h => by
          dsimp only [G']
          rw [dite_eq_right_of_eq_false (eq_false h)]
        refine ⟨G', fun t ht hn a => ?_, fun t ht hn x => ?_, fun t t' ht ht' hn hn' htt y => ?_⟩
        · by_cases h : t.card < n
          · rw [hold t ht hn h]; exact hGp _ _ _ a
          · rw [hnew t ht hn h]; exact (Classical.choose_spec (hβ t ht (Nat.lt_succ_iff.mp hn))).2.1 a
        · by_cases h : t.card < n
          · rw [hold t ht hn h]; exact hGe _ _ _ x
          · rw [hnew t ht hn h]; exact (Classical.choose_spec (hβ t ht (Nat.lt_succ_iff.mp hn))).2.2.1 x
        · by_cases h' : t'.card < n
          · have h : t.card < n := lt_of_le_of_lt (Finset.card_le_card htt) h'
            rw [hold t' ht' hn' h', hold t ht hn h]
            exact hGc _ _ _ _ _ _ htt y
          · by_cases h : t.card < n
            · have hss : t ⊂ t' := by
                refine Finset.ssubset_iff_subset_ne.2 ⟨htt, fun e => h' (e ▸ h)⟩
              rw [hnew t' ht' hn' h', hold t ht hn h]
              exact (Classical.choose_spec (hβ t' ht' (Nat.lt_succ_iff.mp hn'))).2.2.2 t hss y
            · have hc : t'.card ≤ t.card := by omega
              obtain rfl : t = t' := Finset.eq_of_subset_of_card_le htt hc
              rw [Y.le_refl, R'.le_refl]
              rfl
    obtain ⟨G, hGp, hGe, hGc⟩ := hstage (m + 1)
    have hlt : ∀ t : Finset (Fin m), t.card < m + 1 := fun t =>
      Nat.lt_succ_of_le ((Finset.card_le_univ t).trans_eq (Fintype.card_fin m))
    refine ⟨{ onFace := fun t ht => G t ht (hlt t)
              onFace_strong := fun t ht => strong_of_equiv K _ (Y.inK t)
              comm := fun t t' ht ht' htt => by
                ext y
                exact hGc _ _ _ _ _ _ htt y }, fun t ht a => hGp _ _ _ a, fun t ht x => hGe _ _ _ x⟩
  obtain ⟨T, hT, hfam⟩ := infra_12_3_plus_family K D hD hD0 hls0 hL hQ hup
  refine ⟨T, hT, fun μ hμ hlift α β C PC f hC ch => ?_⟩
  intro R R' PR PR' hR hR' r hr hrs b hb
  obtain ⟨bp, hbp, hbe⟩ := hfam μ hμ hlift PC (ch.P true) PR PR' hC (ch.uniform true) hR hR'
    (ch.inc true) (ch.inc_pointed true) (ch.inc_step true) r hr hrs b hb
  let bm : PrescribedBoundaryIso K (ch.child false) R' :=
    { onFace := fun s hs => (bp.onFace s hs).comp (ch.ident.onFace s hs)
      onFace_strong := fun s hs =>
        K.strong_trans _ _ (ch.ident.onFace_strong s hs) (bp.onFace_strong s hs)
      comm := fun s t hs ht hst => by
        ext x
        show bp.onFace t ht (ch.ident.onFace t ht ((ch.child false).le hst x)) =
          R'.le hst (bp.onFace s hs (ch.ident.onFace s hs x))
        rw [show ch.ident.onFace t ht ((ch.child false).le hst x) =
          (ch.child true).le hst (ch.ident.onFace s hs x) from
          DFunLike.congr_fun (ch.ident.comm s t hs ht hst) x]
        exact DFunLike.congr_fun (bp.comm s t hs ht hst) _ }
  refine ⟨fun c => match c with | false => bm | true => bp, fun c => ?_, fun c s hs x => ?_,
    fun j => ?_⟩
  · cases c
    · intro s hs a
      show bp.onFace s hs (ch.ident.onFace s hs ((ch.P false).copy s a)) = _
      rw [ch.ident_pointed]
      exact hbp s hs a
    · exact hbp
  · cases c
    · show bp.onFace s hs (ch.ident.onFace s hs ((ch.inc false).onVertex s x)) = _
      rw [ch.ident_inc]
      exact hbe s hs x
    · exact hbe s hs x
  · show bp.onFace _ _ (ch.ident.onFace _ _ (ch.test false j)) = bp.onFace _ _ (ch.test true j)
    rw [ch.ident_test]

end
end AEC
end

/-! ### From infra_12_3_up_tree -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:119-121
- step: the tree of branch worlds and the reference chain of height ϵ < µ⁺ with invariant (14) and opposite comparisons at every splitting node, by transfinite recursion: the root X⁻, successor stages from the return transport and the plus-child boundary extension, limit stages from unions.
- excerpt: aec.tex 4698 "We construct a binary tree of branch worlds C_η in G_L, for η ∈ ≤ϵ2, and a single increasing reference chain (R_i: i ≤ ϵ) in that scheme."; 4706 "Start with C_∅ = R_0 = X⁻ and the identity boundary map. Suppose the objects at level i have been constructed."; 4716 "Thus the invariant persists. No assertion that a limit inclusion is itself a step of shape Q is needed. At its next successor stage a fresh step of that shape is available over the union by categoricity."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of its file note). This is the recursion that combines stages (c) `infra_12_3_up_return`, (d) `infra_12_3_up_plus` and (e) `infra_12_3_up_limit`; they enter as hypotheses so that each stage is its own node. Split (Dec 15, REPAIR OF STUB DECOMPOSITION) into (t0) the stages StrictTree (Section12/StrictTree.lean: coherent trees of strict height ℓ, restriction, agreement, top-level data), (t1) `infra_12_3_tree_succ`, (t2) `infra_12_3_tree_limit`, (t3) the recursion `infra_12_3_tree_zorn` with `infra_12_3_tree_root`, `infra_12_3_tree_extend`, `infra_12_3_tree_union`, and (t4) `infra_12_3_tree_out` with this assembly.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_3_act_upper -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:72-77
- step: upper test present: split off the last axis k (X⁻ → Y⁻, X⁺ → Y⁺, steps of shape Q in G_L on a), take failing lists (13) f from X⁻ and d⁻ from the proper upper vertices, build the binary tree of branch worlds and the reference chain with boundary maps (14), lift at the leaves by the induction hypothesis, and contradict the orbit bound of Lemma 6.1.
- excerpt: aec.tex 4682 "Write the axis set as a ∪ \{k\}, with k last and \textbar a\textbar{} = n - 1. Splitting off k writes the two systems as $X^{-} \longrightarrow Y^{-}, X^{+} \longrightarrow Y^{+}$ in the scheme $ G_{L}$ on a."; 4690 "If joint comparison fails, choose bounded lists f from $ X^{-}$ and $ d^{-}$ from the proper vertices of $ Y^{-}$ witnessing failure"; 4698 "We construct a binary tree of branch worlds"; 4720 "Consequently the $ 2^{ϵ}$ lists $ j_{η} (f_{η}) $ lie in different orbits over A. This contradicts the bound χ."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15, split): assembly proved from (a) `infra_12_3_up_scale`, (b) `infra_12_3_up_failing`, the tree `infra_12_3_up_tree` (from (c) `infra_12_3_up_return`, (d) `infra_12_3_up_plus`, (e) `infra_12_3_up_limit`), (f) `infra_12_3_up_leaf`, (g) `infra_12_3_up_separate`, (h) `infra_12_3_up_count`: a failure of joint comparison yields the children (13), the tree of height ϵ, the leaf isomorphisms and 2^ϵ separated lists, against Lemma 6.1. Levels: intersection of the stubs' eligible subclasses (`EligibleSubclass.inter`). Definitions in UpperTree.lean.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): case of `infra_12_3_active` on one more axis with some occurrence face containing the last axis. Next split (machinery in SplitLastAxis.lean, BranchTree.lean; scale `TreeScale` and orbit bound `general_lemma_6_1_scheme` as in Claim 11.10): (a) levels and scale (4696: σ, χ^σ = χ, ϵ least with 2^ϵ > χ, 2^ϵ < µ); (b) failing lists (13) and the working-diagram difference (4690–4696); (c) successor stage: return isomorphism X⁻ ≃ C_η taking f to f_η and the two children with opposite comparisons (4706–4712); (d) plus-child boundary extension over s ⊊ a by the induction hypothesis on s ∪ {k} (4714); (e) limit stage by unions (4716, Lemma 11.5); (f) leaf isomorphisms j_η : C_η ≃ R_ϵ (4718); (g) separation of the 2^ϵ lists j_η(f_η) over A (4720); (h) the count contradiction.
-/

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_12_3_act_upper (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    (SD : StabilizedTypeDiagram K) {m : ℕ}
    {L Q : Set (Finset (Fin m))} (hL : Admissible m L) (hQ : Q ⊆ L) (hup : UpwardClosed L Q)
    (htop : Finset.univ ∈ extendFamily m L Q) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, (∀ m' < m + 1, ∀ L' : Set (Finset (Fin m')), Admissible m' L' →
          ExactBoundaryLiftingAt D m' L' μ) →
      ∀ (X Y : GeometricSystem K (m + 1) (extendFamily m L Q))
        (PX : X.IsPointed D) (PY : Y.IsPointed D), X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin (m + 1)) // s ≠ Finset.univ},
            (X.vertex s.1).carrier),
          #α < μ → (∃ i, Fin.last m ∈ (occ i).1.1) → h.JointDiagramAt SD occ := by
  have infra_12_3_up_limit (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
      {m : ℕ} {L : Set (Finset (Fin m))} (hL : Admissible m L) :
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧ ∀ μ ∈ T, ChainUnionAt D m L μ := by
    classical
    obtain ⟨T0, hT0, -⟩ := infra_11_9_sc_root_iso K D hD hD0 hls0 hL
    refine ⟨_, hT0.tail ℵ₀, fun μ hμ => ?_⟩
    have hμinf : ℵ₀ ≤ μ := hμ.2
    intro I _ _ _ hI Z PZ hZ inc hinc hcoh
    have hcard : ∀ i, (Z i).LargeVertices D := fun i t => by
      rw [← D.card_eq]; exact Cardinal.mk_le_of_injective ((PZ i).copy t).injective
    let F : ∀ {i j : I}, i ≤ j → PointedSystemMap (PZ i) (PZ j) :=
      fun {i j} h => (inc i j h).toPointedSystemMap (hinc i j h)
    have hF : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t,
        (F (hij.trans hjk)).onVertex t = ((F hjk).onVertex t).comp ((F hij).onVertex t) := by
      intro i j k hij hjk t
      ext x
      exact (hcoh i j k hij hjk t x).symm
    obtain ⟨U, PU, g0, hU, hg0, hcov0, hpiece0⟩ := infra_11_5_union_system_inf K D hD hls0 hL μ
      hμinf I Z PZ hZ F hF (Or.inl hI.le) (fun i => (Z i).piece) (fun i => (PZ i).piece_witnessing)
      (fun {i j} hij s hs => (inc i j hij).extends_piece s hs)
    let GE : ∀ i, PointedSystemEmb (PZ i) PU := fun i =>
      { onVertex := (g0 i).onVertex
        onVertex_strong := (g0 i).onVertex_strong
        comm := (g0 i).comm
        pointed := (g0 i).pointed }
    let G : ∀ i, GeometricArrow K (Z i) U := fun i =>
      (GE i).toGeometricArrow hD hls0 (hcard i) (fun s hs => by
        rintro _ ⟨x, hx, rfl⟩
        rw [hpiece0 s hs]
        exact Set.mem_iUnion.2 ⟨i, x, hx, rfl⟩)
    refine ⟨U, PU, hU, G, fun i => (g0 i).pointed, fun i j h t x => ?_, fun t y => hcov0 t y⟩
    exact DFunLike.congr_fun (hg0 h t) x
  have infra_12_3_up_scale (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
      {m : ℕ} {L : Set (Finset (Fin m))} (hL : Admissible m L) :
      ∃ (W : WorkingScheme K (glShape m)) (_ : IsWorkingPackage W) (Gb : GLSchemeBase W D m L)
        (Pd : TermPresentationData W) (T : Set Cardinal.{u}),
        EligibleSubclass Set.univ T ∧ T ⊆ W.eligible ∧ ∀ μ ∈ T, μ.IsStrongLimit ∧
          ∀ σ : Cardinal.{u}, ℵ₀ ≤ σ → σ < μ →
            ∃ sc : TreeScale μ, sc.σ = σ ∧ #(Σ v, Pd.fs.Lab v) + σ < sc.χ := by
    classical
    obtain ⟨T9, hT9, h9⟩ := infra_11_9_remaining K D hD hD0 hls0 hL
    obtain ⟨Tr, hTr, hroot⟩ := infra_11_9_sc_root_iso K D hD hD0 hls0 hL
    have hcat : ∀ μ ∈ T9 ∩ Tr, GLCategoricalAt D m L μ := fun μ hμ =>
      infra_11_9_sc_categorical K D (h9 μ hμ.1).1 (hroot μ hμ.2)
    obtain ⟨W, hpack, hTW, hne, face, huni, hreal, hperm, harr⟩ :=
      proposition_11_7 K D hD hD0 hls0 hL Set.univ (T9 ∩ Tr) (hT9.inter hTr) hcat
    let Gb : GLSchemeBase W D m L := ⟨face, fun μ hμ X => (huni μ hμ X).1, hreal, hperm, harr⟩
    obtain ⟨Pd⟩ := hpack.presentations.exists_data
    have hWu : EligibleSubclass Set.univ W.eligible := hTW.trans (hT9.inter hTr)
    have hT2 := hWu.tail (Order.succ #(Σ v, Pd.fs.Lab v))
    refine ⟨W, hpack, Gb, Pd, _, (infra_11_10_strong_part hT2).trans hT2,
      fun μ hμ => hμ.1.1, fun μ hμ => ⟨hμ.2, fun σ hσ hσμ => ?_⟩⟩
    have hlabμ : #(Σ v, Pd.fs.Lab v) < μ := Order.succ_le_iff.mp hμ.1.2
    exact exists_treeScale_of_strongLimit hμ.2 σ hσ hσμ _
      (add_lt_of_lt (hσ.trans hσμ.le) hlabμ hσμ)
  have infra_12_3_up_tree (K : AbstractElementaryClass.{u}) (D : MinimalTypeData K)
      (SD : StabilizedTypeDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
      {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D) (hX : X.UniformAt μ)
      (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f)
      (hret : ReturnTransport D SD Q μ PX f ch0)
      (hplus : ∀ {C : GeometricSystem K m L} {PC : C.IsPointed D}
        {f' : α → (C.vertex Finset.univ).carrier}, C.UniformAt μ →
        ∀ (ch : BranchChildren D SD Q μ β PC f'), PlusBoundaryExt ch)
      (hlim : ChainUnionAt D m L μ) (ϵ : Ordinal.{u}) (hϵ : ϵ.card < μ) :
      ∃ Tr : BranchTree K D L Q μ ϵ β X f, Tr.Splits SD := by
    obtain ⟨T⟩ := infra_12_3_tree_zorn K D SD PX hX f ch0 hret hplus hlim ϵ hϵ
    exact infra_12_3_tree_out T
  classical
  obtain ⟨W, hpack, Gb, Pd, Ta, hTa, hTaW, hsc⟩ := infra_12_3_up_scale K D hD hD0 hls0 hL
  obtain ⟨Tb, hTb, hfailT⟩ := infra_12_3_up_failing K D hD hD0 hls0 SD hL hQ hup htop
  obtain ⟨Tc, hTc, hretT⟩ := infra_12_3_up_return K D hD hD0 hls0 SD hL hQ hup W hpack Gb
  obtain ⟨Td, hTd, hplusT⟩ := infra_12_3_up_plus K D hD hD0 hls0 SD hL hQ hup
  obtain ⟨Te, hTe, hlimT⟩ := infra_12_3_up_limit K D hD hD0 hls0 hL
  obtain ⟨Tg, hTg, hsepT⟩ := infra_12_3_up_separate K D hD hD0 hls0 SD (Q := Q) hL W hpack Gb
  have hT := ((((hTa.inter hTb).inter hTc).inter hTd).inter hTe).inter hTg
  refine ⟨_, hT, ?_⟩
  rintro μ ⟨⟨⟨⟨⟨hμa, hμb⟩, hμc⟩, hμd⟩, hμe⟩, hμg⟩ hlift X Y PX PY hX hY h hh α occ hα hu
  by_contra hfail
  obtain ⟨PXm, hXm, αf, β, f, σ, hσ, hσμ, hαf, hβ, ⟨ch0⟩⟩ :=
    hfailT μ hμb X Y PX PY hX hY h hh occ hα hu hfail
  obtain ⟨hSL, hscale⟩ := hsc μ hμa
  obtain ⟨sc, hscσ, hlab⟩ := hscale σ hσ hσμ
  subst hscσ
  have hμW : μ ∈ W.eligible := hTaW hμa
  have hεμ : sc.ε.ord.card < μ := by
    rw [Cardinal.card_ord]; exact sc.eps_le.trans_lt sc.chi_lt
  obtain ⟨Tr, hTr⟩ := infra_12_3_up_tree K D SD PXm hXm f ch0
    (hretT μ hμc hμW PXm hXm f ch0 (hαf.trans_lt hσμ)) (fun hC ch => hplusT μ hμd hlift hC ch)
    (hlimT μ hμe) sc.ε.ord hεμ
  have hleaf : ∀ η, Tr.LeafIsoAt η := fun η =>
    infra_12_3_up_leaf K D (hlift m (Nat.lt_succ_self m) L hL) Tr η
  obtain ⟨F, hcard, hsep⟩ := hsepT μ hμg hμW sc hαf hβ Tr hTr hleaf
  exact infra_12_3_up_count W Pd hμW hlab hαf F hcard hsep

end
end AEC
end

/-! ### From infra_12_3_active -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:70
- step: top label active: split off the last axis k, read both systems as steps of shape Q in G_L on a, and refute a failing comparison by the binary tree of branch worlds and the orbit bound of Lemma 6.1.
- excerpt: aec.tex 4680 "We may assume the top label is active."; 4682 "Write the axis set as a ∪ \{k\}, with k last and \textbar a\textbar{} = n - 1. Splitting off k writes the two systems as $X^{-} \longrightarrow Y^{-}, X^{+} \longrightarrow Y^{+}$ in the scheme $ G_{L}$ on a."; "If joint comparison fails, choose bounded lists f from $ X^{-}$ and $ d^{-}$ from the proper vertices of $ Y^{-}$ witnessing failure"; "We construct a binary tree of branch worlds $ C_{η}$ in $ G_{L},$ for η ∈ ≤ϵ2, and a single increasing reference chain $ (R_{i}: i ≤$ ϵ)"
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): active-top case of `infra_12_3_above` (aec.tex 4682–4760). Open; next split (once Section 12's step-of-shape-Q systems in G_L, branch worlds and the reference chain are definitions): splitting off the last axis, the failing lists (13), the tree of branch worlds with boundary maps (14), the successor and limit stages, and the orbit-count contradiction.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15, split): assembly by cases on the admissible family: zero axes (`infra_12_3_act_zero`); on one more axis, no occurrence on a face containing the last axis (`infra_12_3_act_lower`, aec.tex 4694) or some upper test (`infra_12_3_act_upper`, the tree argument 4682–4720). Levels: the upper class intersected with the tail of the lower threshold.
- note: INTERPRETATION (Dec 15, restating an over-strong statement): the bound σ of the compared diagram is infinite (`hσinf : aleph0 ≤ σ`); aec.tex 1745 (Proposition 4.2) "t(σ) > ℓ + σ a categoricity cardinal for every infinite σ" (bounded diagrams are defined for infinite bounds only) and 4696 "Choose an infinite cardinal σ < µ bounding the lengths of the lists."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_3_above -/
section
/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:56-62
- step: Assume exact geometric boundary lifting for all allowed shapes on fewer than n axes.
- excerpt: Assume exact geometric boundary lifting for all allowed shapes on fewer than n axes. At a sufficiently closed uniform level, a prescribed boundary isomorphism between two n-axis systems preserves the bounded K-diagram of every occurrence-tagged boundary list, computed in the respective top models.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): assembled by cases on the top label (aec.tex 4680 "If the top label is inactive ... We may assume the top label is active.") from `infra_12_3_inactive` and `infra_12_3_active`.
- note: INTERPRETATION (Dec 15, restating an over-strong statement): the bound σ of the compared diagram is infinite (`hσinf : aleph0 ≤ σ`); aec.tex 1745 (Proposition 4.2) "t(σ) > ℓ + σ a categoricity cardinal for every infinite σ" (bounded diagrams are defined for infinite bounds only) and 4696 "Choose an infinite cardinal σ < µ bounding the lengths of the lists."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_12_3_remaining -/
section
/-!
# Hole tip `infra_12_3_remaining`

The cardinals above the joint-comparison threshold are an unbounded class.
- note: INTERPRETATION (Dec 15, restating an over-strong statement): the bound σ of the compared diagram is infinite (`hσinf : aleph0 ≤ σ`); aec.tex 1745 (Proposition 4.2) "t(σ) > ℓ + σ a categoricity cardinal for every infinite σ" (bounded diagrams are defined for infinite bounds only) and 4696 "Choose an infinite cardinal σ < µ bounding the lengths of the lists."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal Set

theorem infra_12_3_remaining (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) (SD : StabilizedTypeDiagram K) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, (∀ m < n, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
          ExactBoundaryLiftingAt D m L' μ) →
      ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
        X.UniformAt μ → Y.UniformAt μ →
        ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
        ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
            (X.vertex s.1).carrier),
          #α < μ →
          ∀ (σ : Cardinal.{u}) (hσ : #α ≤ σ) (hσinf : aleph0 ≤ σ)
            (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
            (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
            SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
              (fun i => X.le (Finset.subset_univ _) (occ i).2)
              (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2)) := by
  have infra_12_3_inactive (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) (SD : StabilizedTypeDiagram K) {n : ℕ}
      {L : Set (Finset (Fin n))} (hL : Admissible n L) (htop : Finset.univ ∉ L) :
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
        ∀ μ ∈ T, (∀ m < n, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
            ExactBoundaryLiftingAt D m L' μ) →
        ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
          X.UniformAt μ → Y.UniformAt μ →
          ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
          ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
              (X.vertex s.1).carrier),
            #α < μ →
            ∀ (σ : Cardinal.{u}) (hσ : #α ≤ σ) (hσinf : aleph0 ≤ σ)
              (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
              (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
              SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
                (fun i => X.le (Finset.subset_univ _) (occ i).2)
                (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2)) := by
    cases n with
    | zero =>
      exfalso
      obtain ⟨a, ha⟩ := hL.exists_largest (Finset.univ : Finset (Fin 0))
      apply htop
      rw [Finset.univ_eq_empty, ← Finset.eq_empty_of_isEmpty a]
      exact ha.1
    | succ m =>
      obtain ⟨T, hT, hlift⟩ := infra_12_2_succ_inactive K D hD hD0 hls0 m hL htop
      refine ⟨T, hT, ?_⟩
      intro μ hμ _ X Y PX PY hX hY h hh α occ hα σ hσ hσinf hXc hYc
      obtain ⟨e, hes, -, hagree, hsq⟩ := hlift μ hμ X Y PX PY hX hY h hh
      refine SD.of_strong hσ (X.inK _) (Y.inK _) hXc hYc _ _ (e Finset.univ).toEmbedding hσinf
        (hes _) ?_
      intro i
      show e Finset.univ (X.le _ (occ i).2) = _
      rw [hsq (occ i).1.1 Finset.univ (Finset.subset_univ _) (occ i).2,
        hagree (occ i).1.1 (occ i).1.2 (occ i).2]
  have infra_12_3_active (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) (SD : StabilizedTypeDiagram K) {n : ℕ}
      {L : Set (Finset (Fin n))} (hL : Admissible n L) (htop : Finset.univ ∈ L) :
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
        ∀ μ ∈ T, (∀ m < n, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
            ExactBoundaryLiftingAt D m L' μ) →
        ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
          X.UniformAt μ → Y.UniformAt μ →
          ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
          ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
              (X.vertex s.1).carrier),
            #α < μ →
            ∀ (σ : Cardinal.{u}) (hσ : #α ≤ σ) (hσinf : aleph0 ≤ σ)
              (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
              (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
              SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
                (fun i => X.le (Finset.subset_univ _) (occ i).2)
                (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2)) := by
    have infra_12_3_act_zero (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
        (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
        (SD : StabilizedTypeDiagram K) :
        ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
          ∀ μ ∈ T, ∀ (X Y : GeometricSystem K 0 ({∅} : Set (Finset (Fin 0))))
            (PX : X.IsPointed D) (PY : Y.IsPointed D), X.UniformAt μ → Y.UniformAt μ →
            ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
            ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin 0) // s ≠ Finset.univ},
                (X.vertex s.1).carrier),
              #α < μ → h.JointDiagramAt SD occ := by
      obtain ⟨T, hT, hlift⟩ := infra_12_2_step_zero K D hD hD0 hls0
        (L := ({∅} : Set (Finset (Fin 0)))) Admissible.nil
      refine ⟨T, hT, fun μ hμ X Y PX PY hX hY h hh α occ hα σ hσ hσinf hXc hYc => ?_⟩
      obtain ⟨e, he, -, -, -⟩ := hlift μ hμ X Y PX PY hX hY h hh
      have huniv : ∀ s : Finset (Fin 0), s = Finset.univ := fun s => Subsingleton.elim _ _
      exact SD.of_strong hσ (X.inK _) (Y.inK _) hXc hYc _ _ (e Finset.univ).toEmbedding hσinf (he _)
        (fun i => absurd (huniv _) (occ i).1.2)
    have infra_12_3_act_lower (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
        (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
        (SD : StabilizedTypeDiagram K) {m : ℕ}
        {L Q : Set (Finset (Fin m))} (hL : Admissible m L) (hQ : Q ⊆ L) (hup : UpwardClosed L Q) :
        ∃ θ : Cardinal.{u}, ∀ μ, θ ≤ μ →
          ∀ (X Y : GeometricSystem K (m + 1) (extendFamily m L Q))
            (PX : X.IsPointed D) (PY : Y.IsPointed D), X.UniformAt μ → Y.UniformAt μ →
            ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
            ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin (m + 1)) // s ≠ Finset.univ},
                (X.vertex s.1).carrier),
              (∀ i, Fin.last m ∉ (occ i).1.1) → h.JointDiagramAt SD occ := by
      obtain ⟨lam, hvc⟩ := infra_12_3_vertex_card K D hD hD0 hls0
      refine ⟨Order.succ lam, fun μ hμ X Y PX PY hX hY h hh α occ hlow σ hσ hσinf hXc hYc => ?_⟩
      have hlt : lam < μ := Order.succ_le_iff.mp hμ
      set cu : Finset (Fin (m + 1)) := castUp m Finset.univ with hcu_def
      have hcu : cu ≠ Finset.univ := castUp_ne_univ _
      have hsub : ∀ i, (occ i).1.1 ⊆ cu := fun i j hj => by
        have hne : j ≠ Fin.last m := fun e => hlow i (e ▸ hj)
        exact Finset.mem_map.2 ⟨j.castPred hne, Finset.mem_univ _, Fin.castSucc_castPred j hne⟩
      have hXcu : SD.t σ ≤ Model.card (X.vertex cu) := by
        rw [hvc μ hlt X PX hX cu, ← hvc μ hlt X PX hX Finset.univ]; exact hXc
      have hYcu : SD.t σ ≤ Model.card (Y.vertex cu) := by
        rw [hvc μ hlt Y PY hY cu, ← hvc μ hlt Y PY hY Finset.univ]; exact hYc
      let a : α → (X.vertex cu).carrier := fun i => X.le (hsub i) (occ i).2
      let e := h.onFace cu hcu
      -- the lower list in the top of X versus the lower top
      have h1 := SD.symm hσ (X.inK cu) (X.inK _) hXcu hXc a _
        (SD.of_strong hσ (X.inK cu) (X.inK _) hXcu hXc a
          (fun i => X.le (Finset.subset_univ _) (occ i).2) (X.le (Finset.subset_univ cu)) hσinf
          (X.le_strong _) (fun i => infra_11_5_le_le X _ _ _ _))
      -- the base isomorphism of the lower tops
      have h2 := SD.of_strong hσ (X.inK cu) (Y.inK cu) hXcu hYcu a (fun i => e (a i))
        e.toEmbedding hσinf (h.onFace_strong cu hcu) (fun i => rfl)
      -- the strong inclusion of the lower top of Y
      have h3 := SD.of_strong hσ (Y.inK cu) (Y.inK _) hYcu hYc (fun i => e (a i))
        (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2))
        (Y.le (Finset.subset_univ cu)) hσinf (Y.le_strong _) (fun i => by
          have hc := DFunLike.congr_fun (h.comm _ cu (occ i).1.2 hcu (hsub i)) (occ i).2
          change e (X.le (hsub i) (occ i).2) = Y.le (hsub i) (h.onFace _ _ (occ i).2) at hc
          change Y.le (Finset.subset_univ cu) (e (X.le (hsub i) (occ i).2)) = _
          rw [hc]
          exact infra_11_5_le_le Y _ _ _ _)
      exact SD.trans hσ (X.inK _) (X.inK cu) (Y.inK _) hXc hXcu hYc _ a _ h1
        (SD.trans hσ (X.inK cu) (Y.inK cu) (Y.inK _) hXcu hYcu hYc a _ _ h2 h3)
    cases hL with
    | nil =>
      obtain ⟨T, hT, hTμ⟩ := infra_12_3_act_zero K D hD hD0 hls0 SD
      exact ⟨T, hT, fun μ hμ _ X Y PX PY hX hY h hh α occ hα σ hσ hσinf hXc hYc =>
        hTμ μ hμ X Y PX PY hX hY h hh occ hα σ hσ hσinf hXc hYc⟩
    | step hL₀ hQ hup =>
      obtain ⟨T, hT, hTμ⟩ := infra_12_3_act_upper K D hD hD0 hls0 SD hL₀ hQ hup htop
      obtain ⟨θ, hθ⟩ := infra_12_3_act_lower K D hD hD0 hls0 SD hL₀ hQ hup
      refine ⟨{μ | μ ∈ T ∧ θ ≤ μ}, hT.tail θ,
        fun μ hμ hlift X Y PX PY hX hY h hh α occ hα σ hσ hσinf hXc hYc => ?_⟩
      · by_cases hu : ∃ i, Fin.last _ ∈ (occ i).1.1
        · exact hTμ μ hμ.1 hlift X Y PX PY hX hY h hh occ hα hu σ hσ hσinf hXc hYc
        · exact hθ μ hμ.2 X Y PX PY hX hY h hh occ (fun i hi => hu ⟨i, hi⟩) σ hσ hσinf hXc hYc
  have infra_12_3_above (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) (SD : StabilizedTypeDiagram K) {n : ℕ}
      {L : Set (Finset (Fin n))} (hL : Admissible n L) :
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
        ∀ μ ∈ T, (∀ m < n, ∀ L' : Set (Finset (Fin m)), Admissible m L' →
            ExactBoundaryLiftingAt D m L' μ) →
        ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
          X.UniformAt μ → Y.UniformAt μ →
          ∀ h : PrescribedBoundaryIso K X Y, h.IsPointed PX PY →
          ∀ {α : Type u} (occ : α → Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
              (X.vertex s.1).carrier),
            #α < μ →
            ∀ (σ : Cardinal.{u}) (hσ : #α ≤ σ) (hσinf : aleph0 ≤ σ)
              (hX : SD.t σ ≤ Model.card (X.vertex Finset.univ))
              (hY : SD.t σ ≤ Model.card (Y.vertex Finset.univ)),
              SD.same hσ (X.inK Finset.univ) (Y.inK Finset.univ) hX hY
                (fun i => X.le (Finset.subset_univ _) (occ i).2)
                (fun i => Y.le (Finset.subset_univ _) (h.onFace (occ i).1.1 (occ i).1.2 (occ i).2)) := by
    by_cases htop : Finset.univ ∈ L
    · exact infra_12_3_active K D hD hD0 hls0 SD hL htop
    · exact infra_12_3_inactive K D hD hD0 hls0 SD hL htop
  exact infra_12_3_above K D hD hD0 hls0 SD hL

end
end AEC
end
