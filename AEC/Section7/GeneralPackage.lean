module

public import AEC.Section5.PackageClauses
public import AEC.Section7.RelativeIsolationTransfer
public import AEC.Section7.IsolationBound
public import AEC.Section7.Primness
public import AEC.Section7.AllDominated
public import AEC.Section7.PrescribedMatch
public import AEC.Section7.ProductIndependent
public import AEC.Section7.ListChain
public import AEC.Section7.TiedListChain
public import AEC.Section7.Lemma711Induction
public import AEC.Section7.Lemma711Successor
public import AEC.Section7.Lemma712Existence
public import AEC.Section7.Lemma712Recursion
public import AEC.Section7.Lemma712Products
public import AEC.Section7.Lemma712Uniqueness
public import AEC.Section7.ProductFreeLevel
public import AEC.Section7.GeneralLevel
public import AEC.Section7.Theorem79
public import AEC.Section7.Theorem79Existence
public import AEC.Section7.RetractionPair
public import AEC.Section7.MixedDescent
public import AEC.Section6.Results
public import AEC.Section7.TiedLocalCharacter
public import AEC.Section6.FreeExtension
public import AEC.Section7.Theorem713Products
public import AEC.Section7.MixedLevel
public import AEC.Section6.DescentRetractionTied
public import AEC.Section7.GeneralVocabulary
public import AEC.Section7.ClosureLevelT
public import AEC.Section5.EligibleSubclass
public import AEC.Section7.GeneralPresentationF
public import AEC.Section7.GeneralIsolation
public import AEC.Section5.WorkingScheme
public import AEC.Section6.FreshStripGeneral

@[expose] public section

/-!
# Sections 6.15–7.13: scope of the proved package (`fid_67_general_package`)

This board entry covers the twelve numbered declarations below and `general_levelClosure`,
each with its own hypotheses and tail. It is not a theorem giving all twelve paper results
for an arbitrary `W` on one common tail.

* **Arbitrary shape and working scheme.** Under `CategoricalInUnboundedlyMany K` and Convention 5.3,
  `general_levelClosure` gives an unbounded closure tail inside the supplied subclass `T5`.
  Proposition 6.15 uses a natural presentation of `W.template` on admissible orders; 6.16
  gives approximate retractions, and 6.17 gives tied descent across levels. In Section 7,
  7.2 gives isolation through restriction, 7.3 uses an untied free marginal in its
  dichotomy, and 7.6 descends a fragment pushed from the smaller base, all with same-level
  hosts. These are not the stronger tied or arbitrary-fragment versions.
* **Path A only.** Propositions 7.5 and 7.8, Theorems 7.9 and 7.13, and Lemmas 7.11–7.12
  require `oneVertexShape` and `W = Cl.P.scheme`. The 7.5 wrapper uses ordinary schemes and
  same-level targets; 7.9 allows a realizing target at a larger eligible level. The list
  results use the single-model tied product, continuity and witnessing-chain proofs.

`General.LevelClosure W T5` supplies class-level data `Cl.P` and closure points, not an
identification of `W` with its single-model scheme. The unrestricted calculus and isolation
needed for the derived schemes in Section 8 remain unproved.
-/

universe u

open Cardinal FirstOrder

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- The level closure of the Prop 5.6 scheme, for the eligible subclass `T = P.eligible`: the data `P`
itself, with the closure tail `infra_78_closedTail P` (`levelClosure_single_tail`). -/
def levelClosure_single (P : SingleModelData K) : General.LevelClosure P.scheme P.eligible where
  P := P
  tail_unbounded := fun κ =>
    ⟨_, (infra_78_closedTower_sup_mem P κ).1, (infra_78_closedTower_sup_mem P κ).2.1⟩


/-- The K-level data of Proposition 4.2 (stable diagram `D`), Theorem 2.6 (order presentation `E`) and
Proposition 4.8 (placed-testing bound `g`) for a class categorical in unboundedly many cardinals, as
in the proof of Proposition 5.6. -/
noncomputable def singleModelData_of_categorical (K : AbstractElementaryClass.{u})
    [CategoricalInUnboundedlyMany K] : SingleModelData K :=
  let D : StabilizedTypeDiagram K := Classical.choice (proposition_4_2 K)
  let hEx := exists_orderPresentation_of_categoricalUnbounded K
  let E : EMBlueprint K := Classical.choose hEx
  let hE := (Classical.choose_spec hEx).1
  let hg := exists_placedTester E D
  ⟨D, Classical.choose hg, E, hE, (Classical.choose_spec hg).2.2⟩

/-- **Level closure from Convention 5.3 (`general_levelClosure`).** Paper (Section 7 preamble): "We
retain the eligible-subclass hypothesis of Convention 5.3; every larger auxiliary sufficiently closed
level below is chosen in its unbounded refined subclass." Convention 5.3: "The input eligible class S
must contain a fixed definable unbounded subclass T closed under suprema of strictly increasing
countable sequences. ... For a fixed definable bound function, choose successive members of T beyond
all its values on the ordinals below the previous member, and take their countable supremum. This
gives arbitrarily large members of T strictly closed under that bound. ... For a limit-point
refinement ... use {µ ∈ T: sup(T ∩ µ) = µ > 0}." Proof: the K-level data `D, g, E`
(`singleModelData_of_categorical`) and the tower of `infra_78_closedTowerT_sup_mem`, whose successive
members are chosen in `T`. No claim that all eligible levels are closure points is made. -/
theorem general_levelClosure [CategoricalInUnboundedlyMany K] {S : SystemShape.{u}} (W : WorkingScheme K S)
    (_hW : IsWorkingPackage W) (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    Nonempty (General.LevelClosure W T5) :=
  ⟨⟨singleModelData_of_categorical K, fun κ =>
    ⟨_, (infra_78_closedTowerT_sup_mem (singleModelData_of_categorical K) T5 hT5.2.1 hT5.2.2 κ).1,
      (infra_78_closedTowerT_sup_mem (singleModelData_of_categorical K) T5 hT5.2.1 hT5.2.2 κ).2⟩⟩⟩

/-- **General-scheme port (`fid_67_general_package`).** **Proposition 6.15** (Universality of a fresh strip),
for a presentation `G = W.template` with the paper's hypotheses (aec.tex 2761): "one may use a presentation
`G` with the following properties: it has a fixed set of finite-support labels (`fs`); every presentation
`G(J)` used below, for an order of size `µ`, is an object of `C` at level `µ`; order embeddings give
`C`-arrows; and the diagrams of its term lists are natural ... Assume also that these labels represent every
element of `G(J)` (`fs.realize_surjective`). Require `µ` to exceed the cardinality of the label set of `G`
(`hlab`) and to be closed under the bounds below ... Put `A = G(J)`. Insert into `J` a fresh convex strip of
size `µ` with countably many disjoint convex substrips, each of size `µ`, and denote the resulting object by
`A⁺`. Then every same-level extension of `A` embeds into `A⁺` over `A`." The object, arrow and naturality
hypotheses are `General.NaturalPresentation W fs Adm` (`G`), one presentation across the eligible levels,
natural also between levels as in Definition 5.2(3) (aec.tex 2387); a permitted layout is "a natural layout
covered by Proposition 6.3" (aec.tex 4818), whose bound "is independent of the eligible level" (aec.tex 2606),
and `T` is closed under `G`'s testing function ("For a different fixed natural layout, use its testing
function in the same formula"); the extension is `f : A → B` permitted, and the
embedding `g : B → A⁺` is permitted with `g ∘ f = G(emb)` (through the identifications `G.e`). Definition 5.2(2)
supplies these hypotheses only for well-orders (for `G = F` and padded orders by Lemma 5.4); the Lean
`IsWorkingPackage` does not, so they are carried as `G`. "every presentation G(J) used below, for an order
of size µ, is an object" is `G.Adm`: `G` is an object at the orders `J` with `Adm J`, a class closed under
same-size enlargement (`adm_mono`: the enlargements `J*`, amalgams, tower stages and `J⁺ ⊇ J` used below).
The orders used are `J` (`Fact (Adm J)`: "Put A = G(J)") and, in the proof (aec.tex 4828: "The subpresentation
E(S ∪ V) is a strong submodel of E(J) and has cardinality µ ... Saturation for bounded K-diagrams in E(S ∪ V)
therefore realizes the joint diagram"), `S ∪ V` for bounded `S` and each substrip `V` (`hVadm`). For `G = F`,
`Adm` is padding (Lemma 5.4: "We call such an order padded"), and aec.tex 3345 constructs the strips with padded
orders ("We may take J, Z, and a further order W, to be padded dense orders"). Proof: the `ω`-tower `infra_615_stripTower_of_strip` and
`general_615_tower_exhaust` (steps `general_615_realize_in_substrip`, `general_615_tower_step`). -/
theorem general_proposition_6_15 {S : SystemShape.{u}} (W : WorkingScheme K S)
    (hW : IsWorkingPackage W)
    [CategoricalInUnboundedlyMany K] (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (fs : W.template.FiniteSupport) {Adm : ∀ (J : Type u) [LinearOrder J], Prop}
    (G : General.NaturalPresentation W fs Adm) :
    ∃ T, ∃ hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T), (∀ v, #(fs.Lab v) < μ) →
          ∀ (J : Type u) [LinearOrder J] [Nonempty J] [Fact (Adm J)] (hJ : #J = μ)
          (Jplus : Type u) [LinearOrder Jplus] [Nonempty Jplus] (hJplus : #Jplus = μ)
          (emb : J ↪o Jplus) (strip : Set Jplus) (V : ℕ → Set Jplus),
          IsConvexRegion strip → #strip = μ →
          (∀ n, IsConvexRegion (V n) ∧ #(V n) = μ ∧ V n ⊆ strip) →
          Pairwise (Function.onFun Disjoint V) →
          Set.range emb ∪ strip = Set.univ → Disjoint (Set.range emb) strip →
          (∀ n (S0 : Set Jplus), #S0 < μ → Adm ↥(S0 ∪ V n)) →
          haveI : Fact (Adm Jplus) := ⟨G.adm_mono J Jplus Fact.out emb (hJplus.trans hJ.symm)⟩
          ∀ (B : W.Object μ (Tail.mem hT hμ))
            (f : SystemArrow K S (W.asSystem (Tail.mem hT hμ) (G.pres (Tail.mem hT hμ) J hJ))
              (W.asSystem (Tail.mem hT hμ) B)),
            W.permitted (X := G.pres (Tail.mem hT hμ) J hJ) (Y := B) f →
            ∃ g : SystemArrow K S (W.asSystem (Tail.mem hT hμ) B)
                (W.asSystem (Tail.mem hT hμ) (G.pres (Tail.mem hT hμ) Jplus hJplus)),
              W.permitted (X := B) (Y := G.pres (Tail.mem hT hμ) Jplus hJplus) g ∧
              ∀ v x, g.onVertex v (f.onVertex v (G.e (Tail.mem hT hμ) J hJ v x)) =
                G.e (Tail.mem hT hμ) Jplus hJplus v ((W.template.onOrder emb).onVertex v x) := by
  obtain ⟨C⟩ := general_levelClosure W hW T5 hT5
  obtain ⟨g, hg⟩ := General.general_lemma_6_5_testing hW.core C fs G
  obtain ⟨T, hT, hTC, hTg⟩ := General.general_tail_closed_under hT5 C g
  refine ⟨T, hT, fun μ hμ => (hTC hμ).1, ?_⟩
  intro μ hμ hlab J _ _ _ hJ Jplus _ _ hJplus emb strip V hstrip hscard hV hVd hcover hdisj
    hVadm B f hf
  obtain ⟨Tw, hTw, hfr⟩ := infra_615_stripTower_of_strip J hJ Jplus emb strip V hJplus hstrip hscard hV
    hVd hcover hdisj
  subst hTw
  -- the tower stages contain `J` and have its cardinality
  haveI : ∀ n, Fact (Adm ↥(Tw.X n)) := fun n =>
    ⟨G.adm_mono J _ Fact.out (Tw.bse n) ((Tw.card n).trans Tw.card_base.symm)⟩
  -- each substrip `V n` is an order used: `G(∅ ∪ V n)` (aec.tex 4828) and `adm_mono`
  have hfresh : ∀ n, Adm ↥(Tw.X (n + 1) \ Tw.X n) := fun n => by
    rw [hfr n]
    refine G.adm_mono ↥(∅ ∪ V n) ↥(V n) (hVadm n ∅ (by
      rw [← hJ]; simpa using pos_iff_ne_zero.mpr (Cardinal.mk_ne_zero J))) ?_ ?_
    · exact OrderEmbedding.ofStrictMono (fun x => ⟨x.1, by simpa using x.2⟩) (fun _ _ h => h)
    · simp
  haveI : Fact (Adm Jplus) := ⟨G.adm_mono J Jplus Fact.out Tw.emb (hJplus.trans hJ.symm)⟩
  exact General.general_615_tower_exhaust hW.core C (hTC hμ) (hTg μ hμ).1 hlab
    G (hg (Tail.mem hT hμ)) (hTg μ hμ).2 Tw hfresh hJplus f hf

def retFiberIn {ι β : Type*} [LinearOrder ι] [LinearOrder β] (i : ι) :
    β ↪o (ι ×ₗ β) :=
  OrderEmbedding.ofStrictMono (fun b => toLex (i, b))
    (fun _ _ h => Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h⟩))

theorem retFiberIn_convex {ι β : Type*} [LinearOrder ι] [LinearOrder β]
    (i : ι) {C : Set β} (hC : IsConvexRegion C) : IsConvexRegion (retFiberIn i '' C) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ⟨j, c⟩ hac hcb
  have hij : i = j := le_antisymm (Prod.Lex.monotone_fst _ _ hac) (Prod.Lex.monotone_fst _ _ hcb)
  subst j
  exact ⟨c, hC a ha b hb c ((retFiberIn i).le_iff_le.mp hac) ((retFiberIn i).le_iff_le.mp hcb), rfl⟩

/-- In `RetWell μ`, deleting a single outer block leaves exactly the base of a fresh strip.
The countably many substrips are the inner fibers of that block. -/
theorem retWell_strips {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (i : lvlOrder μ) :
    ∃ (strip : Set (RetWell μ)) (V : ℕ → Set (RetWell μ)),
      IsConvexRegion strip ∧ #strip = μ ∧
      (∀ n, IsConvexRegion (V n) ∧ #(V n) = μ ∧ V n ⊆ strip) ∧
      Pairwise (Function.onFun Disjoint V) ∧
      Set.range (OrderEmbedding.subtype (· ∈ missedBlocks μ i)) ∪ strip = Set.univ ∧
      Disjoint (Set.range (OrderEmbedding.subtype (· ∈ missedBlocks μ i))) strip := by
  let e : RetFiber μ ↪o RetWell μ := retFiberIn i
  let d (n : ℕ) : lvlOrder μ ↪o RetFiber μ := retFiberIn n
  refine ⟨e '' Set.univ, fun n => e '' (d n '' Set.univ), retFiberIn_convex i (by simp [IsConvexRegion]),
    by rw [mk_image_eq e.injective, mk_univ, freshOrder_card hμ], ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨retFiberIn_convex i (retFiberIn_convex n (by simp [IsConvexRegion])), ?_,
      Set.image_mono (Set.subset_univ _)⟩
    rw [mk_image_eq e.injective, mk_image_eq (d n).injective, mk_univ, mk_lvlOrder hμ]
  · intro m n hmn
    apply (Set.disjoint_image_iff e.injective).mpr
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, hab⟩
    exact hmn (congrArg (fun x : RetFiber μ => (ofLex x).1) hab).symm
  · apply Set.eq_univ_of_forall
    rintro ⟨j, z⟩
    by_cases h : j = i
    · subst j
      exact Or.inr ⟨z, Set.mem_univ _, rfl⟩
    · exact Or.inl ⟨⟨_, h⟩, rfl⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨z, _, hz⟩
    exact x.2 (congrArg blockOf hz).symm

theorem ret_padded (J : Type u) [LinearOrder J] [WellFoundedLT J] : IsPadded J :=
  ⟨⟨Set.univ, mk_univ, subtype_wf_of_isWF (Set.isWF_univ_iff.2 wellFounded_lt)⟩⟩

/-- The strip tail supplies both amalgamation and approximate retractions at the *same*
levels. Two arbitrary unbounded tails need not intersect. Public for Section 8 ports that
compose Galois types via `General.isolation_trans`. -/
theorem retAmalgamationTail {S : SystemShape.{u}} (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalInUnboundedlyMany K] (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, ∃ hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T), General.AmalgamationAt W (Tail.mem hT hμ) ∧
      ∀ (A B : W.Object μ (Tail.mem hT hμ))
        (incl : SystemArrow K S
          (W.asSystem (Tail.mem hT hμ) A)
          (W.asSystem (Tail.mem hT hμ) B)),
        W.permitted (X := A) (Y := B) incl →
        Nonempty (ApproximateRetraction K S W
          (Tail.mem hT hμ) A B incl) := by
  classical
  obtain ⟨fs, ⟨G⟩⟩ := General.general_presentationData_F W hW
  obtain ⟨T, hT, hT5', hstrip⟩ := general_proposition_6_15 W hW T5 hT5 fs G
  let T' : Set Cardinal.{u} := {μ | μ ∈ T ∧ General.labelSup fs < μ}
  have hT' : Tail W.eligible T' := by
    refine ⟨fun _ h => hT.mem h.1, fun κ => ?_⟩
    obtain ⟨μ, hle, hμ⟩ := hT.2 (max κ (Order.succ (General.labelSup fs)))
    exact ⟨μ, (le_max_left ..).trans hle, hμ,
      (Order.lt_succ _).trans_le ((le_max_right ..).trans hle)⟩
  refine ⟨T', hT', fun _ h => hT5' h.1, ?_⟩
  intro μ hμ
  have hel := hT'.mem hμ
  have hμinf := W.eligible_infinite μ hel
  have := S.vertexFinite
  have hlab (v : S.Vertex) : #(fs.Lab v) < μ :=
    (le_ciSup (f := fun v => #(fs.Lab v)) (Set.finite_range _).bddAbove v).trans_lt hμ.2
  have hR := retWell_card hμinf
  have : Fact (IsPadded (RetWell μ)) := ⟨ret_padded _⟩
  let P := G.pres hel (RetWell μ) hR
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  -- The same strip is universal for every extension of its complement.
  let cut (i : lvlOrder μ) := missedBlocks μ i
  let inc (i : lvlOrder μ) := OrderEmbedding.subtype (· ∈ cut i)
  have hcut (i : lvlOrder μ) : #(cut i) = μ := compl_card hμinf i
  have ne (i : lvlOrder μ) : Nonempty ↥(cut i) :=
    mk_ne_zero_iff.mp (by rw [hcut]; exact (aleph0_pos.trans_le hμinf).ne')
  have pad (i : lvlOrder μ) : Fact (IsPadded ↥(cut i)) := ⟨ret_padded _⟩
  have embed (i : lvlOrder μ) :
    ∀ (B : W.Object μ hel) (f : SystemArrow K S (W.asSystem hel (G.pres hel ↥(cut i) (hcut i)))
        (W.asSystem hel B)), W.permitted _ _ f →
      ∃ g : SystemArrow K S (W.asSystem hel B) (W.asSystem hel P), W.permitted _ _ g ∧
        ∀ v x, g.onVertex v (f.onVertex v (G.e hel ↥(cut i) (hcut i) v x)) =
          G.e hel (RetWell μ) hR v ((W.template.onOrder (inc i)).onVertex v x) := by
    obtain ⟨strip, V, hs, hsc, hV, hd, hc, hds⟩ := retWell_strips hμinf i
    exact hstrip μ hμ.1 hlab ↥(cut i) (hcut i) (RetWell μ) hR (inc i) strip V hs hsc hV hd
      hc hds (fun _ _ _ => ret_padded _)
  constructor
  · intro A B D f g hf hg
    let i := Classical.arbitrary (lvlOrder μ)
    let U := G.pres hel ↥(cut i) (hcut i)
    obtain ⟨φ, hφ, -⟩ := (W.diagram_iso U A _ _ h0).1 (W.diagram_empty U A)
    have hp := W.structural_iso U A φ hφ
    obtain ⟨l, hl, hlf⟩ := embed i B (φ.comp f) (W.comp _ _ hp hf)
    obtain ⟨r, hr, hrg⟩ := embed i D (φ.comp g) (W.comp _ _ hp hg)
    refine ⟨P, l, r, hl, hr, SystemArrow.ext (fun v => ?_)⟩
    ext x
    obtain ⟨y, rfl⟩ := (W.isStructIso_bijective U A φ hφ v).surjective x
    obtain ⟨z, rfl⟩ := (G.e hel ↥(cut i) (hcut i) v).surjective y
    exact (hlf v z).trans (hrg v z).symm
  intro A B incl hincl
  obtain ⟨ψ, hψ, -⟩ := (W.diagram_iso P A _ _ h0).1 (W.diagram_empty P A)
  let val (v : S.Vertex) (t : EMTerm (fs.Lab v) (fs.arity v) (RetWell μ)) :=
    ψ.onVertex v (G.e hel (RetWell μ) hR v (fs.realize v t))
  -- The retraction for `i` fixes the realization of every term supported off block `i`.
  have one (i : lvlOrder μ) : ∃ r : SystemArrow K S (W.asSystem hel B) (W.asSystem hel A),
      W.permitted (X := B) (Y := A) r ∧
      ∀ v t, termSupport t ⊆ missedBlocks μ i →
        r.onVertex v (incl.onVertex v (val v t)) = val v t := by
    let C := cut i
    let emb := inc i
    have hC := hcut i
    obtain ⟨j, hj, hjv⟩ := G.arrow hel hel ↥C (RetWell μ) emb hC hR
    let f := SystemArrow.comp j (SystemArrow.comp ψ incl)
    have hf := W.comp j (SystemArrow.comp ψ incl) hj
      (W.comp ψ incl (W.structural_iso P A ψ hψ) hincl)
    obtain ⟨g, hg, hfix⟩ := embed i B f hf
    refine ⟨SystemArrow.comp g ψ, W.comp g ψ hg (W.structural_iso P A ψ hψ), ?_⟩
    intro v t ht
    let y := fs.realize v (t.restrict C ht)
    have hy : (W.template.onOrder emb).onVertex v y = fs.realize v t := by
      rw [show y = fs.realize v (t.restrict C ht) from rfl, fs.realize_map]
      exact congrArg (fs.realize v) (t.along_restrict C ht)
    have hjy := hjv v y
    rw [hy] at hjy
    have h := hfix v y
    change g.onVertex v (incl.onVertex v (ψ.onVertex v (j.onVertex v (G.e hel ↥C hC v y)))) = _ at h
    rw [hjy, hy] at h
    exact congrArg (ψ.onVertex v) h
  choose r hr hfix using one
  refine ⟨⟨lvlOrder μ, mk_lvlOrder hμinf, r, hr, ?_⟩⟩
  intro a
  obtain ⟨x, hx⟩ := (W.isStructIso_bijective P A ψ hψ a.1).surjective a.2
  obtain ⟨t, ht⟩ := fs.realize_surjective a.1 ((G.e hel (RetWell μ) hR a.1).symm x)
  have hva : val a.1 t = a.2 := by simp [val, ht, hx]
  change Set.Finite {i | (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2}
  apply (Set.finite_range (fun k => blockOf (t.pos k))).subset
  intro i hi
  by_contra hmiss
  have hs : termSupport t ⊆ missedBlocks μ i := by
    rintro _ ⟨k, rfl⟩ hk
    exact hmiss ⟨k, hk⟩
  exact hi (by simpa only [hva] using hfix i a.1 t hs)

/-- **Corollary 6.16** (Approximate retractions). At a closed level, for same-level
`A ≤ B` there is a family of permitted arrows `B → A`, indexed by the level, such that
each occurrence of `A` is moved only finitely often. Present `A` on `RetWell μ` and
apply Proposition 6.15 over the complement of each block. -/
theorem general_corollary_6_16 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalInUnboundedlyMany K] (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, ∃ hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T) (A B : W.Object μ (Tail.mem hT hμ))
        (incl : SystemArrow K S
          (W.asSystem (Tail.mem hT hμ) A)
          (W.asSystem (Tail.mem hT hμ) B)),
        W.permitted (X := A) (Y := B) incl →
          Nonempty (ApproximateRetraction K S W (Tail.mem hT hμ) A B incl) := by
  obtain ⟨T, hT, hsub, h⟩ := retAmalgamationTail W hW T5 hT5
  exact ⟨T, hT, hsub, fun μ hμ => (h μ hμ).2⟩

/-- Move a query over a bounded list in the smaller base. The same move works for
every row embedded in that list. -/
theorem retMoveRows {S : SystemShape.{u}} {W : WorkingScheme K S}
    (hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}} (C : General.LevelClosure W T5)
    {ν μ : Cardinal.{u}} (hνC : ν ∈ C.tail) (hν0 : ℵ₀ < ν) (hνμ : ν ≤ μ)
    {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible} {A' : W.Object ν hν} {A : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A') (W.asSystem hμ A))
    (hf : W.permitted (X := A') (Y := A) f) {α β δ : Type u}
    (xs : α → Occurrence K S (W.asSystem hν A')) (Z : β → Occurrence K S (W.asSystem hμ A))
    (hx : #α < ν) (hZ : #β < ν) :
    ∃ Z1 : β → Occurrence K S (W.asSystem hν A'), ∀ row : δ ↪ α,
      W.DiagramEq (X := A') (Y := A) (seqJoint (fun j => xs (row j)) Z1)
        (seqJoint (fun j => f.mapOcc (xs (row j))) Z) := by
  let base := fun a => f.mapOcc (xs a)
  obtain ⟨zs, hleft, hdiag⟩ := General.general_615_saturated_in_object hW.core C hνC hν0 A' A
    xs base (seqJoint base Z) hx hZ (fun _ => rfl)
    (W.diagram_preserved A' A f hf xs hx (hx.trans_le hνμ))
  refine ⟨fun b => zs (.inr b), fun row => ?_⟩
  have h := W.diagramEq_precomp A' A _ _ (Sum.map row id)
    (Sum.map_injective.mpr ⟨row.injective, Function.injective_id⟩) hdiag
  convert h using 1
  · funext j; cases j with
    | inl a => exact (hleft (row a)).symm
    | inr b => rfl
  · funext j; cases j <;> rfl

/-- **Lemma 6.17 at one pair of levels.** The body of `general_lemma_6_17` for a fixed level
closure `C` and a lower level `ν` in `testingClosed C Order.succ` (the class of
`General.general_tail_closed_under`), so that callers can use it on an eligible subclass. -/
theorem general_lemma_6_17_at {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}}
    (C : General.LevelClosure W T5) {μ ν : Cardinal.{u}} {hμe : μ ∈ W.eligible}
    {hνe : ν ∈ W.eligible} (hνC : ν ∈ testingClosed C Order.succ)
    (A : W.Object μ hμe) (U : W.Object μ hμe) (A' : W.Object ν hνe) (U' : W.Object ν hνe)
    (toA : SystemArrow K S (W.asSystem _ A') (W.asSystem _ A))
    (toU : SystemArrow K S (W.asSystem _ U') (W.asSystem _ U))
    (incl : SystemArrow K S (W.asSystem _ A) (W.asSystem _ U))
    (incl' : SystemArrow K S (W.asSystem _ A') (W.asSystem _ U'))
    (hνμ : ν ≤ μ)
    (htoA : W.permitted (X := A') (Y := A) toA)
    (htoU : W.permitted (X := U') (Y := U) toU)
    (hincl : W.permitted (X := A) (Y := U) incl)
    (hincl' : W.permitted (X := A') (Y := U') incl')
    (hsq : ∀ v, (incl.onVertex v).comp (toA.onVertex v) =
      (toU.onVertex v).comp (incl'.onVertex v))
    {ι : Type u} (r : ι → SystemArrow K S (W.asSystem _ U) (W.asSystem _ A))
    (hι : #ι = ν) (hr : ∀ i, W.permitted (X := U) (Y := A) (r i))
    (halmost : ∀ a : Occurrence K S (W.asSystem _ A),
      Finite {i : ι // (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2})
    (himg : ∀ v i (x : ((W.asSystem _ U').obj v).carrier),
      ∃ y, toA.onVertex v y = (r i).onVertex v (toU.onVertex v x))
    {dIdx : Type u} (d : dIdx → Occurrence K S (W.asSystem _ U')) (hd : #dIdx < ν) :
    General.IsTiedFreeMixed toA (asTuple incl' hincl' d)
      (asTuple incl hincl (fun j => ⟨(d j).1, toU.onVertex (d j).1 (d j).2⟩))
      (Equiv.refl dIdx) := by
  classical
  intro seq β Z Z0 hlong hβτ hβν hmove
  have hν0 := hνC.2.1
  let χ := #β + ℵ₀
  have hχ0 : ℵ₀ ≤ χ := le_add_self
  have hχν : χ < ν := add_lt_of_lt hν0.le hβν hν0
  have hκν := hνC.2.2 χ hχ0 hχν
  obtain ⟨κ, hκ, e, -⟩ := infra_617_pick_subindex hι hκν.le
  -- Pull the images of the short tuple back into A'; no restriction arrow on all of U' is needed.
  let I (k : κ) (j : dIdx) : Occurrence K S (W.asSystem _ A') :=
    ⟨(d j).1, (himg (d j).1 (e k) (d j).2).choose⟩
  have hI (k : κ) (j : dIdx) :
      toA.mapOcc (I k j) = (r (e k)).mapOcc (toU.mapOcc (d j)) :=
    congrArg (Sigma.mk (d j).1) (himg (d j).1 (e k) (d j).2).choose_spec
  let xs : (seq.κIndex × dIdx) ⊕ (κ × dIdx) → Occurrence K S (W.asSystem _ A') :=
    Sum.elim (fun p => seq.family p.1 p.2) (fun p => I p.1 p.2)
  have hxs : #((seq.κIndex × dIdx) ⊕ (κ × dIdx)) < ν := by
    rw [mk_sum, lift_id, lift_id]
    apply add_lt_of_lt hν0.le seq.concat_bounded
    rw [mk_prod, lift_id, lift_id, hκ]
    exact mul_lt_of_lt hν0.le hκν hd
  obtain ⟨Z1, hrows⟩ := retMoveRows (δ := dIdx) hW C hνC.1 hν0 hνμ toA htoA xs Z hxs hβν
  let p := asTuple incl' hincl' d
  -- A single approximation copy is good at both lower queries.
  let exc (Y : β → Occurrence K S (W.asSystem _ A')) : Set seq.κIndex :=
    {i | ¬ W.DiagramEq (X := U') (Y := A') (typeJoint (p := p) Y) (seqJoint (seq.family i) Y)}
  obtain ⟨i, hi0, hi1⟩ := infra_78_exists_outside_two (exc Z0) (exc Z1) hχ0
    (seq.few_exceptions Z0 hβτ) (seq.few_exceptions Z1 hβτ) ((add_le_add hβτ le_rfl).trans_lt hlong)
  simp only [exc, Set.mem_ofPred_eq, not_not] at hi0 hi1
  have M := hrows ⟨fun j => .inl (i, j), by intro _ _ h; simpa using h⟩
  have lower := W.diagram_trans _ _ _ _ _ _ hi0 (hmove i)
  have lower := W.diagram_trans _ _ _ _ _ _ lower (W.diagram_symm _ _ _ _ M)
  have lower := W.diagram_trans _ _ _ _ _ _ lower (W.diagram_symm _ _ _ _ hi1)
  -- A single retraction fixes both Z and the push of Z1: each query has at most χ bad indices.
  let bad (Y : β → Occurrence K S (W.asSystem _ A)) : Set κ :=
    ⋃ b, {k | (r (e k)).onVertex (Y b).1 (incl.onVertex (Y b).1 (Y b).2) ≠ (Y b).2}
  have hbad (Y : β → Occurrence K S (W.asSystem _ A)) : #(bad Y) ≤ χ := by
    apply (mk_iUnion_le _).trans
    refine (mul_le_mul' (self_le_add_right _ _) (ciSup_le' fun b => ?_)).trans (mul_eq_self hχ0).le
    apply le_trans _ hχ0
    let F := {k : κ // (r (e k)).onVertex (Y b).1 (incl.onVertex (Y b).1 (Y b).2) ≠ (Y b).2}
    haveI := halmost (Y b)
    haveI : Finite F := Finite.of_injective
      (fun k : F => (⟨e k.1, k.2⟩ : {j : ι // (r j).onVertex (Y b).1
        (incl.onVertex (Y b).1 (Y b).2) ≠ (Y b).2}))
      (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))
    exact (lt_aleph0_of_finite F).le
  obtain ⟨k, hk, hk1⟩ := infra_78_exists_outside_two (bad Z) (bad (toA.mapOcc ∘ Z1))
    hχ0 (hbad _) (hbad _) (hκ ▸ Order.lt_succ χ)
  have fix {Y : β → Occurrence K S (W.asSystem _ A)} (hy : k ∉ bad Y) (b : β) :
      (r (e k)).mapOcc (incl.mapOcc (Y b)) = Y b := by
    apply congrArg (Sigma.mk (Y b).1)
    exact not_not.mp fun h => hy (Set.mem_iUnion.mpr ⟨b, h⟩)
  have sq (x : Occurrence K S (W.asSystem _ A')) :
      toU.mapOcc (incl'.mapOcc x) = incl.mapOcc (toA.mapOcc x) :=
    congrArg (Sigma.mk x.1) (DFunLike.congr_fun (hsq x.1) x.2).symm
  have hlen : #(dIdx ⊕ β) < ν := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hν0.le hd hβν
  have hlenμ := hlen.trans_le hνμ
  -- In A the retracted actual tuple is the push of I k, for either query.
  have L := W.diagram_preserved U' A (toU.comp (r (e k))) (W.comp _ _ htoU (hr _))
    (typeJoint (p := p) Z1) hlen hlenμ
  have P := W.diagram_preserved A' A toA htoA (seqJoint (I k) Z1) hlen hlenμ
  have E : W.DiagramEq (X := U') (Y := A') (typeJoint (p := p) Z1) (seqJoint (I k) Z1) := by
    have eqPush : (fun j : dIdx ⊕ β => (toU.comp (r (e k))).mapOcc (typeJoint (p := p) Z1 j)) =
        (fun j => toA.mapOcc (seqJoint (I k) Z1 j)) := by
      funext j; cases j with
      | inl j => exact (hI k j).symm
      | inr b => exact (congrArg (r (e k)).mapOcc (sq (Z1 b))).trans (fix hk1 b)
    exact W.diagram_trans _ _ _ _ _ _ L (W.diagram_symm _ _ _ _ (eqPush.symm ▸ P))
  let q := asTuple incl hincl (toU.mapOcc ∘ d)
  have R : W.DiagramEq (X := U) (Y := A) (typeJoint (p := q) Z)
      (seqJoint (toA.mapOcc ∘ I k) Z) := by
    have H := W.diagram_preserved U A (r (e k)) (hr _) (typeJoint (p := q) Z) hlenμ hlenμ
    convert H using 1
    funext j; cases j with
    | inl j => exact hI k j
    | inr b => exact (fix hk b).symm
  have N := hrows ⟨fun j => .inr (k, j), by intro _ _ h; simpa using h⟩
  have hanch : typeJoint (p := q) Z = infra_612_anchored (Equiv.refl dIdx) q.incl q.val Z :=
    funext fun j => by cases j <;> rfl
  exact W.diagram_trans _ _ _ _ _ _ lower (W.diagram_trans _ _ _ _ _ _ E
    (W.diagram_trans _ _ _ _ _ _ N (W.diagram_symm _ _ _ _ (hanch ▸ R))))

/-- **General-scheme port (`fid_67_general_package`).** **Lemma 6.17** (Descent through approximate retractions). Let `A ≤ U` be objects at an
eligible level `μ` and `A' ≤ U'` objects at an eligible level `ν ≤ μ`, with compatible arrows
`A' ≤ A` and `U' ≤ U`. Suppose there are arrows `(rᵢ : U → A : i < ν)` such that every `a ∈ A`
is fixed for all but finitely many `i`, and `rᵢ[U'] ⊆ A'` for all `i`. Then for every tuple `d`
in `U'` of length less than `ν`, its actual type over `A` is the free lift of `tp(d/A'; U')`.

"Free lift" is tied freeness across levels (`IsTiedFreeMixed toA (tp(d/A'; U')) (tp(d/A; U))`):
on every long approximation sequence of `tp(d/A'; U')` and every bounded query of `A` with a
mixed sequence-move into `A'`, the actual type over `A` answers with the type over `A'`
(the untied `IsFreeLift` is vacuous, `AEC/Audit/FreeFromVacuous.lean`; the old wrapper is
`lemma_6_17_untied`). For each bounded query choose more retractions than its exception
bound, and use saturation to move the query over both the sequence and the retraction images. -/
theorem general_lemma_6_17 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalInUnboundedlyMany K] (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, ∃ hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T)
        (A : W.Object μ (Tail.mem hT hμ)) (U : W.Object μ (Tail.mem hT hμ))
        (A' : W.Object ν (Tail.mem hT hν)) (U' : W.Object ν (Tail.mem hT hν))
        (toA : SystemArrow K S
          (W.asSystem _ A') (W.asSystem _ A))
        (toU : SystemArrow K S
          (W.asSystem _ U') (W.asSystem _ U))
        (incl : SystemArrow K S
          (W.asSystem _ A) (W.asSystem _ U))
        (incl' : SystemArrow K S
          (W.asSystem _ A') (W.asSystem _ U')),
        ν ≤ μ →
        (htoA : W.permitted (X := A') (Y := A) toA) →
        (htoU : W.permitted (X := U') (Y := U) toU) →
        (hincl : W.permitted (X := A) (Y := U) incl) →
        (hincl' : W.permitted (X := A') (Y := U') incl') →
        (∀ v, (incl.onVertex v).comp (toA.onVertex v) =
          (toU.onVertex v).comp (incl'.onVertex v)) →
        ∀ {ι : Type u}
          (r : ι → SystemArrow K S
            (W.asSystem _ U) (W.asSystem _ A)),
          #ι = ν →
          (∀ i, W.permitted (X := U) (Y := A) (r i)) →
          (∀ a : Occurrence K S (W.asSystem _ A),
            Finite {i : ι // (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2}) →
          (∀ v i (x : ((W.asSystem _ U').obj v).carrier),
            ∃ y, toA.onVertex v y = (r i).onVertex v (toU.onVertex v x)) →
          ∀ {dIdx : Type u}
            (d : dIdx → Occurrence K S (W.asSystem _ U')),
            #dIdx < ν →
            General.IsTiedFreeMixed toA (asTuple incl' hincl' d)
              (asTuple incl hincl
                (fun j => ⟨(d j).1, toU.onVertex (d j).1 (d j).2⟩))
              (Equiv.refl dIdx) := by
  classical
  obtain ⟨C⟩ := general_levelClosure W hW T5 hT5
  obtain ⟨T, hT, hTC, hclosed⟩ := General.general_tail_closed_under hT5 C Order.succ
  refine ⟨T, hT, fun _ h => (hTC h).1, ?_⟩
  intro μ hμ ν hν A U A' U' toA toU incl incl' hνμ htoA htoU hincl hincl' hsq
    ι r hι hr halmost himg dIdx d hd
  exact general_lemma_6_17_at hW C ⟨hTC hν, hclosed ν hν⟩ A U A' U' toA toU incl incl' hνμ
    htoA htoU hincl hincl' hsq r hι hr halmost himg d hd

/-- **General-scheme port (`fid_67_general_package`).** **Lemma 7.2.** A projection of a relatively isolated type is relatively isolated, and if
`q = tp(u,c/A)` is isolated relative to `u` and `q_B` is an extension of `q` over `B` with free
`u`-marginal, then the joint is the free lift of `q`. Competitors over `B` that match the
pushed isolating fragment have the same restriction Galois type as the lift (English uniqueness
through restrictions / Prop 7.3 “extension of `q`”).

Full `IsRelativelyIsolated qB` over `B` needs a tied-free `u`-marginal; see `lemma_7_2_tied`. -/
theorem general_lemma_7_2 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalInUnboundedlyMany K] (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) :
    ∃ T, ∃ hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T) (A : W.Object μ (Tail.mem hT hμ))
        (q : GaloisTypeRep K S W (Tail.mem hT hμ) A)
        {uIdx c0Idx c1Idx : Type u}
        (e : q.idx ≃ uIdx ⊕ (c0Idx ⊕ c1Idx)),
        q.ν = μ → #q.idx ≤ σ → #q.idx < μ →
        IsRelativelyIsolated q e →
        IsRelativelyIsolated (q.projectUC0 e)
            (projectDecomp (uIdx := uIdx) (c0Idx := c0Idx)) ∧
          ∀ (B : W.Object μ (Tail.mem hT hμ))
            (f : SystemArrow K S
              (W.asSystem (Tail.mem hT hμ) A)
              (W.asSystem (Tail.mem hT hμ) B))
            (hf : W.permitted (X := A) (Y := B) f)
            (qB : GaloisTypeRep K S W (Tail.mem hT hμ) B)
            (eB : q.idx ≃ qB.idx),
            qB.ν = μ →
            SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
            IsFreeLift (q.marginal e) (qB.marginal (eB.symm.trans e)) f hf
              (Equiv.refl uIdx) →
            IsFreeLift q qB f hf eB ∧
              ∃ (ι : Type u)
                (Ziso : ι → Occurrence K S
                  (W.asSystem (Tail.mem hT hμ) A)),
                IsIsolatingFragment q e Ziso ∧
                  General.IsRestrictIsolatingFragment f hf qB (eB.symm.trans e)
                    (General.pushParams f Ziso) := by
  obtain ⟨T, hT, hsub, hlevel⟩ :=
    retAmalgamationTail W hW _ (hT5.tail (Order.succ (Order.succ σ)))
  refine ⟨T, hT, fun _ h => (hsub h).1, ?_⟩
  intro μ hμ A q uIdx c₀ c₁ e hq _ hlen hiso
  obtain ⟨β, Z, hZ⟩ := IsIsolatingFragment.of_relativelyIsolated hiso
  refine ⟨IsRelativelyIsolated.of_fragment (General.isolation_project q e Z hZ hq hlen), ?_⟩
  intro B f hf qB eB hB he hm
  obtain ⟨hap, hret⟩ := hlevel μ hμ
  have hσμ := (Order.lt_succ (Order.succ σ)).trans_le (hsub hμ).2
  exact ⟨General.isolation_free hW f hf eB hq hB he (hret A) hσ hσμ hlen, β, Z, hZ,
    General.isolation_restrict hW hap f hf e eB hq hB hlen Z hZ he hm⟩

end AEC
