module

public import AEC.Section6.FreeExtension
public import AEC.Section6.ProductType
public import AEC.Section6.GaloisTypeRep
public import AEC.Section6.ApproximateRetraction
public import AEC.Section7.AllDominated
public import Mathlib.SetTheory.Ordinal.Basic
public import AEC.Section4.PlacedTesting
public import AEC.Section5.PackageClauses
public import AEC.Section6.SupportClosure
public import AEC.Section4.Results
public import AEC.Section5.WorkingScheme
public import AEC.Section5.SingleModelScheme
public import AEC.Section5.NamedWorkingScheme
public import AEC.Section4.ClosedLevelAmalgam
public import AEC.Section4.ClosedLevelTypes
public import AEC.Section4.StableDiagramConstruction
public import AEC.Section6.UniformApproximations
public import AEC.Section6.TestCardinal
public import AEC.Section6.StationaryFreeExtension
public import AEC.Section6.BoundedProducts
public import AEC.Section6.LocalCharacter
public import AEC.Section6.FreshStrip
public import AEC.Section6.FreshStripGeneral
public import AEC.Section6.ApproxRetractionProof
public import AEC.Section6.DescentRetraction

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- `T` is an unbounded subclass of the eligible levels. -/
def Tail (S T : Set Cardinal.{u}) : Prop :=
  T ⊆ S ∧ ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T

theorem Tail.mem {S T : Set Cardinal.{u}} (h : Tail S T) {μ : Cardinal.{u}}
    (hμ : μ ∈ T) : μ ∈ S :=
  h.1 hμ

/-- **Lemma 6.9** (Uniform majority approximations). Let `|v| ≤ σ` and let `τ, κ` be bounded
infinite cardinals. At sufficiently closed levels, there are approximation sequences for
`p = tp(v/A)` of length `κ` at query size `τ`. They satisfy Definition 6.8(2) simultaneously
for every subtuple of `v`.

**S3.** Discharged by `ApproximationSequence.subtuple_uniform`: every approximation sequence,
hence every `seq` returned here, satisfies `seq.HasSubtupleBound`. For an injective reindexing
`ρ : ι → p.idx`, the restricted copies `fun i j => seq.family i (ρ j)` obey the same
`|Z| + ℵ₀` exception bound. `DiagramEq` of a full joint restricts to the subtuple joint by
`WorkingScheme.diagram_reindex` and `WorkingScheme.diagram_restrict`.

**S4 — uniformity.** The cardinal parameters of the construction depend only on `b`, `σ`,
`τ`, `κ`, and the fixed scheme, not on the level `μ` or the type `p`. Packaging hypotheses
discharge English “sufficiently closed / fixed scheme”; they are not extra conclusions:

* `HasPresentations`, `HasChainUnions` — padded chart (Lemmas 5.4 and 5.5).
* `hedge` — no specified structural maps.
* `hcat` — categoricity on eligible levels.
* `hiso : AssemblesStructIso W b` — automorphisms fixing at most `b` occurrences assemble
  into structural isomorphisms. `b` bounds labels and the fixed scheme data (Lemma 6.1).
* `χ`, `hpow`, `hb`, `hχ` — the uniform orbit threshold of Lemma 6.1, determined by `b`,
  `σ`, and the fixed scheme (`lsNumber K` and `2 ^ (2 ^ σ)`). `hpow` is `χ ^ σ = χ`; `hb` is
  `b + σ < χ`.
* `σ`, `τ`, `κ` — the tuple bound, the query size, and the sequence length.

The proof-side uniformity sentence is `infra_69_uniformity_bounds`.

**S6.** A code at `c(σ)` (`lemma_6_9_code`) is a code for `p` in the transport sense of
Theorem 6.10. This lemma does not prove that transport.

**English gloss** (`UniformApproximations.lean`). The construction is the single-model
chain `infra_69_assemble`, at levels in `infra_69_recursion_tail` where the `σ⁺` profile
recursion lies below the level. A general `WorkingScheme` is not that chain.
`GaloisTypeRep.InBase` and `ApproximationSequence.ofConstFamily` are **not** a Lemma 6.9
proof. -/
theorem lemma_6_9 {K : AbstractElementaryClass.{u}}
    (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (A : P.scheme.Object μ (Tail.mem hT hμ))
        (p : GaloisTypeRep K oneVertexShape P.scheme (Tail.mem hT hμ) A) (τ κ : Cardinal.{u}),
        p.ν = μ →
        #p.idx ≤ σ → #p.idx < μ →
        aleph0 ≤ τ → τ < μ → aleph0 ≤ κ → κ < μ →
        κ * #p.idx < μ →
        ∃ seq : ApproximationSequence p, seq.τ = τ ∧ #(seq.κIndex) = κ ∧
          seq.HasSubtupleBound := by
  let T : Set Cardinal.{u} :=
    {μ | μ ∈ recursionClosedLevels P σ ∧ Order.succ σ ≤ μ}
  have hT : Tail P.eligible T := by
    refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_⟩
    obtain ⟨μ, hle, hμ, hrec⟩ :=
      (infra_69_recursion_tail P hσ).2 (max κ (Order.succ σ))
    exact ⟨μ, (le_max_left _ _).trans hle, ⟨⟨hμ, hrec⟩, (le_max_right _ _).trans hle⟩⟩
  refine ⟨T, hT, fun μ hμ A p τ κ hνμ hσidx hidx hτ hμτ hκ hκμ hμκ => ?_⟩
  have hσμ : σ < μ := (Order.lt_succ σ).trans_le hμ.2
  let b : Cardinal.{u} := max (lsNumber K) ℵ₀
  let β₀ : Cardinal.{u} := max (max σ τ) b
  have hβ : β₀ < μ :=
    max_lt (max_lt hσμ hμτ) (max_lt (P.ls_lt (Tail.mem hT hμ)) (P.aleph0_lt (Tail.mem hT hμ)))
  have hclosed : infra_69_pad_recursion_closed σ b β₀ μ := hμ.1.2 β₀ hβ
  obtain ⟨seq, hτ', hκ'⟩ :=
    P.exists_approximationSequence (Tail.mem hT hμ) A p hνμ σ τ κ hσ hσμ hσidx hτ hμτ hκ
      hκμ hμκ hclosed
  exact ⟨seq, hτ', hκ', seq.subtuple_uniform⟩

/-- **Lemma 6.9, subtuples (S3).** The sequence from `lemma_6_9` satisfies Definition 6.8(2)
for every injective reindexing, by `ApproximationSequence.subtuple_uniform`. -/
theorem lemma_6_9_subtuple {K : AbstractElementaryClass.{u}}
    (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (A : P.scheme.Object μ (Tail.mem hT hμ))
        (p : GaloisTypeRep K oneVertexShape P.scheme (Tail.mem hT hμ) A) (τ κ : Cardinal.{u}),
        p.ν = μ →
        #p.idx ≤ σ → #p.idx < μ →
        aleph0 ≤ τ → τ < μ → aleph0 ≤ κ → κ < μ →
        κ * #p.idx < μ →
        ∃ seq : ApproximationSequence p, seq.τ = τ ∧ #(seq.κIndex) = κ ∧
          seq.HasSubtupleBound := by
  obtain ⟨T, hT, h⟩ := lemma_6_9 (P := P) σ hσ
  refine ⟨T, hT, fun μ hμ A p τ κ hνμ hσidx hidx hτ hμτ hκ hκμ hμκ => ?_⟩
  obtain ⟨seq, hτ', hκ', _⟩ := h μ hμ A p τ κ hνμ hσidx hidx hτ hμτ hκ hκμ hμκ
  exact ⟨seq, hτ', hκ', seq.subtuple_uniform⟩

/-- **Lemma 6.14** (Closure of a bounded support set). A bounded colored set of positions,
together with a fixed support enumeration `T★` of size at most `λ`, can be enlarged to a set
of size at most `2^λ` that realizes every order/equality/color pattern of a query indexed by
at most `χ` positions, over every parameter list of size at most `χ` and over `T★`. A terminal
strip needs no side-of-`V` coloring: pass a constant `color`. -/
theorem lemma_6_14 {J : Type u} [LinearOrder J] (color : J → ℕ)
    (χ lam : Cardinal.{u}) (hχ : aleph0 ≤ χ) (hlam : χ ≤ lam) :
    ∀ {τ : Type u} (Tstar : τ → J) (_hτ : #τ ≤ lam) (S0 : Set J), #S0 ≤ lam →
      ∃ S : Set J, S0 ⊆ S ∧ (∀ t, Tstar t ∈ S) ∧ #S ≤ (2 : Cardinal.{u}) ^ lam ∧
        ∀ {ι : Type u} (hι : #ι ≤ χ) (p : ι → J), (∀ i, p i ∈ S) →
          ∀ {ρ : Type u} (hρ : #ρ ≤ χ) (q : ρ → J),
            ∃ q' : ρ → J, (∀ i, q' i ∈ S) ∧
              SameOrderDiagram (Sum.elim (Sum.elim p Tstar) q)
                (Sum.elim (Sum.elim p Tstar) q') ∧
              ∀ i, color (q i) = color (q' i) :=
  lemma_6_14_proof color χ lam hχ hlam

/-- **Infra `infra_615_terminal`.** Terminal-strip specialization: well-ordered `E(J)` extends
by `J ⊕ₗ (ℕ ×ₗ lvlOrder μ)` with fibers in the right summand, and every same-level strong
extension embeds over `E.map emb`. This is **not** Proposition 6.15 (paper ID requires a
two-sided / middle strip). -/
theorem infra_615_terminal {K : AbstractElementaryClass.{u}} (P : SingleModelData K) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (J : Type u) [LinearOrder J] [WellFoundedLT J] [Nonempty J],
        #J = μ →
        ∃ (H : Type u) (_ : LinearOrder H) (_ : WellFoundedLT H) (_ : Nonempty H)
          (emb : J ↪o (J ⊕ₗ H)),
          #H = μ ∧
          (∃ V : ℕ → Set (J ⊕ₗ H),
            (∀ n, IsConvexRegion (V n) ∧ #(V n) = μ) ∧
            Pairwise (Function.onFun Disjoint V) ∧
            (∀ n, V n ⊆ Set.range Sum.inr)) ∧
          ∀ (B : Model K.τ)
            (f : Language.Embedding K.τ (P.E.obj J).carrier B.carrier),
            K.Mem B → K.Strong f → Model.card B = μ →
            ∃ g : Language.Embedding K.τ B.carrier (P.E.obj (J ⊕ₗ H)).carrier,
              K.Strong g ∧ ∀ a, g (f a) = P.E.map emb a := by
  exact ⟨infra_615_closed P, infra_615_tail P, fun μ hμ J _ _ _ hJ => by
    have hμinf : ℵ₀ ≤ μ := P.aleph0_le (Tail.mem (infra_615_tail P) hμ)
    letI : LinearOrder (ℕ ×ₗ lvlOrder μ) := Prod.Lex.instLinearOrder ℕ (lvlOrder μ)
    exact ⟨ℕ ×ₗ lvlOrder μ, inferInstance, inferInstance, inferInstance,
      sumLexEmbedLeftIncl J (ℕ ×ₗ lvlOrder μ), freshOrder_card hμinf,
      ⟨freshFiber μ, fun n => ⟨freshFiber_convex μ n, freshFiber_card hμinf n⟩,
        freshFiber_disjoint μ, freshFiber_subset_inr μ⟩,
      fun B f hB hf hc => infra_615_exhaust_embed P hμ hJ f hB hf hc⟩⟩

/-- **Proposition 6.15** (Universality of a fresh strip), `G = F = P.E`.  At a closed level, put
`A = P.E(J)` and insert into `J` an arbitrary fresh convex strip of size `μ` with countably many
disjoint convex substrips of size `μ`; call the result `A⁺ = P.E(J⁺)`.  Then every
same-level extension of `A` embeds strongly into `A⁺` over `A`.  The terminal specialization
is `infra_615_terminal`, not this theorem. -/
theorem proposition_6_15 {K : AbstractElementaryClass.{u}} (P : SingleModelData K) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (J : Type u) [LinearOrder J] [Nonempty J],
        #J = μ →
        ∀ (Jplus : Type u) [LinearOrder Jplus] [Nonempty Jplus] (emb : J ↪o Jplus)
          (strip : Set Jplus) (V : ℕ → Set Jplus),
          #Jplus = μ → IsConvexRegion strip → #strip = μ →
          (∀ n, IsConvexRegion (V n) ∧ #(V n) = μ ∧ V n ⊆ strip) →
          Pairwise (Function.onFun Disjoint V) →
          Set.range emb ∪ strip = Set.univ → Disjoint (Set.range emb) strip →
          ∀ (B : Model K.τ)
            (f : Language.Embedding K.τ (P.E.obj J).carrier B.carrier),
            K.Mem B → K.Strong f → Model.card B = μ →
            ∃ g : Language.Embedding K.τ B.carrier (P.E.obj Jplus).carrier,
              K.Strong g ∧ ∀ a, g (f a) = P.E.map emb a :=
  ⟨infra_615_closed P, infra_615_tail P, fun μ hμ J _ _ hJ Jplus _ _ emb strip V hJp hs hc hV hVd
      hcov hdis B f hB hf hBc =>
    fid_615_arbitrary_strip P hμ J hJ Jplus emb strip V hJp hs hc hV hVd hcov hdis B f hB hf hBc⟩

/-- **Corollary 6.16** (Approximate retractions). At a closed level, for same-level
`A ≤ B` in the single-model scheme there is a family of arrows `B → A`, indexed by the
level, such that each element of `A` is moved only finitely often. `A` is presented on
`lvlOrder μ ×ₗ (ℕ ×ₗ lvlOrder μ)`; each nonzero block is the fresh middle strip of
Proposition 6.15, and the exhaustion is postcomposed back onto `A`. -/
theorem corollary_6_16 {K : AbstractElementaryClass.{u}} (P : SingleModelData K) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) (A B : P.scheme.Object μ (Tail.mem hT hμ))
        (incl : SystemArrow K oneVertexShape
          (P.scheme.asSystem (Tail.mem hT hμ) A)
          (P.scheme.asSystem (Tail.mem hT hμ) B)),
        P.scheme.permitted (X := A) (Y := B) incl →
        Nonempty (ApproximateRetraction K oneVertexShape P.scheme
          (Tail.mem hT hμ) A B incl) :=
  ⟨infra_615_closed P, infra_615_tail P, fun μ hμ A B incl _ =>
    corollary_6_16_family P hμ A B incl⟩

/-- **Lemma 6.17** (Descent through approximate retractions). At closed levels `ν ≤ μ`, if
arrows `rᵢ : U → A` almost-fix `A` and send `U'` into `A'`, then for every short tuple of
`U'` the actual type over `A` is the free lift of `tp(d/A'; U')`, with majority values the
large type joints. Mixed diagrams at arities below `ν` are included. Proof:
`infra_617_from_retractions` (`DescentRetraction.lean`): factor restrictions, SameGaloisType
from the square, ApproximationSequence from a short restr subsequence, mixed move-query, and
almost-identity exceptions. 

**Audit (grokbot_02): degenerate as formalized, NOT counted done.** the untied `IsFreeLift` conclusion carries only the Galois-type square, not the majority/free-lift content (`AEC/Audit/FreeFromVacuous.lean`); honest form concludes `IsTiedFreeMixed toA (asTuple incl' hincl' d) (asTuple incl hincl (toU ∘ d)) (Equiv.refl _)`: that is `lemma_6_17` in `AEC/Section6/DescentRetractionTied.lean` (proved). This untied wrapper is kept only under the name `lemma_6_17_untied`. -/
theorem lemma_6_17_untied {K : AbstractElementaryClass.{u}} (P : SingleModelData K) :
    ∃ T, ∃ hT : Tail P.eligible T,
      ∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T)
        (A : P.scheme.Object μ (Tail.mem hT hμ)) (U : P.scheme.Object μ (Tail.mem hT hμ))
        (A' : P.scheme.Object ν (Tail.mem hT hν)) (U' : P.scheme.Object ν (Tail.mem hT hν))
        (toA : SystemArrow K oneVertexShape
          (P.scheme.asSystem _ A') (P.scheme.asSystem _ A))
        (toU : SystemArrow K oneVertexShape
          (P.scheme.asSystem _ U') (P.scheme.asSystem _ U))
        (incl : SystemArrow K oneVertexShape
          (P.scheme.asSystem _ A) (P.scheme.asSystem _ U))
        (incl' : SystemArrow K oneVertexShape
          (P.scheme.asSystem _ A') (P.scheme.asSystem _ U')),
        ν ≤ μ →
        (htoA : P.scheme.permitted (X := A') (Y := A) toA) →
        (htoU : P.scheme.permitted (X := U') (Y := U) toU) →
        (hincl : P.scheme.permitted (X := A) (Y := U) incl) →
        (hincl' : P.scheme.permitted (X := A') (Y := U') incl') →
        (∀ v, (incl.onVertex v).comp (toA.onVertex v) =
          (toU.onVertex v).comp (incl'.onVertex v)) →
        ∀ {ι : Type u}
          (r : ι → SystemArrow K oneVertexShape
            (P.scheme.asSystem _ U) (P.scheme.asSystem _ A)),
          #ι = ν →
          (∀ i, P.scheme.permitted (X := U) (Y := A) (r i)) →
          (∀ a : Occurrence K oneVertexShape (P.scheme.asSystem _ A),
            Finite {i : ι // (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2}) →
          (∀ i (x : ((P.scheme.asSystem _ U').obj PUnit.unit).carrier),
            ∃ y, toA.onVertex PUnit.unit y =
              (r i).onVertex PUnit.unit (toU.onVertex PUnit.unit x)) →
          ∀ {dIdx : Type u}
            (d : dIdx → Occurrence K oneVertexShape (P.scheme.asSystem _ U')),
            #dIdx < ν →
            IsFreeLift (asTuple incl' hincl' d)
              (asTuple incl hincl
                (fun j => ⟨(d j).1, toU.onVertex (d j).1 (d j).2⟩))
              toA htoA (Equiv.refl dIdx) :=
  ⟨infra_615_closed P, infra_615_tail P, fun μ hμ ν hν A U A' U' toA toU incl incl'
      hνμ htoA htoU hincl hincl' hsq ι r hιcard hr halmost himg dIdx d hd =>
    infra_617_from_retractions P hν hμ hνμ A U A' U' toA toU incl incl'
      htoA htoU hincl hincl' hsq r hιcard hr halmost himg d hd⟩

end
end AEC
