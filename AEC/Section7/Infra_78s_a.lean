module

public import AEC.Section7.GeneralPresentationF
public import AEC.Section7.GeneralPackage
public import AEC.Section7.Infra_79s_s0_a
public import AEC.Section6.infra_69s_exists_seq
public import AEC.Section7.AllDominated
public import AEC.Section7.GeneralIsolation
public import AEC.Section7.Infra_79s_s0_b
public import AEC.Section7.Infra_72
public import AEC.Section7.ChainEngine
public import AEC.Section7.MixedDescent
public import AEC.Section7.IsolatedStage
public import AEC.Section7.Bookkeeping
public import AEC.Section6.LocalCharacter
public import AEC.Section6.infra_613s_trans
public import AEC.Section5.Lim

@[expose] public section
/-! ### From infra_78s_es_present -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the presentation arrow `X → X_0` to a larger level
- excerpt: aec.tex 2942 "Extend X by a presentation arrow to a level-κ object X_0"; eventual.pdf
  p.30 (Definition 5.2(2)) "Substitution of positions along an order embedding induces an arrow,
  including when the source and target levels differ".
- proof: chart `X ≅ G(λ)` (all level-`λ` objects are isomorphic: the empty diagram), followed by
  the presentation arrow of the initial-segment embedding `λ ↪ κ` of the level orders.
- note: piece of `infra_78s_en_seed`; general-scheme counterpart of `infra_78_presentation_arrow`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **A presentation arrow to a larger level.** -/
theorem infra_78s_es_present {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible) (hμκ : μ ≤ κ) (X : W.Object μ hμ) :
    ∃ (X0 : W.Object κ hκ) (ι0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ X0)),
      W.permitted (X := X) (Y := X0) ι0 := by
  classical
  obtain ⟨fs, ⟨N⟩⟩ := General.general_presentationData_F W hW
  have hμinf := W.eligible_infinite μ hμ
  have hJμ : #(lvlOrder μ) = μ := mk_lvlOrder hμinf
  have hJκ : #(lvlOrder κ) = κ := mk_lvlOrder (W.eligible_infinite κ hκ)
  have : Fact (IsPadded (lvlOrder μ)) := ⟨ret_padded _⟩
  have : Fact (IsPadded (lvlOrder κ)) := ⟨ret_padded _⟩
  have : Nonempty (lvlOrder μ) := mk_ne_zero_iff.mp (by rw [hJμ]; exact (aleph0_pos.trans_le hμinf).ne')
  have : Nonempty (lvlOrder κ) := mk_ne_zero_iff.mp (by
    rw [hJκ]; exact (aleph0_pos.trans_le (W.eligible_infinite κ hκ)).ne')
  let P := N.pres hμ (lvlOrder μ) hJμ
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  -- "In a chart": all level-`λ` objects are isomorphic
  obtain ⟨φ, hφ, -⟩ := (W.diagram_iso X P _ _ h0).1 (W.diagram_empty X P)
  -- "use the presentation arrow" of `λ ↪ κ`
  let emb : lvlOrder μ ↪o lvlOrder κ :=
    (Ordinal.ToType.mk.symm.toOrderEmbedding.trans
      (OrderEmbedding.ofStrictMono (Set.inclusion (Set.Iio_subset_Iio
        (Cardinal.ord_le_ord.2 (max_le_max hμκ le_rfl)))) (fun _ _ h => h))).trans
      Ordinal.ToType.mk.toOrderEmbedding
  obtain ⟨arr, harr, -⟩ := N.arrow hμ hκ (lvlOrder μ) (lvlOrder κ) emb hJμ hJκ
  exact ⟨_, φ.comp arr, W.comp _ _ (W.structural_iso X P φ hφ) harr⟩

end
end AEC
end

/-! ### From infra_78s_matrix -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme — the data of the matrix
- excerpt: aec.tex 2948-2969 "We construct continuous pairs X_i ≤ Y_i (i ≤ ρ^+) at level κ, with a
  single fixed b in all the upper objects. The invariant on the marked marginal is
  tp(b/X_i) = tp(b/X_0)^fr_{X_i}. (5) For i < ρ^+, we also keep increasing continuous sets
  R_i ⊆ X_i, S_i ⊆ Y_i, R_i ⊆ S_i, |R_i|, |S_i| ≤ ρ, with I_p ⊆ R_i and b ⊆ S_i. They are
  bookkeeping sets, not additional structure on the objects. Here are the two closure requirements
  at a stage i with cf(i) > λ. 1. Any specified at-most-λ sets of base and top parameters from
  R_i, S_i are contained in a pair A ≤ V of level-λ subobjects of X_i ≤ Y_i, with A ⊆ R_i and
  V ⊆ S_i. 2. Every tuple d of length at most λ from S_i has a sequence of at least λ copies
  inside R_i computing its actual type over X_i on all tests of size less than λ. For every
  subtuple and each such parameter test Z, all but at most |Z| + ℵ_0 of the copies give its joint
  D-diagram."
- note: definitions only (no proof obligations); used by the stubs of `infra_78s_pair`. The stage
  index is `(ρ⁺).ord.ToType` (stages `i < ρ⁺`), as in the single-model matrix
  (`AEC/Section7/MatrixEngine.lean`). Interpretation (not a repair): the mark is stated over the
  original `X` along `ι i : X → X_i` (the presentation arrow `X → X_0` followed by the chain), as
  in the single-model proof (`infra_78_stage_transport`): (5) is read as "the mark in `Y_i` is the
  tied free lift of `p` along `X → X_i`", which is (5) composed with the seed ("choose
  Y_0 ≥ X_0 containing a realization b of the free lift of p", 2944).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- The cofinality of a stage `i < ρ⁺` of the matrix ("a stage i with cf(i) > λ"). -/
noncomputable def General.stageCof78 {ρ : Cardinal.{u}} (i : (Order.succ ρ).ord.ToType) :
    Cardinal.{u} :=
  (Ordinal.ToType.toOrd i).1.cof

/-- "a bounded approximation list I_p in X which determines p at a sufficient testing arity"
(aec.tex 2938): the list is long, its test size is below the level, and diagrams over queries of
size at most its test size determine the type over `X`. -/
def General.Determines78 {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X : W.Object μ hμ} {p : GaloisTypeRep K S W hμ X} (seq : ApproximationSequence p) : Prop :=
  seq.τ < μ ∧ seq.τ + ℵ₀ < #seq.κIndex ∧
  ∀ (q : GaloisTypeRep K S W hμ X) (e : p.idx ≃ q.idx), q.ν = μ →
    (∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ X)), #β ≤ seq.τ →
      W.DiagramEq (X := p.host) (Y := q.host) (typeJoint (p := p) Z)
        (alignJoint e.symm (typeJoint (p := q) Z))) →
    SameGaloisType p q (Equiv.refl _) e.symm

/-- **The Prop 7.8 matrix** (aec.tex 2948-2985) over `X` (level `μ`) and the marginal `p`, at
level `κ`, with stages `i < ρ⁺`: continuous pairs `X_i ≤ Y_i`, arrows `X → X_i`, the fixed mark
`b` (moved along the `Y`-chain), the bookkeeping sets `R_i ⊆ X_i`, `S_i ⊆ Y_i` (increasing,
continuous, of size `≤ ρ`, `R_i ⊆ S_i`, `I_p ⊆ R_i`, `b ⊆ S_i`) and invariant (5). -/
structure General.Matrix78 (W : WorkingScheme K S) {μ κ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (hκ : κ ∈ W.eligible) (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X)
    (seq : ApproximationSequence p) (ρ : Cardinal.{u}) where
  Xs : (Order.succ ρ).ord.ToType → W.Object κ hκ
  Ys : (Order.succ ρ).ord.ToType → W.Object κ hκ
  stX : ∀ i k, i ≤ k → SystemArrow K S (W.asSystem hκ (Xs i)) (W.asSystem hκ (Xs k))
  stY : ∀ i k, i ≤ k → SystemArrow K S (W.asSystem hκ (Ys i)) (W.asSystem hκ (Ys k))
  stX_arrow : ∀ i k (h : i ≤ k), W.permitted (X := Xs i) (Y := Xs k) (stX i k h)
  stY_arrow : ∀ i k (h : i ≤ k), W.permitted (X := Ys i) (Y := Ys k) (stY i k h)
  stX_id : ∀ i, stX i i le_rfl = SystemArrow.refl _
  stY_id : ∀ i, stY i i le_rfl = SystemArrow.refl _
  stX_comp : ∀ i k l (h1 : i ≤ k) (h2 : k ≤ l),
    SystemArrow.comp (stX i k h1) (stX k l h2) = stX i l (h1.trans h2)
  stY_comp : ∀ i k l (h1 : i ≤ k) (h2 : k ≤ l),
    SystemArrow.comp (stY i k h1) (stY k l h2) = stY i l (h1.trans h2)
  /-- `X_i ≤ Y_i`. -/
  j : ∀ i, SystemArrow K S (W.asSystem hκ (Xs i)) (W.asSystem hκ (Ys i))
  j_arrow : ∀ i, W.permitted (X := Xs i) (Y := Ys i) (j i)
  j_sq : ∀ i k (h : i ≤ k), SystemArrow.comp (stX i k h) (j k) = SystemArrow.comp (j i) (stY i k h)
  /-- `X → X_0 → X_i` (presentation arrow, then the chain). -/
  ι : ∀ i, SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ (Xs i))
  ι_arrow : ∀ i, W.permitted (X := X) (Y := Xs i) (ι i)
  ι_comp : ∀ i k (h : i ≤ k), SystemArrow.comp (ι i) (stX i k h) = ι k
  /-- "a single fixed b in all the upper objects". -/
  b : ∀ i, p.idx → Occurrence K S (W.asSystem hκ (Ys i))
  b_comp : ∀ i k (h : i ≤ k) a, b k a = (stY i k h).mapOcc (b i a)
  R : ∀ i, Set (Occurrence K S (W.asSystem hκ (Xs i)))
  Sb : ∀ i, Set (Occurrence K S (W.asSystem hκ (Ys i)))
  R_card : ∀ i, #(R i) ≤ ρ
  S_card : ∀ i, #(Sb i) ≤ ρ
  R_mono : ∀ i k (h : i ≤ k), (stX i k h).mapOcc '' R i ⊆ R k
  S_mono : ∀ i k (h : i ≤ k), (stY i k h).mapOcc '' Sb i ⊆ Sb k
  R_sub_S : ∀ i, (j i).mapOcc '' R i ⊆ Sb i
  /-- `I_p ⊆ R_i`. -/
  anchors : ∀ i a k, (ι i).mapOcc (seq.family a k) ∈ R i
  /-- `b ⊆ S_i`. -/
  b_mem : ∀ i a, b i a ∈ Sb i
  /-- Continuity of the pairs at limits. -/
  contX : ∀ i, Order.IsSuccLimit i → ∀ x : Occurrence K S (W.asSystem hκ (Xs i)),
    ∃ k, ∃ hk : k < i, ∃ y, (stX k i hk.le).mapOcc y = x
  contY : ∀ i, Order.IsSuccLimit i → ∀ x : Occurrence K S (W.asSystem hκ (Ys i)),
    ∃ k, ∃ hk : k < i, ∃ y, (stY k i hk.le).mapOcc y = x
  /-- Continuity of the bookkeeping sets at limits. -/
  R_cont : ∀ i, Order.IsSuccLimit i → ∀ x ∈ R i, ∃ k, ∃ hk : k < i, ∃ y ∈ R k,
    (stX k i hk.le).mapOcc y = x
  S_cont : ∀ i, Order.IsSuccLimit i → ∀ x ∈ Sb i, ∃ k, ∃ hk : k < i, ∃ y ∈ Sb k,
    (stY k i hk.le).mapOcc y = x
  /-- The mark realizes `p` over `X` ("a realization b of the free lift of p", 2944). -/
  mark_type : ∀ i, SameGaloisType p ((asTuple (j i) (j_arrow i) (b i)).restrict (ι i) (ι_arrow i))
    (Equiv.refl _) (Equiv.refl _)
  /-- Invariant (5), read over `X` along `X → X_i`. -/
  inv5 : ∀ i, General.IsTiedFreeMixed (ι i) p (asTuple (j i) (j_arrow i) (b i)) (Equiv.refl _)

namespace General.Matrix78

variable {W : WorkingScheme K S} {μ κ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : GaloisTypeRep K S W hμ X}
  {seq : ApproximationSequence p} {ρ : Cardinal.{u}}

/-- The joint `(b, d)` of the mark with a list `d` from `Y_i`, as a tuple over `X_i`. -/
abbrev joint (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType)
    {J : Type u} (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))) :
    GaloisTypeRep K S W hκ (M.Xs i) :=
  asTuple (M.j i) (M.j_arrow i) (seqJoint (M.b i) d)

/-- **Closure requirement 1** at stage `i` (aec.tex 2963): "Any specified at-most-λ sets of base
and top parameters from R_i, S_i are contained in a pair A ≤ V of level-λ subobjects of
X_i ≤ Y_i, with A ⊆ R_i and V ⊆ S_i." -/
def Req1 (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType) : Prop :=
  ∀ (A0 : Set (Occurrence K S (W.asSystem hκ (M.Xs i))))
    (B0 : Set (Occurrence K S (W.asSystem hκ (M.Ys i)))),
    A0 ⊆ M.R i → B0 ⊆ M.Sb i → #A0 ≤ μ → #B0 ≤ μ →
    ∃ (A V : W.Object μ hμ)
      (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ (M.Xs i)))
      (fv : SystemArrow K S (W.asSystem hμ V) (W.asSystem hκ (M.Ys i)))
      (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ V)),
      W.permitted (X := A) (Y := M.Xs i) fa ∧ W.permitted (X := V) (Y := M.Ys i) fv ∧
      W.permitted (X := A) (Y := V) incl ∧
      SystemArrow.comp incl fv = SystemArrow.comp fa (M.j i) ∧
      A0 ⊆ Set.range fa.mapOcc ∧ B0 ⊆ Set.range fv.mapOcc ∧
      Set.range fa.mapOcc ⊆ M.R i ∧ Set.range fv.mapOcc ⊆ M.Sb i

/-- **Closure requirement 2** at stage `i` (aec.tex 2965): "Every tuple d of length at most λ from
S_i has a sequence of at least λ copies inside R_i computing its actual type over X_i on all tests
of size less than λ. For every subtuple and each such parameter test Z, all but at most
|Z| + ℵ_0 of the copies give its joint D-diagram." (The subtuple clause follows from the displayed
one, as in `ApproximationSequence.subtuple_uniform`.) -/
def Req2 (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType) : Prop :=
  ∀ {J : Type u} (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ μ → (∀ a, d a ∈ M.Sb i) →
    ∃ (κI : Type u) (fam : κI → J → Occurrence K S (W.asSystem hκ (M.Xs i))),
      μ ≤ #κI ∧ #(κI × J) < κ ∧ (∀ k a, fam k a ∈ M.R i) ∧
      ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ (M.Xs i))), #ι < μ →
        #{k : κI // ¬ W.DiagramEq (X := M.Ys i) (Y := M.Xs i)
          (typeJoint (p := asTuple (M.j i) (M.j_arrow i) d) Z) (seqJoint (fam k) Z)} ≤ #ι + ℵ₀

/-- **The successor dichotomy** at stage `i` (aec.tex 2973): "if some list d of length at most λ
from S_i makes tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3. It gives a
same-level extension of X_i in which this joint type has a nonfree extension ... The new base is
the extension just chosen."

REPAIR OF STUB DECOMPOSITION (Dec 8): the earlier form required a nonfree extension at the
successor for *every* nonisolated list at once; the paper applies Proposition 7.3 to *some* such
list ("if some list d ... apply Proposition 7.3"), so the successor carries a nonfree extension for
one chosen nonisolated list. -/
def Dich (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType) : Prop :=
  (∃ (J : Type u) (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ μ ∧
      (∀ a, d a ∈ M.Sb i) ∧ ¬ IsRelativelyIsolated (M.joint i d) (Equiv.refl _)) →
    ∃ (J : Type u) (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ μ ∧
      (∀ a, d a ∈ M.Sb i) ∧ ¬ IsRelativelyIsolated (M.joint i d) (Equiv.refl _) ∧
      ∃ k, ∃ hk : i ⋖ k, ¬ General.IsTiedFree (M.stX i k hk.le)
        ((asTuple (M.j k) (M.j_arrow k) ((M.stY i k hk.le).mapOcc ∘ seqJoint (M.b i) d)).restrict
          (M.stX i k hk.le) (M.stX_arrow i k hk.le))
        (asTuple (M.j k) (M.j_arrow k) ((M.stY i k hk.le).mapOcc ∘ seqJoint (M.b i) d))
        (Equiv.refl _)

/-- A stage at which "all the required lists are isolated" (aec.tex 2985): every list of length
at most `λ` from `S_i` is isolated jointly with `b`. -/
def Isolated (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType) : Prop :=
  ∀ {J : Type u} (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ μ → (∀ a, d a ∈ M.Sb i) →
    IsRelativelyIsolated (M.joint i d) (Equiv.refl _)

end General.Matrix78

end
end AEC
end

/-! ### From infra_78s_rename_iso -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: renaming U along the isomorphism X ≃ A keeps relative isolation
- excerpt: aec.tex 3001 "Renaming U along this isomorphism gives the asserted extension of the original X."
- note: piece of `general_proposition_7_8_scheme`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Relative isolation over `A` passes to `X` along a structural isomorphism `X ≃ A`. -/
theorem infra_78s_rename_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X A U : W.Object μ hμ}
    (φ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (hφ : W.IsStructIso (X := X) (Y := A) φ)
    (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
    (hincl : W.permitted (X := A) (Y := U) incl)
    {uIdx cIdx : Type u} (v : uIdx ⊕ cIdx → Occurrence K S (W.asSystem hμ U))
    (h : IsRelativelyIsolated (asTuple incl hincl v) (Equiv.refl _)) :
    IsRelativelyIsolated
      (asTuple (SystemArrow.comp φ incl) (W.comp φ incl (W.structural_iso X A φ hφ) hincl) v)
      (Equiv.refl _) := by
  classical
  have hb := W.isStructIso_bijective X A φ hφ
  have hφp : W.permitted (X := X) (Y := A) φ := W.structural_iso X A φ hφ
  let ψ := infra_79s_invArrow φ hb
  have hψ : W.permitted (X := A) (Y := X) ψ := by
    refine W.coherent ψ (SystemArrow.refl _) φ
      (W.structural_iso A A _ (W.isStructIso_refl A)) hφp (fun w => ?_)
    ext y
    exact infra_79s_invArrow_right φ hb w y
  obtain ⟨ι, Z, hι, hZ⟩ := h
  let baseA := asTuple incl hincl v
  let Z' : ι → Occurrence K S (W.asSystem hμ X) := fun j => ψ.mapOcc (Z j)
  refine ⟨ι, Z', hι, ?_⟩
  intro q' e' hq'ν hmarg hdiag
  have hmarg' := infra_79s_sameGalois_unrestrict φ hφp ψ hψ (infra_79s_invArrow_right φ hb)
    (t1 := baseA.marginal (Equiv.refl _)) (t2 := q'.marginal e') hmarg
  have hdiag' : W.DiagramEq (X := baseA.host) (Y := (q'.restrict ψ hψ).host)
      (alignJoint (Equiv.refl _) (typeJoint (p := baseA) Z))
      (alignJoint e' (typeJoint (p := q'.restrict ψ hψ) Z)) := by
    have hz : typeJoint (p := baseA.restrict φ hφp) Z' = typeJoint (p := baseA) Z := by
      funext j
      rcases j with k | j
      · rfl
      · change (⟨(Z j).1, incl.onVertex (Z j).1 (φ.onVertex (Z j).1
          (ψ.onVertex (Z j).1 (Z j).2))⟩ : Occurrence K S (W.asSystem hμ U)) = _
        rw [infra_79s_invArrow_right φ hb]
        rfl
    have hz' : typeJoint (p := q'.restrict ψ hψ) Z = typeJoint (p := q') Z' := by
      funext j
      rcases j with k | j <;> rfl
    rw [hz', ← hz]
    exact hdiag
  have hA := hZ (q'.restrict ψ hψ) e' hq'ν hmarg' hdiag'
  exact infra_79s_sameGalois_restrict_cancel φ hφp ψ hψ (infra_79s_invArrow_left φ hb) hA

end
end AEC
end

/-! ### From infra_78s_scc_copy -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: Lemma 6.9 copies of one top list in the base, with μ indices and the exception estimate
- excerpt: aec.tex 2969 "Lemma 6.9 supplies copies of each top list in the current base, at the test sizes below λ and with the displayed exception estimate."
- note: piece of `infra_78s_sc_close`. Proof: Lemma 6.9 (`infra_69s_exists_seq`) at κ with test size λ, restricted to λ of its indices (a subfamily keeps the exception estimate).
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Lemma 6.9 copies of a top list (scheme).** -/
theorem infra_78s_scc_copy (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ, κ ∈ T → μ < κ → ℵ₀ ≤ μ → ∀ (hκ : κ ∈ W.eligible) {X Y : W.Object κ hκ}
        (j : SystemArrow K S (W.asSystem hκ X) (W.asSystem hκ Y))
        (hj : W.permitted (X := X) (Y := Y) j) {J : Type u}
        (d : J → Occurrence K S (W.asSystem hκ Y)), #J ≤ μ →
        ∃ (κI : Type u) (fam : κI → J → Occurrence K S (W.asSystem hκ X)),
          #κI = μ ∧
          ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ X)), #ι < μ →
            #{l : κI // ¬ W.DiagramEq (X := Y) (Y := X)
              (typeJoint (p := asTuple j hj d) Z) (seqJoint (fam l) Z)} ≤ #ι + ℵ₀ := by
  obtain ⟨T, hT, H⟩ := infra_69s_exists_seq W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro μ κ hκT hμκ hμ0 hκ X Y j hj J d hJ
  obtain ⟨seq, hle, hbig, -, hτ⟩ := H κ hκT hκ (asTuple j hj d) rfl (hJ.trans_lt hμκ) μ hμκ
  have hτμ : seq.τ = μ := by rw [hτ, max_eq_left hμ0]
  have hμI : μ ≤ #seq.κIndex := by
    rw [← hτμ]; exact (le_self_add).trans hbig.le
  obtain ⟨s, hs⟩ := Cardinal.le_mk_iff_exists_set.1 hμI
  refine ⟨s, fun l => seq.family l.1, hs, fun {ι} Z hι => ?_⟩
  refine le_trans ?_ (seq.few_exceptions Z (hτμ ▸ hι.le))
  exact Cardinal.mk_le_of_injective (f := fun l => ⟨l.1.1, l.2⟩)
    (fun a b h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)))

end
end AEC
end

/-! ### From infra_78s_scc_pair -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: mixed Löwenheim–Skolem pairs — a level-λ pair inside a level-κ pair covering a given small part
- excerpt: aec.tex 2969 "Mixed Löwenheim--Skolem supplies the requested level-λ pairs."
- note: piece of `infra_78s_sc_close`; general-scheme counterpart of `infra_78_mixed_ls_pair` (MixedLevel.lean). Proof: Definition 5.2(2) mixed downward closure twice and factorization through the image (`infra_79s_factorImage`).
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Mixed Löwenheim–Skolem pair (scheme).** -/
theorem infra_78s_scc_pair {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible) (hμκ : μ ≤ κ) {X Y : W.Object κ hκ}
    (j : SystemArrow K S (W.asSystem hκ X) (W.asSystem hκ Y)) (hj : W.permitted (X := X) (Y := Y) j)
    (A0 : Set (Occurrence K S (W.asSystem hκ X))) (B0 : Set (Occurrence K S (W.asSystem hκ Y)))
    (hA : #A0 ≤ μ) (hB : #B0 ≤ μ) :
    ∃ (A V : W.Object μ hμ)
      (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ X))
      (fv : SystemArrow K S (W.asSystem hμ V) (W.asSystem hκ Y))
      (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ V)),
      W.permitted (X := A) (Y := X) fa ∧ W.permitted (X := V) (Y := Y) fv ∧
      W.permitted (X := A) (Y := V) incl ∧
      SystemArrow.comp incl fv = SystemArrow.comp fa j ∧
      A0 ⊆ Set.range fa.mapOcc ∧ B0 ⊆ Set.range fv.mapOcc ∧
      #(Set.range fa.mapOcc) ≤ μ ∧ #(Set.range fv.mapOcc) ≤ μ := by
  classical
  have hdown : HasMixedDownward W := hW.core.2.1
  obtain ⟨A, fa, hfa, hcovA⟩ := hdown.downward hκ hμ X A0 Subtype.val hμκ hA
  let B1 : Set (Occurrence K S (W.asSystem hκ Y)) :=
    B0 ∪ Set.range (fun x : Occurrence K S (W.asSystem hμ A) => j.mapOcc (fa.mapOcc x))
  have hB1 : #B1 ≤ μ :=
    (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le (W.eligible_infinite μ hμ) hB
      (Cardinal.mk_range_le.trans (General.cardOcc A)))
  obtain ⟨V, fv, hfv, hcovV⟩ := hdown.downward hκ hμ Y B1 Subtype.val hμκ hB1
  obtain ⟨g, hg, hgc⟩ := infra_79s_factorImage (SystemArrow.comp fa j) fv (W.comp _ _ hfa hj) hfv
    (fun x => by
      obtain ⟨y, hy⟩ := hcovV ⟨_, Or.inr ⟨x, rfl⟩⟩
      exact ⟨y, hy⟩)
  refine ⟨A, V, fa, fv, g, hfa, hfv, hg, hgc, fun x hx => ?_, fun x hx => ?_,
    Cardinal.mk_range_le.trans (General.cardOcc A), Cardinal.mk_range_le.trans (General.cardOcc V)⟩
  · obtain ⟨y, hy⟩ := hcovA ⟨x, hx⟩
    exact ⟨y, hy.symm⟩
  · obtain ⟨y, hy⟩ := hcovV ⟨x, Or.inl hx⟩
    exact ⟨y, hy.symm⟩

end
end AEC
end

/-! ### From infra_78s_tied_reindex -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: tied freeness of a marked list does not depend on the indexing of the list
- excerpt: aec.tex 2981 "There are at most ρ^λ = ρ possible lists in the resulting fixed S_j. ... Consequently one fixed list d witnesses nonfree extensions at stationarily many stages."
- note: piece of `infra_78s_stage`: the fixed list is counted up to reindexing by its length (a cardinal ≤ λ); freeness is invariant under that reindexing. Proved (Dec 8): left congruence (`infra_79s_tiedFreeMixed_left_congr`, equal joints) and right congruence along the identity Galois identification (`infra_79s_tiedFreeMixed_right_congr`). Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Reindexing a list keeps tied freeness (any scheme).** -/
theorem infra_78s_tied_reindex {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B Y : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (j : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ Y))
    (hj : W.permitted (X := B) (Y := Y) j) {I I' : Type u}
    (V : I → Occurrence K S (W.asSystem hμ Y)) (V' : I' → Occurrence K S (W.asSystem hμ Y))
    (π : I' ≃ I) (hV : ∀ t, V' t = V (π t)) (hI : #I < μ)
    (h : General.IsTiedFree f ((asTuple j hj V).restrict f hf) (asTuple j hj V) (Equiv.refl _)) :
    General.IsTiedFree f ((asTuple j hj V').restrict f hf) (asTuple j hj V') (Equiv.refl _) := by
  classical
  have hI' : #I' < μ := (Cardinal.mk_congr π).trans_lt hI
  have hL : General.IsTiedFreeMixed f ((asTuple j hj V').restrict f hf) (asTuple j hj V)
      (π.trans (Equiv.refl _)) := by
    have h' : General.IsTiedFreeMixed f ((asTuple j hj V).restrict f hf) (asTuple j hj V)
        (Equiv.refl _) := h
    refine infra_79s_tiedFreeMixed_left_congr (q := (asTuple j hj V).restrict f hf)
      (q' := (asTuple j hj V').restrict f hf) (qB := asTuple j hj V) f (Equiv.refl _) π h'
      (fun {β} Z hβ => ?_)
    have heq : (typeJoint (p := (asTuple j hj V').restrict f hf) Z) =
        (fun s => typeJoint (p := (asTuple j hj V).restrict f hf) Z (Sum.map π id s)) := by
      funext s
      rcases s with t | b
      · exact hV t
      · rfl
    rw [heq]
    exact W.diagram_refl _ _
  have hS : SameGaloisType (asTuple j hj V) (asTuple j hj V') π.symm (Equiv.refl _) := by
    refine ⟨μ, hμ, Y, SystemArrow.refl _, SystemArrow.refl _,
      W.structural_iso Y Y _ (W.isStructIso_refl Y), W.structural_iso Y Y _ (W.isStructIso_refl Y),
      fun v => rfl, fun t => ?_⟩
    change (⟨(V (π.symm.symm t)).1, (V (π.symm.symm t)).2⟩ : Occurrence K S (W.asSystem hμ Y)) =
      ⟨(V' t).1, (V' t).2⟩
    rw [Equiv.symm_symm, hV t]
  have hR := infra_79s_tiedFreeMixed_right_congr (q := (asTuple j hj V').restrict f hf)
    (qB := asTuple j hj V) (qB' := asTuple j hj V') f (π.trans (Equiv.refl _)) π.symm hL hS hI'
    (le_refl μ) (le_refl μ)
  have key : ∀ e' : I' ≃ I', e' = Equiv.refl _ →
      General.IsTiedFreeMixed f ((asTuple j hj V').restrict f hf) (asTuple j hj V') e' →
      General.IsTiedFree f ((asTuple j hj V').restrict f hf) (asTuple j hj V') (Equiv.refl _) := by
    rintro e' rfl h'
    exact h'
  exact key _ (by ext t; exact π.symm_apply_apply t) hR

end
end AEC
end

/-! ### From infra_78s_tied_restrict -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: restriction of tied freeness along X → A → B ("Its restrictions at every later successor are then free from their preceding base")
- excerpt: aec.tex 2983 "Local character makes its type free from some X_j. Its restrictions at every later successor are then free from their preceding base"
- note: piece of `infra_78s_st_free`; general-scheme port of `infra_78_tiedFree_restrict` (TiedLocalCharacter.lean). Proved (Dec 8): a move along `g` pushes along the permitted `f` to a move along `g ≫ f` (`diagram_preserved`), and the anchored joint of `q ↾ A` on `Z` is that of `q` on `f(Z)`. Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The tuple coordinates of a long approximation sequence are below the level (any scheme). -/
theorem infra_78s_idx_lt_of_seq {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {q : GaloisTypeRep K S W hμ A}
    (seq : ApproximationSequence q) (hκ : seq.τ + ℵ₀ < #seq.κIndex) :
    #q.idx < μ := by
  have hne : Nonempty seq.κIndex := by
    rw [← Cardinal.mk_ne_zero_iff]
    exact (bot_le.trans_lt hκ).ne'
  obtain ⟨k⟩ := hne
  have hle : #q.idx ≤ #(seq.κIndex × q.idx) := by
    rw [← Cardinal.lift_id #q.idx, ← Cardinal.lift_id #(seq.κIndex × q.idx)]
    exact Cardinal.lift_mk_le'.2 ⟨⟨fun j => (k, j), fun a b h => (Prod.mk.inj h).2⟩⟩
  exact hle.trans_lt seq.concat_bounded

/-- **Restriction of tied freeness (any scheme).** If `q` over `B` is tied free along `X → A → B`
from its restriction to `X`, then `q ↾ A` is tied free along `X → A` from the same restriction. -/
theorem infra_78s_tied_restrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X A B : W.Object μ hμ}
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (hg : W.permitted (X := X) (Y := A) g)
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : GaloisTypeRep K S W hμ B)
    (h : General.IsTiedFree (SystemArrow.comp g f)
      (q.restrict (SystemArrow.comp g f) (W.comp g f hg hf)) q (Equiv.refl _)) :
    General.IsTiedFree g ((q.restrict f hf).restrict g hg) (q.restrict f hf) (Equiv.refl _) := by
  intro seq ι Z Z0 hκ hι hιμ hmove
  have hidx : #q.idx < μ :=
    infra_78s_idx_lt_of_seq (q := (q.restrict f hf).restrict g hg) seq hκ
  have hsum : #(q.idx ⊕ ι) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hidx hιμ
  let fZ : ι → Occurrence K S (W.asSystem hμ B) := fun b => f.mapOcc (Z b)
  have hmove' : General.infra_73_isMove (SystemArrow.comp g f) seq fZ Z0 := by
    intro i
    have h1 := hmove i
    let ys := seqJoint
      (fun j => (⟨(seq.family i j).1, g.onVertex (seq.family i j).1 (seq.family i j).2⟩ :
        Occurrence K S (W.asSystem hμ A))) Z
    have h2 := W.diagram_preserved A B f hf ys hsum hsum
    have hpush : (fun t => (⟨(ys t).1, f.onVertex (ys t).1 (ys t).2⟩ :
        Occurrence K S (W.asSystem hμ B))) =
        seqJoint (fun j => (⟨(seq.family i j).1,
          (SystemArrow.comp g f).onVertex (seq.family i j).1 (seq.family i j).2⟩ :
            Occurrence K S (W.asSystem hμ B))) fZ := by
      funext t
      cases t <;> rfl
    rw [hpush] at h2
    exact W.diagram_trans _ _ _ _ _ _ h1 h2
  exact h seq fZ Z0 hκ hι hιμ hmove'

end
end AEC
end

/-! ### From infra_78s_anchors -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the anchor list I_p
- excerpt: aec.tex 2938 "Fix a bounded approximation list I_p in X which determines p at a
  sufficient testing arity."
- note: piece of `infra_78s_pair`. "determines p at a sufficient testing arity" is
  `General.Determines78`: diagrams over queries of size at most the list's test size determine
  the type. Proof: Lemma 6.9 for any scheme (`infra_69s_exists_seq`) at the test size
  `g(|p| + ℵ₀)` of Theorem 6.6's testing bound (`infra_72_differing_test`, aec.tex 2643), as in
  `infra_610s_unique`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The anchors `I_p`: an approximation sequence for `p` determining `p`. -/
theorem infra_78s_anchors {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X)
        (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ → #p.idx ≤ θ → p.ν = μ →
        ∃ seq : ApproximationSequence p, General.Determines78 seq := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T9, h9, H9⟩ := infra_69s_exists_seq W hW T5 hT5
  refine ⟨tail.T ∩ T9, tail.subclass.inter h9, ?_⟩
  rintro μ ⟨hμT, m9⟩ hμ X p θ hθ hθμ hpθ hpν
  have hidx : #p.idx < μ := hpθ.trans_lt hθμ
  have hμ0 : ℵ₀ < μ := (tail.mem hμT).2.1
  have hτ0 : tail.g (max (#p.idx) ℵ₀) < μ :=
    (tail.mem hμT).2.2 _ (le_max_right _ _) (max_lt hidx hμ0)
  obtain ⟨seq, hlo, hlong, hτμ, -⟩ := H9 μ m9 hμ p hpν hidx _ hτ0
  refine ⟨seq, hτμ, hlong, fun q e hq hagree => ?_⟩
  -- Theorem 6.6 at `μ` (aec.tex 2643): otherwise a query of size at most `g(|p| + ℵ₀)` in `X`
  -- separates the two types
  by_contra hne
  obtain ⟨β, Z, hβ, hnot⟩ := infra_72_differing_test hW tail hμT p q (Equiv.refl _) e.symm hpν hq
    hidx hne
  apply hnot
  have h := hagree Z (hβ.trans hlo)
  convert h using 1
  funext t
  cases t <;> rfl

end
end AEC
end

/-! ### From infra_78s_eb_engine -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the engine of the ρ⁺ recursion — from a seed stage, a successor operator and unions at limits, the continuous matrix of stages whose every successor step is an instance of the operator
- excerpt: aec.tex 2948-2956 "We construct continuous pairs X_i ≤ Y_i (i ≤ ρ^+) at level κ, with a single fixed b in all the upper objects. ... For i < ρ^+, we also keep increasing continuous sets R_i ⊆ X_i, S_i ⊆ Y_i, R_i ⊆ S_i, |R_i|, |S_i| ≤ ρ, with I_p ⊆ R_i and b ⊆ S_i."
- note: piece of `infra_78s_eb_matrix`; general-scheme counterpart of the single-model MatrixEngine / MatrixRecursion (stage data `Infra78Stage`, stage arrows `infra_78_StageArr`, limit specification `infra_78_LimSpec`). The stage data `General.Stage78` is one column of `General.Matrix78`; `General.StageArr78` is one step of its chain; `General.IsUnion78` is the continuity of a union stage over a chain of stages. Planned proof: transfinite recursion on `(ρ⁺).ord.ToType` (`WellFounded.fix`) carrying the coherent chain of stages below each stage, as in `infra_78_pairMatrix`. Proved (Dec 8) by the generic engine `infra_78_coherent_chain_engine` (ChainEngine.lean) with step data `General.Mor78` (interpretation, see below); limits are the chosen unions, successors the chosen operator instances.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **A stage of the Prop 7.8 matrix** (one column of `General.Matrix78`): a pair `X_i ≤ Y_i` at
level `κ`, the arrow `X → X_i`, the mark `b` in `Y_i`, the bookkeeping sets and invariant (5). -/
structure General.Stage78 (W : WorkingScheme K S) {μ κ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (hκ : κ ∈ W.eligible) (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X)
    (seq : ApproximationSequence p) (ρ : Cardinal.{u}) where
  Xo : W.Object κ hκ
  Yo : W.Object κ hκ
  j : SystemArrow K S (W.asSystem hκ Xo) (W.asSystem hκ Yo)
  j_arrow : W.permitted (X := Xo) (Y := Yo) j
  ι : SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ Xo)
  ι_arrow : W.permitted (X := X) (Y := Xo) ι
  b : p.idx → Occurrence K S (W.asSystem hκ Yo)
  R : Set (Occurrence K S (W.asSystem hκ Xo))
  Sb : Set (Occurrence K S (W.asSystem hκ Yo))
  R_card : #R ≤ ρ
  S_card : #Sb ≤ ρ
  R_sub_S : j.mapOcc '' R ⊆ Sb
  anchors : ∀ a k, ι.mapOcc (seq.family a k) ∈ R
  b_mem : ∀ a, b a ∈ Sb
  mark_type : SameGaloisType p ((asTuple j j_arrow b).restrict ι ι_arrow)
    (Equiv.refl _) (Equiv.refl _)
  inv5 : General.IsTiedFreeMixed ι p (asTuple j j_arrow b) (Equiv.refl _)

variable {W : WorkingScheme K S} {μ κ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : GaloisTypeRep K S W hμ X}
  {seq : ApproximationSequence p} {ρ : Cardinal.{u}}

/-- **A step between stages**: compatible arrows of the pairs, fixing `X → X_i` and `b`, carrying
the bookkeeping sets forward. -/
structure General.StageArr78 (s t : General.Stage78 W hμ hκ X p seq ρ) where
  fX : SystemArrow K S (W.asSystem hκ s.Xo) (W.asSystem hκ t.Xo)
  fY : SystemArrow K S (W.asSystem hκ s.Yo) (W.asSystem hκ t.Yo)
  hfX : W.permitted (X := s.Xo) (Y := t.Xo) fX
  hfY : W.permitted (X := s.Yo) (Y := t.Yo) fY
  sq : SystemArrow.comp fX t.j = SystemArrow.comp s.j fY
  ι_comp : SystemArrow.comp s.ι fX = t.ι
  b_comp : ∀ a, t.b a = fY.mapOcc (s.b a)
  R_mono : fX.mapOcc '' s.R ⊆ t.R
  S_mono : fY.mapOcc '' s.Sb ⊆ t.Sb

/-- A coherent chain of stages indexed by a preorder. -/
structure General.StageChain78 (W : WorkingScheme K S) {μ κ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (hκ : κ ∈ W.eligible) (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X)
    (seq : ApproximationSequence p) (ρ : Cardinal.{u}) (I : Type u) [Preorder I] where
  st : I → General.Stage78 W hμ hκ X p seq ρ
  arr : ∀ a b, a ≤ b → General.StageArr78 (st a) (st b)
  compX : ∀ a b c (h1 : a ≤ b) (h2 : b ≤ c),
    SystemArrow.comp (arr a b h1).fX (arr b c h2).fX = (arr a c (h1.trans h2)).fX
  compY : ∀ a b c (h1 : a ≤ b) (h2 : b ≤ c),
    SystemArrow.comp (arr a b h1).fY (arr b c h2).fY = (arr a c (h1.trans h2)).fY

/-- `u` with the arrows `g` is a **union** of the chain `C` ("At limits use the working scheme's
unions"): the arrows are compatible and every element of the pair and of the bookkeeping sets comes
from some stage of the chain. -/
def General.IsUnion78 {I : Type u} [Preorder I]
    (C : General.StageChain78 W hμ hκ X p seq ρ I) (u : General.Stage78 W hμ hκ X p seq ρ)
    (g : ∀ a, General.StageArr78 (C.st a) u) : Prop :=
  (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fX (g b).fX = (g a).fX) ∧
  (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fY (g b).fY = (g a).fY) ∧
  (∀ x : Occurrence K S (W.asSystem hκ u.Xo), ∃ a y, (g a).fX.mapOcc y = x) ∧
  (∀ x : Occurrence K S (W.asSystem hκ u.Yo), ∃ a y, (g a).fY.mapOcc y = x) ∧
  (∀ x ∈ u.R, ∃ a, ∃ y ∈ (C.st a).R, (g a).fX.mapOcc y = x) ∧
  (∀ x ∈ u.Sb, ∃ a, ∃ y ∈ (C.st a).Sb, (g a).fY.mapOcc y = x)

namespace General.Matrix78

/-- The stage `i` of a matrix. -/
def stage (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType) :
    General.Stage78 W hμ hκ X p seq ρ where
  Xo := M.Xs i
  Yo := M.Ys i
  j := M.j i
  j_arrow := M.j_arrow i
  ι := M.ι i
  ι_arrow := M.ι_arrow i
  b := M.b i
  R := M.R i
  Sb := M.Sb i
  R_card := M.R_card i
  S_card := M.S_card i
  R_sub_S := M.R_sub_S i
  anchors := M.anchors i
  b_mem := M.b_mem i
  mark_type := M.mark_type i
  inv5 := M.inv5 i

/-- The step `i ≤ k` of a matrix. -/
def arr (M : General.Matrix78 W hμ hκ X p seq ρ) (i k : (Order.succ ρ).ord.ToType) (h : i ≤ k) :
    General.StageArr78 (M.stage i) (M.stage k) where
  fX := M.stX i k h
  fY := M.stY i k h
  hfX := M.stX_arrow i k h
  hfY := M.stY_arrow i k h
  sq := M.j_sq i k h
  ι_comp := M.ι_comp i k h
  b_comp := M.b_comp i k h
  R_mono := M.R_mono i k h
  S_mono := M.S_mono i k h

end General.Matrix78

/-! ### Stage arrows: identity, composition, and non-dependent step data for the generic engine

Interpretation (not a repair): the generic coherent-chain
engine `infra_78_coherent_chain_engine` (ChainEngine.lean) wants non-dependent step data; the
steps are packed as `General.Mor78` (a formal identity, a step `s → t` with its endpoints, or
junk for mismatched composites), and the matrix arrows are read back by `General.Mor78.eval`. -/

/-- The identity step. -/
def General.StageArr78.refl (s : General.Stage78 W hμ hκ X p seq ρ) : General.StageArr78 s s where
  fX := SystemArrow.refl _
  fY := SystemArrow.refl _
  hfX := W.structural_iso _ _ _ (W.isStructIso_refl _)
  hfY := W.structural_iso _ _ _ (W.isStructIso_refl _)
  sq := SystemArrow.ext fun _ => Language.Embedding.ext fun _ => rfl
  ι_comp := SystemArrow.ext fun _ => Language.Embedding.ext fun _ => rfl
  b_comp := fun _ => rfl
  R_mono := by rintro _ ⟨x, hx, rfl⟩; exact hx
  S_mono := by rintro _ ⟨x, hx, rfl⟩; exact hx

/-- Composite of steps. -/
def General.StageArr78.comp {s t w : General.Stage78 W hμ hκ X p seq ρ}
    (f : General.StageArr78 s t) (g : General.StageArr78 t w) : General.StageArr78 s w where
  fX := SystemArrow.comp f.fX g.fX
  fY := SystemArrow.comp f.fY g.fY
  hfX := W.comp _ _ f.hfX g.hfX
  hfY := W.comp _ _ f.hfY g.hfY
  sq := by
    rw [SystemArrow.comp_assoc, g.sq, ← SystemArrow.comp_assoc f.fX, f.sq, SystemArrow.comp_assoc]
  ι_comp := by rw [← SystemArrow.comp_assoc, f.ι_comp, g.ι_comp]
  b_comp := fun a => by rw [g.b_comp, f.b_comp]; rfl
  R_mono := by rintro _ ⟨x, hx, rfl⟩; exact g.R_mono ⟨_, f.R_mono ⟨x, hx, rfl⟩, rfl⟩
  S_mono := by rintro _ ⟨x, hx, rfl⟩; exact g.S_mono ⟨_, f.S_mono ⟨x, hx, rfl⟩, rfl⟩

theorem General.StageArr78.ext' {s t : General.Stage78 W hμ hκ X p seq ρ}
    {f g : General.StageArr78 s t} (hX : f.fX = g.fX) (hY : f.fY = g.fY) : f = g := by
  cases f; cases g; cases hX; cases hY; rfl

theorem General.StageArr78.refl_comp {s t : General.Stage78 W hμ hκ X p seq ρ}
    (f : General.StageArr78 s t) : (General.StageArr78.refl s).comp f = f :=
  General.StageArr78.ext' (SystemArrow.ext fun _ => Language.Embedding.ext fun _ => rfl)
    (SystemArrow.ext fun _ => Language.Embedding.ext fun _ => rfl)

theorem General.StageArr78.comp_refl {s t : General.Stage78 W hμ hκ X p seq ρ}
    (f : General.StageArr78 s t) : f.comp (General.StageArr78.refl t) = f :=
  General.StageArr78.ext' (SystemArrow.ext fun _ => Language.Embedding.ext fun _ => rfl)
    (SystemArrow.ext fun _ => Language.Embedding.ext fun _ => rfl)

theorem General.StageArr78.comp_assoc {s t w z : General.Stage78 W hμ hκ X p seq ρ}
    (f : General.StageArr78 s t) (g : General.StageArr78 t w) (h : General.StageArr78 w z) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  General.StageArr78.ext' (SystemArrow.comp_assoc _ _ _) (SystemArrow.comp_assoc _ _ _)

/-- Non-dependent step data: a formal identity, a step with its endpoints, or junk. -/
inductive General.Mor78 (W : WorkingScheme K S) {μ κ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (hκ : κ ∈ W.eligible) (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X)
    (seq : ApproximationSequence p) (ρ : Cardinal.{u}) where
  | idm
  | arr (s t : General.Stage78 W hμ hκ X p seq ρ) (f : General.StageArr78 s t)
  | junk

namespace General.Mor78

/-- `x` is a step from `s` to `t`. -/
def Arr (s t : General.Stage78 W hμ hκ X p seq ρ) : General.Mor78 W hμ hκ X p seq ρ → Prop
  | .idm => s = t
  | .arr s' t' _ => s' = s ∧ t' = t
  | .junk => False

open Classical in
/-- Composite of step data (junk when the endpoints do not match). -/
noncomputable def comp : General.Mor78 W hμ hκ X p seq ρ → General.Mor78 W hμ hκ X p seq ρ →
    General.Mor78 W hμ hκ X p seq ρ
  | .idm, g => g
  | .arr s t f, .idm => .arr s t f
  | .arr s t f, .arr s' t' g =>
      if h : t = s' then .arr s t' (f.comp (by subst h; exact g)) else .junk
  | .arr _ _ _, .junk => .junk
  | .junk, _ => .junk

theorem comp_arr_arr {s t w : General.Stage78 W hμ hκ X p seq ρ} (f : General.StageArr78 s t)
    (g : General.StageArr78 t w) : comp (.arr s t f) (.arr t w g) = .arr s w (f.comp g) := by
  simp only [comp]; rfl

/-- Read a step back. -/
def eval : ∀ (x : General.Mor78 W hμ hκ X p seq ρ) {s t : General.Stage78 W hμ hκ X p seq ρ},
    x.Arr s t → General.StageArr78 s t
  | .idm, s, _, h => by subst h; exact General.StageArr78.refl s
  | .arr _ _ f, _, _, h => by obtain ⟨rfl, rfl⟩ := h; exact f
  | .junk, _, _, h => h.elim

theorem comp_idm (f : General.Mor78 W hμ hκ X p seq ρ) : comp f .idm = f := by
  cases f <;> rfl

theorem comp_assoc' (f g h : General.Mor78 W hμ hκ X p seq ρ) :
    comp (comp f g) h = comp f (comp g h) := by
  cases f with
  | idm => rfl
  | junk => cases g <;> cases h <;> rfl
  | arr s1 t1 f =>
    cases g with
    | idm => cases h <;> rfl
    | junk => cases h <;> rfl
    | arr s2 t2 g =>
      cases h with
      | idm =>
        simp only [comp]
        split_ifs <;> rfl
      | junk =>
        simp only [comp]
        split_ifs <;> rfl
      | arr s3 t3 h =>
        by_cases h1 : t1 = s2
        · subst h1
          by_cases h2 : t2 = s3
          · subst h2
            rw [comp_arr_arr, comp_arr_arr, comp_arr_arr, comp_arr_arr, General.StageArr78.comp_assoc]
          · simp [comp, h2]
        · by_cases h2 : t2 = s3
          · subst h2
            simp [comp, h1]
          · simp [comp, h1, h2]

theorem arr_comp {s t : General.Stage78 W hμ hκ X p seq ρ} :
    ∀ {x y : General.Mor78 W hμ hκ X p seq ρ} {w}, x.Arr s t → y.Arr t w → (comp x y).Arr s w
  | .idm, y, w, hx, hy => by subst hx; exact hy
  | .arr _ _ _, .idm, w, hx, hy => by subst hy; exact hx
  | .arr _ _ _, .arr _ _ _, w, hx, hy => by
      obtain ⟨rfl, rfl⟩ := hx; obtain ⟨rfl, rfl⟩ := hy
      rw [comp_arr_arr]; exact ⟨rfl, rfl⟩
  | .arr _ _ _, .junk, _, _, hy => hy.elim
  | .junk, _, _, hx, _ => hx.elim

theorem eval_congr {s t : General.Stage78 W hμ hκ X p seq ρ} {x y : General.Mor78 W hμ hκ X p seq ρ}
    (hxy : x = y) (hx : x.Arr s t) (hy : y.Arr s t) : eval x hx = eval y hy := by
  subst hxy; rfl

theorem eval_comp {s t : General.Stage78 W hμ hκ X p seq ρ} :
    ∀ {x y : General.Mor78 W hμ hκ X p seq ρ} {w} (hx : x.Arr s t) (hy : y.Arr t w)
      (hxy : (comp x y).Arr s w), eval (comp x y) hxy = (eval x hx).comp (eval y hy)
  | .idm, y, w, hx, hy, hxy => by
      subst hx; exact (General.StageArr78.refl_comp _).symm
  | .arr _ _ _, .idm, w, hx, hy, hxy => by
      subst hy; exact (General.StageArr78.comp_refl _).symm
  | .arr _ _ _, .arr _ _ _, w, hx, hy, hxy => by
      obtain ⟨rfl, rfl⟩ := hx; obtain ⟨rfl, rfl⟩ := hy
      exact (eval_congr (comp_arr_arr _ _) hxy ⟨rfl, rfl⟩).trans rfl
  | .arr _ _ _, .junk, _, _, hy, _ => hy.elim
  | .junk, _, _, hx, _, _ => hx.elim

/-- Post-composing step data with a step. -/
theorem comp_arr {s t u : General.Stage78 W hμ hκ X p seq ρ} (g : General.StageArr78 t u) :
    ∀ {x : General.Mor78 W hμ hκ X p seq ρ} (hx : x.Arr s t),
      comp x (.arr t u g) = .arr s u ((eval x hx).comp g)
  | .idm, hx => by subst hx; exact congrArg (General.Mor78.arr s u) (General.StageArr78.refl_comp g).symm
  | .arr _ _ _, hx => by obtain ⟨rfl, rfl⟩ := hx; rw [comp_arr_arr]; rfl
  | .junk, hx => hx.elim

end General.Mor78

/-- Every stage index has an immediate successor (`ρ⁺` is a limit ordinal). -/
theorem General.infra_78s_eb_covBy (hρ : ℵ₀ ≤ ρ) (i : (Order.succ ρ).ord.ToType) : ∃ k, i ⋖ k := by
  apply exists_covBy_of_wellFoundedLT
  intro hmax
  have hlim := Cardinal.isSuccLimit_ord (hρ.trans (Order.le_succ ρ))
  have h1 : Order.succ (Ordinal.ToType.toOrd i).1 < (Order.succ ρ).ord :=
    hlim.succ_lt (Ordinal.ToType.toOrd i).2
  let b : (Order.succ ρ).ord.ToType := Ordinal.ToType.mk ⟨_, h1⟩
  have hib : Ordinal.ToType.mk (Ordinal.ToType.toOrd i) < b :=
    Ordinal.ToType.mk.lt_iff_lt.2 (Order.lt_succ (Ordinal.ToType.toOrd i).1)
  rw [Ordinal.ToType.mk.apply_symm_apply] at hib
  exact (not_le.2 hib) (hmax hib.le)

/-- The chain of stages read off restricted step data satisfying the chain laws. -/
noncomputable def General.chainOf78 {k : (Order.succ ρ).ord.ToType}
    (cf : Set.Iio k → General.Stage78 W hμ hκ X p seq ρ)
    (mf : Set.Iio k → Set.Iio k → General.Mor78 W hμ hκ X p seq ρ)
    (hA : ∀ i j, i ≤ j → (mf i j).Arr (cf i) (cf j))
    (hC : ∀ i j l, i ≤ j → j ≤ l → mf i l = General.Mor78.comp (mf i j) (mf j l)) :
    General.StageChain78 W hμ hκ X p seq ρ {a // a < k} where
  st a := cf ⟨a.1, a.2⟩
  arr a b h := (mf ⟨a.1, a.2⟩ ⟨b.1, b.2⟩).eval (hA _ _ h)
  compX a b c h1 h2 := (congrArg General.StageArr78.fX
    ((General.Mor78.eval_congr (hC ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ ⟨c.1, c.2⟩ h1 h2) _
      (General.Mor78.arr_comp (hA _ _ h1) (hA _ _ h2))).trans
      (General.Mor78.eval_comp (hA _ _ h1) (hA _ _ h2) _))).symm
  compY a b c h1 h2 := (congrArg General.StageArr78.fY
    ((General.Mor78.eval_congr (hC ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ ⟨c.1, c.2⟩ h1 h2) _
      (General.Mor78.arr_comp (hA _ _ h1) (hA _ _ h2))).trans
      (General.Mor78.eval_comp (hA _ _ h1) (hA _ _ h2) _))).symm

/-- The successor operator of the engine: a chosen instance of `Succ`. -/
noncomputable def General.sop78
    (Succ : ∀ s t : General.Stage78 W hμ hκ X p seq ρ, General.StageArr78 s t → Prop)
    (hsucc : ∀ s, ∃ t, ∃ f : General.StageArr78 s t, Succ s t f) (_ : (Order.succ ρ).ord.ToType)
    (s : General.Stage78 W hμ hκ X p seq ρ) :
    General.Stage78 W hμ hκ X p seq ρ × General.Mor78 W hμ hκ X p seq ρ :=
  (Classical.choose (hsucc s),
    .arr s _ (Classical.choose (Classical.choose_spec (hsucc s))))

open Classical in
/-- The limit operator of the engine: a chosen union ("At limits use the working scheme's unions"). -/
noncomputable def General.lop78 (s0 : General.Stage78 W hμ hκ X p seq ρ)
    (hlim : ∀ k : (Order.succ ρ).ord.ToType, Order.IsSuccLimit k →
      ∀ C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k},
        ∃ u, ∃ g : ∀ a, General.StageArr78 (C.st a) u, General.IsUnion78 C u g)
    (k : (Order.succ ρ).ord.ToType) (cf : Set.Iio k → General.Stage78 W hμ hκ X p seq ρ)
    (mf : Set.Iio k → Set.Iio k → General.Mor78 W hμ hκ X p seq ρ) :
    General.Stage78 W hμ hκ X p seq ρ × (Set.Iio k → General.Mor78 W hμ hκ X p seq ρ) :=
  if h : Order.IsSuccLimit k ∧ (∀ i j, i ≤ j → (mf i j).Arr (cf i) (cf j)) ∧
      (∀ i j l, i ≤ j → j ≤ l → mf i l = General.Mor78.comp (mf i j) (mf j l)) then
    (Classical.choose (hlim k h.1 (General.chainOf78 cf mf h.2.1 h.2.2)),
      fun j => .arr (cf j) _
        (Classical.choose (Classical.choose_spec (hlim k h.1 (General.chainOf78 cf mf h.2.1 h.2.2)))
          ⟨j.1, j.2⟩))
  else (s0, fun _ => .junk)

theorem General.lop78_spec (s0 : General.Stage78 W hμ hκ X p seq ρ)
    (hlim : ∀ k : (Order.succ ρ).ord.ToType, Order.IsSuccLimit k →
      ∀ C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k},
        ∃ u, ∃ g : ∀ a, General.StageArr78 (C.st a) u, General.IsUnion78 C u g)
    {k : (Order.succ ρ).ord.ToType} (hk : Order.IsSuccLimit k)
    (cf : Set.Iio k → General.Stage78 W hμ hκ X p seq ρ)
    (mf : Set.Iio k → Set.Iio k → General.Mor78 W hμ hκ X p seq ρ)
    (hA : ∀ i j, i ≤ j → (mf i j).Arr (cf i) (cf j))
    (hC : ∀ i j l, i ≤ j → j ≤ l → mf i l = General.Mor78.comp (mf i j) (mf j l)) :
    ∃ u, ∃ g : ∀ a, General.StageArr78 ((General.chainOf78 cf mf hA hC).st a) u,
      General.IsUnion78 (General.chainOf78 cf mf hA hC) u g ∧
      General.lop78 s0 hlim k cf mf = (u, fun j => .arr (cf j) u (g ⟨j.1, j.2⟩)) := by
  unfold General.lop78
  split_ifs with h
  · exact ⟨_, _, Classical.choose_spec (Classical.choose_spec
      (hlim k h.1 (General.chainOf78 cf mf h.2.1 h.2.2))), rfl⟩
  · exact absurd ⟨hk, hA, hC⟩ h

theorem General.Mor78.succ_transport
    (Succ : ∀ s t : General.Stage78 W hμ hκ X p seq ρ, General.StageArr78 s t → Prop)
    {s t t' : General.Stage78 W hμ hκ X p seq ρ} (f : General.StageArr78 s t)
    (x : General.Mor78 W hμ hκ X p seq ρ) (hx : x.Arr s t') (ht : t' = t) (hxe : x = .arr s t f)
    (h : Succ s t f) : Succ s t' (x.eval hx) := by
  subst ht; subst hxe; exact h

theorem General.Mor78.union_transport {k : (Order.succ ρ).ord.ToType}
    (C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k}) (u : General.Stage78 W hμ hκ X p seq ρ)
    (g : ∀ a, General.StageArr78 (C.st a) u) (hU : General.IsUnion78 C u g)
    (t : General.Stage78 W hμ hκ X p seq ρ) (x : {a // a < k} → General.Mor78 W hμ hκ X p seq ρ)
    (hx : ∀ a, (x a).Arr (C.st a) t) (ht : t = u) (hxa : ∀ a, x a = .arr (C.st a) u (g a)) :
    General.IsUnion78 C t (fun a => (x a).eval (hx a)) := by
  subst ht
  have : (fun a => (x a).eval (hx a)) = g :=
    funext fun a => General.Mor78.eval_congr (hxa a) (hx a) ⟨rfl, rfl⟩
  rw [this]; exact hU

/-- **The engine.** A seed stage, a successor operator and unions at limit stages give a matrix whose
every successor step is an instance of the operator. -/
theorem infra_78s_eb_engine (hρ : ℵ₀ ≤ ρ) (s0 : General.Stage78 W hμ hκ X p seq ρ)
    (Succ : ∀ s t : General.Stage78 W hμ hκ X p seq ρ, General.StageArr78 s t → Prop)
    (hsucc : ∀ s, ∃ t, ∃ f : General.StageArr78 s t, Succ s t f)
    (hlim : ∀ k : (Order.succ ρ).ord.ToType, Order.IsSuccLimit k →
      ∀ C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k},
        ∃ u, ∃ g : ∀ a, General.StageArr78 (C.st a) u, General.IsUnion78 C u g) :
    ∃ M : General.Matrix78 W hμ hκ X p seq ρ,
      (∀ (i k : (Order.succ ρ).ord.ToType) (hk : i ⋖ k), Succ (M.stage i) (M.stage k) (M.arr i k hk.le)) ∧
      ∀ i : (Order.succ ρ).ord.ToType, ∃ k, i ⋖ k := by
  classical
  have hE := infra_78_coherent_chain_engine s0 General.Mor78.idm General.Mor78.comp
    (General.sop78 Succ hsucc) (General.lop78 s0 hlim)
    (fun s t x => General.Mor78.Arr s t x) (fun s => rfl)
    (fun hf hg => General.Mor78.arr_comp hf hg)
    General.Mor78.comp_idm General.Mor78.comp_assoc' (fun β s => ⟨rfl, rfl⟩)
    (by
      intro k hmin hs cf mf hA hI hC
      have hk : Order.IsSuccLimit k := ⟨hmin, fun b hb => hs ⟨b, hb⟩⟩
      obtain ⟨u, g, hU, hl⟩ := General.lop78_spec s0 hlim hk cf mf hA hC
      rw [hl]
      refine ⟨fun j => ⟨rfl, rfl⟩, fun i j hij => ?_⟩
      show General.Mor78.comp (mf i j) (.arr (cf j) u (g ⟨j.1, j.2⟩)) = .arr (cf i) u (g ⟨i.1, i.2⟩)
      refine (General.Mor78.comp_arr (t := cf j) (g ⟨j.1, j.2⟩) (hA i j hij)).trans ?_
      congr 1
      exact General.StageArr78.ext' (hU.1 ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ hij) (hU.2.1 ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ hij))
  obtain ⟨law1, law2, law3⟩ := hE
  set c := infra_78_engineObj s0 General.Mor78.idm General.Mor78.comp
    (General.sop78 Succ hsucc) (General.lop78 s0 hlim) with hc
  set m := infra_78_engineMap s0 General.Mor78.idm General.Mor78.comp
    (General.sop78 Succ hsucc) (General.lop78 s0 hlim) with hm
  have F2 : ∀ i k (hk : i ⋖ k), Succ (c i) (c k) ((m i k).eval (law1 i k hk.le)) := by
    intro i k hk
    obtain ⟨hck, hmk⟩ := infra_78_engine_succ_eq s0 General.Mor78.idm General.Mor78.comp
      (General.sop78 Succ hsucc) (General.lop78 s0 hlim) hk
    refine General.Mor78.succ_transport Succ _ _ _ hck ?_
      (Classical.choose_spec (Classical.choose_spec (hsucc (c i))))
    refine (hmk i).trans ?_
    simp only [hk.lt, ↓reduceIte]
    show General.Mor78.comp (m i i) _ = _
    rw [law2]; rfl
  have F3 : ∀ i (hi : Order.IsSuccLimit i), General.IsUnion78
      (General.chainOf78 (k := i) (fun j => c j.1) (fun a b => m a.1 b.1)
        (fun a b h => law1 a.1 b.1 h) (fun a b l h1 h2 => law3 a.1 b.1 l.1 h1 h2))
      (c i) (fun a => (m a.1 i).eval (law1 a.1 i a.2.le)) := by
    intro i hi
    obtain ⟨hci, hmi⟩ := infra_78_engine_lim_eq s0 General.Mor78.idm General.Mor78.comp
      (General.sop78 Succ hsucc) (General.lop78 s0 hlim) hi.not_isMin
      (fun ⟨β, hβ⟩ => hi.isSuccPrelimit β hβ)
    obtain ⟨u, g, hU, hl⟩ := General.lop78_spec s0 hlim hi (fun j => c j.1) (fun a b => m a.1 b.1)
      (fun a b h => law1 a.1 b.1 h) (fun a b l h1 h2 => law3 a.1 b.1 l.1 h1 h2)
    refine General.Mor78.union_transport _ u g hU (c i) (fun a => m a.1 i)
      (fun a => law1 a.1 i a.2.le) ?_ ?_
    · exact hci.trans (congrArg Prod.fst hl)
    · intro a
      refine (hmi a.1).trans ?_
      simp only [a.2, ↓reduceDIte]
      show (General.lop78 s0 hlim i (fun j => c j.1) (fun a b => m a.1 b.1)).2 ⟨a.1, a.2⟩ = _
      rw [hl]; rfl
  refine ⟨{
    Xs := fun i => (c i).Xo
    Ys := fun i => (c i).Yo
    stX := fun i k h => ((m i k).eval (law1 i k h)).fX
    stY := fun i k h => ((m i k).eval (law1 i k h)).fY
    stX_arrow := fun i k h => ((m i k).eval (law1 i k h)).hfX
    stY_arrow := fun i k h => ((m i k).eval (law1 i k h)).hfY
    stX_id := fun i => congrArg General.StageArr78.fX
      (General.Mor78.eval_congr (law2 i) (law1 i i le_rfl) (rfl : (c i) = (c i)))
    stY_id := fun i => congrArg General.StageArr78.fY
      (General.Mor78.eval_congr (law2 i) (law1 i i le_rfl) (rfl : (c i) = (c i)))
    stX_comp := fun i k l h1 h2 => (congrArg General.StageArr78.fX
      ((General.Mor78.eval_congr (law3 i k l h1 h2) _
        (General.Mor78.arr_comp (law1 i k h1) (law1 k l h2))).trans
        (General.Mor78.eval_comp (law1 i k h1) (law1 k l h2) _))).symm
    stY_comp := fun i k l h1 h2 => (congrArg General.StageArr78.fY
      ((General.Mor78.eval_congr (law3 i k l h1 h2) _
        (General.Mor78.arr_comp (law1 i k h1) (law1 k l h2))).trans
        (General.Mor78.eval_comp (law1 i k h1) (law1 k l h2) _))).symm
    j := fun i => (c i).j
    j_arrow := fun i => (c i).j_arrow
    j_sq := fun i k h => ((m i k).eval (law1 i k h)).sq
    ι := fun i => (c i).ι
    ι_arrow := fun i => (c i).ι_arrow
    ι_comp := fun i k h => ((m i k).eval (law1 i k h)).ι_comp
    b := fun i => (c i).b
    b_comp := fun i k h => ((m i k).eval (law1 i k h)).b_comp
    R := fun i => (c i).R
    Sb := fun i => (c i).Sb
    R_card := fun i => (c i).R_card
    S_card := fun i => (c i).S_card
    R_mono := fun i k h => ((m i k).eval (law1 i k h)).R_mono
    S_mono := fun i k h => ((m i k).eval (law1 i k h)).S_mono
    R_sub_S := fun i => (c i).R_sub_S
    anchors := fun i => (c i).anchors
    b_mem := fun i => (c i).b_mem
    contX := fun i hi x => by
      obtain ⟨a, y, hy⟩ := (F3 i hi).2.2.1 x
      exact ⟨a.1, a.2, y, hy⟩
    contY := fun i hi x => by
      obtain ⟨a, y, hy⟩ := (F3 i hi).2.2.2.1 x
      exact ⟨a.1, a.2, y, hy⟩
    R_cont := fun i hi x hx => by
      obtain ⟨a, y, hyR, hy⟩ := (F3 i hi).2.2.2.2.1 x hx
      exact ⟨a.1, a.2, y, hyR, hy⟩
    S_cont := fun i hi x hx => by
      obtain ⟨a, y, hyR, hy⟩ := (F3 i hi).2.2.2.2.2 x hx
      exact ⟨a.1, a.2, y, hyR, hy⟩
    mark_type := fun i => (c i).mark_type
    inv5 := fun i => (c i).inv5 }, fun i k hk => F2 i k hk, General.infra_78s_eb_covBy hρ⟩

/-! ### Successor clauses (stage form; used by `infra_78s_eb_succ` and its pieces) -/

/-- Successor bookkeeping, pairs, for one step `s → t` (stage form of `Matrix78.BkSucc1`). -/
def General.BkS1_78 (s t : General.Stage78 W hμ hκ X p seq ρ) (f : General.StageArr78 s t) : Prop :=
  ∀ (A0 : Set (Occurrence K S (W.asSystem hκ s.Xo))) (B0 : Set (Occurrence K S (W.asSystem hκ s.Yo))),
    A0 ⊆ s.R → B0 ⊆ s.Sb → #A0 ≤ μ → #B0 ≤ μ →
    ∃ (A V : W.Object μ hμ)
      (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ t.Xo))
      (fv : SystemArrow K S (W.asSystem hμ V) (W.asSystem hκ t.Yo))
      (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ V)),
      W.permitted (X := A) (Y := t.Xo) fa ∧ W.permitted (X := V) (Y := t.Yo) fv ∧
      W.permitted (X := A) (Y := V) incl ∧
      SystemArrow.comp incl fv = SystemArrow.comp fa t.j ∧
      f.fX.mapOcc '' A0 ⊆ Set.range fa.mapOcc ∧ f.fY.mapOcc '' B0 ⊆ Set.range fv.mapOcc ∧
      Set.range fa.mapOcc ⊆ t.R ∧ Set.range fv.mapOcc ⊆ t.Sb

/-- Successor bookkeeping, copies, for one step `s → t` (stage form of `Matrix78.BkSucc2`). -/
def General.BkS2_78 (s t : General.Stage78 W hμ hκ X p seq ρ) (f : General.StageArr78 s t) : Prop :=
  ∀ {J : Type u} (d : J → Occurrence K S (W.asSystem hκ s.Yo)), #J ≤ μ → (∀ a, d a ∈ s.Sb) →
    ∃ (κI : Type u) (fam : κI → J → Occurrence K S (W.asSystem hκ t.Xo)),
      μ ≤ #κI ∧ #(κI × J) < κ ∧ (∀ l a, fam l a ∈ t.R) ∧
      ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ t.Xo)), #ι < μ →
        #{l : κI // ¬ W.DiagramEq (X := t.Yo) (Y := t.Xo)
          (typeJoint (p := asTuple t.j t.j_arrow (f.fY.mapOcc ∘ d)) Z)
          (seqJoint (fam l) Z)} ≤ #ι + ℵ₀

/-- The successor dichotomy for one step `s → t` (stage form of `Matrix78.Dich`). -/
def General.DichS78 (s t : General.Stage78 W hμ hκ X p seq ρ) (f : General.StageArr78 s t) : Prop :=
  (∃ (J : Type u) (d : J → Occurrence K S (W.asSystem hκ s.Yo)), #J ≤ μ ∧ (∀ a, d a ∈ s.Sb) ∧
      ¬ IsRelativelyIsolated (asTuple s.j s.j_arrow (seqJoint s.b d)) (Equiv.refl _)) →
    ∃ (J : Type u) (d : J → Occurrence K S (W.asSystem hκ s.Yo)), #J ≤ μ ∧ (∀ a, d a ∈ s.Sb) ∧
      ¬ IsRelativelyIsolated (asTuple s.j s.j_arrow (seqJoint s.b d)) (Equiv.refl _) ∧
      ¬ General.IsTiedFree f.fX
        ((asTuple t.j t.j_arrow (f.fY.mapOcc ∘ seqJoint s.b d)).restrict f.fX f.hfX)
        (asTuple t.j t.j_arrow (f.fY.mapOcc ∘ seqJoint s.b d)) (Equiv.refl _)

end
end AEC
end

/-! ### From infra_78s_en_levels -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the levels ρ and κ
- excerpt: aec.tex 2940-2942 "Choose a much larger eligible level κ and a cardinal ρ such that λ < ρ = ρ^λ, ρ^+ < κ. ... Such choices exist: first choose a sufficiently large power 2^ξ with ξ ≥ λ for ρ, and then choose an eligible κ above ρ^+ and all remaining bounds."
- note: piece of `infra_78s_engine`. Proved (Dec 8): ρ = 2^λ.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The levels.** In any unbounded class `T'` there is `κ` with `λ < ρ = ρ^λ`, `ρ⁺ < κ`. -/
theorem infra_78s_en_levels (T' : Set Cardinal.{u})
    (hT' : ∀ c : Cardinal.{u}, ∃ κ, c ≤ κ ∧ κ ∈ T') (μ : Cardinal.{u}) (hμ0 : ℵ₀ ≤ μ) :
    ∃ ρ κ : Cardinal.{u}, κ ∈ T' ∧ μ < ρ ∧ ρ ^ μ = ρ ∧ Order.succ ρ < κ := by
  -- "first choose a sufficiently large power 2^ξ with ξ ≥ λ for ρ": ξ = λ, ρ = 2^λ.
  -- "then choose an eligible κ above ρ^+".
  obtain ⟨κ, hle, hκ⟩ := hT' (Order.succ (Order.succ ((2 : Cardinal.{u}) ^ μ)))
  refine ⟨2 ^ μ, κ, hκ, Cardinal.cantor μ, ?_, ?_⟩
  · rw [← Cardinal.power_mul, Cardinal.mul_eq_self hμ0]
  · exact (Order.lt_succ_of_not_isMax (not_isMax _)).trans_le hle

end
end AEC
end

/-! ### From infra_78s_return -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: homogeneity return — A ≃ X carrying tp(b/A) to p
- excerpt: aec.tex 2999-3001 "Finally, I_p still determines the marginal on b: it did so at X_0,
  the matrix preserved its free lift, and the same approximation answers hold on restriction to
  A. Bounded diagram homogeneity gives an isomorphism A ≃ X carrying these anchors to themselves.
  Transport of approximation evaluations carries tp(b/A) to p."
- note: piece of `infra_78s_pair`; general-scheme counterpart of
  `infra_78_marginal_identify_level` (MarginalAnchor.lean). Proof: the anchors and their copies in
  A have one diagram (arrows preserve bounded diagrams), so `diagram_iso` gives φ : X ≅ A matching
  them; then the mark answers every query Z of size ≤ the anchors' test size as p (invariant (5)
  on the move of I_p along X → A → X_i, which agrees with X → X_i on I_p), and I_p determines p.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Homogeneity return.** -/
theorem infra_78s_return {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (κ ρ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible), μ ≤ κ →
        ∀ (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        #p.idx ≤ θ → p.ν = μ →
        ∀ (seq : ApproximationSequence p), General.Determines78 seq →
        ∀ (M : General.Matrix78 W hμ hκ X p seq ρ) i (A U : W.Object μ hμ)
          (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
          (hincl : W.permitted (X := A) (Y := U) incl)
          (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ (M.Xs i)))
          (hfa : W.permitted (X := A) (Y := M.Xs i) fa)
          (fu : SystemArrow K S (W.asSystem hμ U) (W.asSystem hκ (M.Ys i)))
          (hfu : W.permitted (X := U) (Y := M.Ys i) fu)
          (b : p.idx → Occurrence K S (W.asSystem hμ U)),
          SystemArrow.comp incl fu = SystemArrow.comp fa (M.j i) →
          (∀ a k, ∃ y, fa.mapOcc y = (M.ι i).mapOcc (seq.family a k)) →
          (∀ a, fu.mapOcc (b a) = M.b i a) →
          ∃ (φ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
            (hφ : W.IsStructIso (X := X) (Y := A) φ),
            SameGaloisType p (asTuple (SystemArrow.comp φ incl)
              (W.comp φ incl (W.structural_iso X A φ hφ) hincl) b) (Equiv.refl _) (Equiv.refl _) := by
  classical
  refine ⟨T5, ⟨subset_rfl, hT5.2.1, hT5.2.2⟩, ?_⟩
  intro μ hμT κ ρ hμ hκ hμκ X p θ hθ hθμ hpθ hpν seq hdet M i A U incl hincl fa hfa fu hfu b hsq
    hanch hb
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  -- the anchors `I_p` as one bounded list in `X`, and their copies in `A`
  let L : seq.κIndex × p.idx → Occurrence K S (W.asSystem hμ X) := fun ak => seq.family ak.1 ak.2
  have hLμ : #(seq.κIndex × p.idx) < μ := seq.concat_bounded
  have hLκ : #(seq.κIndex × p.idx) < κ := hLμ.trans_le hμκ
  choose y hy using fun ak : seq.κIndex × p.idx => hanch ak.1 ak.2
  have d1 := W.diagram_preserved X (M.Xs i) (M.ι i) (M.ι_arrow i) L hLμ hLκ
  have d2 := W.diagram_preserved A (M.Xs i) fa hfa y hLμ hLκ
  have hfy : (fun ak => (⟨(y ak).1, fa.onVertex (y ak).1 (y ak).2⟩ :
      Occurrence K S (W.asSystem hκ (M.Xs i)))) =
      fun ak => ⟨(L ak).1, (M.ι i).onVertex (L ak).1 (L ak).2⟩ := funext fun ak => hy ak
  rw [hfy] at d2
  have d3 := W.diagram_trans _ _ _ _ _ _ d1 (W.diagram_symm _ _ _ _ d2)
  -- "Bounded diagram homogeneity gives an isomorphism A ≃ X carrying these anchors to themselves."
  obtain ⟨φ, hφ, hφy⟩ := (W.diagram_iso X A L y hLμ).1 d3
  refine ⟨φ, hφ, ?_⟩
  let ψ := SystemArrow.comp φ fa
  have hψ : W.permitted (X := X) (Y := M.Xs i) ψ := W.comp φ fa (W.structural_iso X A φ hφ) hfa
  have hψι : ∀ a k, ψ.mapOcc (seq.family a k) = (M.ι i).mapOcc (seq.family a k) := by
    intro a k
    have h1 := hφy (a, k)
    have h2 := hy (a, k)
    show (⟨(seq.family a k).1, fa.onVertex _ (φ.onVertex _ (seq.family a k).2)⟩ :
      Occurrence K S (W.asSystem hκ (M.Xs i))) = _
    rw [← h2]
    simp only [L] at h1
    rw [h1]
    rfl
  -- "Transport of approximation evaluations carries tp(b/A) to p": I_p determines p.
  have key := hdet.2.2 (asTuple (SystemArrow.comp φ incl)
    (W.comp φ incl (W.structural_iso X A φ hφ) hincl) b) (Equiv.refl _) rfl ?_
  · exact key
  intro β Z hβ
  have hβμ : #β < μ := hβ.trans_lt hdet.1
  have hsum : #(p.idx ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hμ0 (hpθ.trans_lt hθμ) hβμ
  let Zk : β → Occurrence K S (W.asSystem hκ (M.Xs i)) := fun j => ψ.mapOcc (Z j)
  have hmove : General.infra_78_isMoveMixed (M.ι i) seq Zk Z := by
    intro k
    have h := W.diagram_preserved X (M.Xs i) ψ hψ (seqJoint (seq.family k) Z) hsum
      (hsum.trans_le hμκ)
    convert h using 1
    funext t
    cases t with
    | inl a => exact (hψι k a).symm
    | inr j => rfl
  have dA := M.inv5 i seq Zk Z hdet.2.1 hβ hβμ hmove
  have dB := W.diagram_preserved U (M.Ys i) fu hfu
    (typeJoint (p := asTuple (SystemArrow.comp φ incl)
      (W.comp φ incl (W.structural_iso X A φ hφ) hincl) b) Z) hsum (hsum.trans_le hμκ)
  have hsq' : ∀ v x, fu.onVertex v (incl.onVertex v x) = (M.j i).onVertex v (fa.onVertex v x) :=
    fun v x => congrArg (fun g : SystemArrow K S _ _ => g.onVertex v x) hsq
  have hpush : (fun t => (⟨(typeJoint (p := asTuple (SystemArrow.comp φ incl)
      (W.comp φ incl (W.structural_iso X A φ hφ) hincl) b) Z t).1,
      fu.onVertex _ (typeJoint (p := asTuple (SystemArrow.comp φ incl)
      (W.comp φ incl (W.structural_iso X A φ hφ) hincl) b) Z t).2⟩ :
        Occurrence K S (W.asSystem hκ (M.Ys i)))) =
      infra_612_anchored (Equiv.refl _) (M.j i) (M.b i) Zk := by
    funext t
    cases t with
    | inl a => exact hb a
    | inr j =>
      show (⟨(Z j).1, fu.onVertex _ (incl.onVertex _ (φ.onVertex _ (Z j).2))⟩ :
        Occurrence K S (W.asSystem hκ (M.Ys i))) = ⟨(Z j).1, (M.j i).onVertex _ (fa.onVertex _
          (φ.onVertex _ (Z j).2))⟩
      rw [hsq']
  rw [hpush] at dB
  have dC := W.diagram_trans _ _ _ _ _ _ dA (W.diagram_symm _ _ _ _ dB)
  have hal : ∀ xs : p.idx ⊕ β → Occurrence K S (W.asSystem hμ U),
      alignJoint (Equiv.refl p.idx).symm xs = xs := by
    intro xs
    funext t
    cases t <;> rfl
  erw [hal]
  exact dC

end
end AEC
end

/-! ### From infra_78s_sb_regular -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: regularity of θ⁺
- excerpt: aec.tex 2994 "Let c have length at most θ in U. Regularity of θ^+ puts (b, c) inside some U_α."
- note: piece of `infra_78s_sb_chain`: at most θ stages below θ⁺ are bounded by a stage. Proved (Dec 8): θ⁺ is regular (`Cardinal.isRegular_succ`), so the supremum of at most θ stages plus one is still a stage. Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

/-- **Regularity of θ⁺.** -/
theorem infra_78s_sb_regular {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {J : Type u}
    (f : J → (Order.succ θ).ord.ToType) (hJ : #J ≤ θ) : ∃ α, ∀ a, f a < α := by
  have hc : #J < (Order.succ θ).ord.cof := by
    rw [(Cardinal.isRegular_succ hθ).cof_ord]
    exact hJ.trans_lt (Order.lt_succ_of_not_isMax (not_isMax θ))
  have hs := Ordinal.iSup_add_one_lt_of_lt_cof hc (fun a => (Ordinal.ToType.toOrd (f a)).2)
  refine ⟨Ordinal.ToType.mk ⟨_, hs⟩, fun a => ?_⟩
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]
  show (Ordinal.ToType.toOrd (f a)).1 < ⨆ i, (Ordinal.ToType.toOrd (f i)).1 + 1
  exact (Order.lt_add_one_iff.2 le_rfl).trans_le
    (le_ciSup (f := fun i => (Ordinal.ToType.toOrd (f i)).1 + 1) (Ordinal.bddAbove_of_small (s := Set.range _)) a)

end
end AEC
end

/-! ### From infra_78s_sb_select -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: a bounded subsequence of the copies
- excerpt: aec.tex 2995 "For any fixed sufficient testing arity below λ, select a bounded subsequence longer than that arity's exception bound."
- note: piece of `infra_78s_sh_build`. Pure cardinal arithmetic: below a limit cardinal `λ`, a subset of size `(τ + |L| + ℵ₀)⁺ < λ` of a family of at least `λ` copies. Proved (Dec 8). REPAIR OF STUB DECOMPOSITION: the stub assumed only ℵ₀ ≤ λ, under which it fails at λ = ℵ₀ (no uncountable subset has fewer than ℵ₀ coordinates); it now assumes ℵ₀ < λ, which holds at its only use (ℵ₀ ≤ θ < λ).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open Cardinal

/-- **A bounded subsequence.** -/
theorem infra_78s_sb_select {μ τ : Cardinal.{u}} {L κI : Type u}
    (hlim : ∀ x, x < μ → Order.succ x < μ) (hμ0 : ℵ₀ < μ) (hτ : τ < μ) (hL : #L < μ)
    (hI : μ ≤ #κI) :
    ∃ s : Set κI, τ + ℵ₀ < #s ∧ #(s × L) < μ := by
  have hc : max (τ + ℵ₀) #L < μ := max_lt (add_lt_of_lt hμ0.le hτ hμ0) hL
  obtain ⟨s, hs⟩ := le_mk_iff_exists_set.mp ((hlim _ hc).le.trans hI)
  refine ⟨s, ?_, ?_⟩
  · rw [hs]
    exact (le_max_left _ _).trans_lt (Order.lt_succ_of_not_isMax (not_isMax _))
  · rw [mk_prod, lift_id, lift_id, hs]
    exact mul_lt_of_lt hμ0.le (hlim _ hc) hL

end
end AEC
end

/-! ### From infra_78s_sb_step -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: one step of the θ⁺-chain: a level-λ pair inside R_i, S_i holding the requested sets, with λ copies in its base of every bounded list from the requested top set
- excerpt: aec.tex 2988-2990 "At successor stage α + 1, take a tuple enumerating U_α. By the second closure requirement it has λ approximation copies in R_i. Include every coordinate of these copies in A_{α+1}, and include A_α, U_α in the next pair, using the first closure requirement. The requests have cardinality λ."
- note: piece of `infra_78s_sb_chain`. Planned proof: closure requirement 2 on the list enumerating `B0 × Θ` (`|Θ| = λ`; every bounded list from `B0`, repetitions allowed, is an injective sub-list of it), cut to λ copies; closure requirement 1 on `A0 ∪` (their coordinates) and `B0`. Interpretation (not a repair): the requested sets are arbitrary at-most-λ subsets of R_i, S_i (at a successor they are A_α ∪ I_p and U_α ∪ b; the chain also applies the step at limits, to the union of the earlier images, which the paper's "At proper limits take unions" then contains). Proved (Dec 8) along this plan, with `Θ = μ.out`; the bounded list `d` is the reindexing of the enumeration of `B0 × Θ` along the injection `a ↦ (d a, g a)`, and its copies are the restricted copies (`WorkingScheme.diagramEq_precomp`, as in `ApproximationSequence.subtuple_uniform`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- A level-`λ` pair `A ≤ V` inside a level-`κ` pair `X_i ≤ Y_i`, with images inside the
bookkeeping sets `R_i`, `S_i` ("level-λ subobjects inside R_i, S_i"). -/
structure General.SbPair78 (W : WorkingScheme K S) {μ κ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    {hκ : κ ∈ W.eligible} {Xi Yi : W.Object κ hκ}
    (j : SystemArrow K S (W.asSystem hκ Xi) (W.asSystem hκ Yi))
    (R : Set (Occurrence K S (W.asSystem hκ Xi))) (Sb : Set (Occurrence K S (W.asSystem hκ Yi))) where
  A : W.Object μ hμ
  V : W.Object μ hμ
  fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ Xi)
  fv : SystemArrow K S (W.asSystem hμ V) (W.asSystem hκ Yi)
  incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ V)
  hfa : W.permitted (X := A) (Y := Xi) fa
  hfv : W.permitted (X := V) (Y := Yi) fv
  hincl : W.permitted (X := A) (Y := V) incl
  sq : SystemArrow.comp incl fv = SystemArrow.comp fa j
  rA : Set.range fa.mapOcc ⊆ R
  rV : Set.range fv.mapOcc ⊆ Sb

/-- **One step of the θ⁺-chain.** -/
theorem infra_78s_sb_step {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} {X : W.Object μ hμ}
    {p : GaloisTypeRep K S W hμ X} (θ : Cardinal.{u}) (hθ : ℵ₀ ≤ θ) (hθμ : θ < μ)
    (seq : ApproximationSequence p) (M : General.Matrix78 W hμ hκ X p seq ρ)
    (i : (Order.succ ρ).ord.ToType) (h1 : M.Req1 i) (h2 : M.Req2 i)
    (A0 : Set (Occurrence K S (W.asSystem hκ (M.Xs i))))
    (B0 : Set (Occurrence K S (W.asSystem hκ (M.Ys i))))
    (hA : A0 ⊆ M.R i) (hB : B0 ⊆ M.Sb i) (hcA : #A0 ≤ μ) (hcB : #B0 ≤ μ) :
    ∃ P : General.SbPair78 W hμ (M.j i) (M.R i) (M.Sb i),
      A0 ⊆ Set.range P.fa.mapOcc ∧ B0 ⊆ Set.range P.fv.mapOcc ∧
      ∀ {J : Type u} (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ θ →
        (∀ a, d a ∈ B0) →
        ∃ (κI : Type u) (fam : κI → J → Occurrence K S (W.asSystem hκ (M.Xs i))),
          μ ≤ #κI ∧ (∀ k a, fam k a ∈ Set.range P.fa.mapOcc) ∧
          ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ (M.Xs i))), #ι < μ →
            #{k : κI // ¬ W.DiagramEq (X := M.Ys i) (Y := M.Xs i)
              (typeJoint (p := asTuple (M.j i) (M.j_arrow i) d) Z) (seqJoint (fam k) Z)} ≤
              #ι + ℵ₀ := by
  classical
  have hμ0 : ℵ₀ ≤ μ := hθ.trans hθμ.le
  let J0 := (↥B0) × (Quotient.out μ)
  have hJ0 : #J0 ≤ μ := by
    simp only [J0, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_out]
    exact (mul_le_mul' hcB le_rfl).trans (Cardinal.mul_eq_self hμ0).le
  let d0 : J0 → Occurrence K S (W.asSystem hκ (M.Ys i)) := fun x => x.1.1
  obtain ⟨κI0, fam0, hκ0, -, hfamR, hexc0⟩ := h2 d0 hJ0 (fun x => hB x.1.2)
  obtain ⟨κs, hκs⟩ := Cardinal.le_mk_iff_exists_set.1 hκ0
  let A0' := A0 ∪ Set.range (fun x : κs × J0 => fam0 x.1.1 x.2)
  have hcA' : #A0' ≤ μ := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    refine (add_le_add hcA (Cardinal.mk_range_le.trans ?_)).trans (Cardinal.add_eq_self hμ0).le
    simp only [Cardinal.mk_prod, Cardinal.lift_id, hκs]
    exact (mul_le_mul' le_rfl hJ0).trans (Cardinal.mul_eq_self hμ0).le
  have hA' : A0' ⊆ M.R i :=
    Set.union_subset hA (Set.range_subset_iff.2 fun x => hfamR _ _)
  obtain ⟨A, V, fa, fv, incl, hfa, hfv, hincl, hsq, hA0, hB0, hrA, hrV⟩ :=
    h1 A0' B0 hA' hB hcA' hcB
  refine ⟨⟨A, V, fa, fv, incl, hfa, hfv, hincl, hsq, hrA, hrV⟩,
    fun x hx => hA0 (Or.inl hx), hB0, ?_⟩
  intro J d hJ hd
  have hJμ : #J ≤ #(Quotient.out μ) := by rw [Cardinal.mk_out]; exact hJ.trans hθμ.le
  obtain ⟨g⟩ := Cardinal.le_def _ _ |>.1 hJμ
  let e : J → J0 := fun a => (⟨d a, hd a⟩, g a)
  have he : Function.Injective e := fun a b h => g.injective (Prod.mk.inj h).2
  refine ⟨κs, fun k a => fam0 k.1 (e a), hκs.ge, fun k a => hA0 (Or.inr ⟨(k, e a), rfl⟩), ?_⟩
  intro ι Z hι
  refine le_trans ?_ (hexc0 Z hι)
  have himp : ∀ k : κI0,
      W.DiagramEq (X := M.Ys i) (Y := M.Xs i)
        (typeJoint (p := asTuple (M.j i) (M.j_arrow i) d0) Z) (seqJoint (fam0 k) Z) →
      W.DiagramEq (X := M.Ys i) (Y := M.Xs i)
        (typeJoint (p := asTuple (M.j i) (M.j_arrow i) d) Z)
        (seqJoint (fun a => fam0 k (e a)) Z) := by
    intro k hgood
    have hpre := WorkingScheme.diagramEq_precomp _ _ _ _ (jointReindex e)
      (jointReindex_injective e he) hgood
    have hL : (fun x => typeJoint (p := asTuple (M.j i) (M.j_arrow i) d0) Z (jointReindex e x)) =
        typeJoint (p := asTuple (M.j i) (M.j_arrow i) d) Z := by
      funext x; cases x <;> rfl
    have hR : (fun x => seqJoint (fam0 k) Z (jointReindex e x)) =
        seqJoint (fun a => fam0 k (e a)) Z := by
      funext x; cases x <;> rfl
    exact cast (congrArg₂ (fun a b => W.DiagramEq (X := M.Ys i) (Y := M.Xs i) a b) hL hR) hpre
  exact Cardinal.mk_le_of_injective (f := fun k => ⟨k.1.1, fun hgood => k.2 (himp _ hgood)⟩)
    (fun k l h => Subtype.ext (Subtype.ext (congrArg (fun x => x.1) h)))

end
end AEC
end

/-! ### From infra_78s_sb_union -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the union of the θ⁺-chain of level-λ pairs inside X_i ≤ Y_i
- excerpt: aec.tex 2991-2993 "At proper limits take unions; the upper bound clause into X_i, Y_i keeps them strong there. ... Both unions are level-λ objects, and the common upper bound clause gives A ≤ U."
- note: piece of `infra_78s_sh_build`. The chain is given by level-λ pairs `A_α ≤ U_α` with arrows into `X_i ≤ Y_i` whose images increase; the chain arrows are the factorizations through the images (coherence), the union is Definition 5.2(1) (aec.tex 2383 "If all members of the chain map by the inclusions into one object Z at an eligible level ν ≥ µ, then the inclusion of the union into Z is an arrow"). Proved (Dec 8): chain arrows by factorization through the images (`infra_79s_factorImage`, coherence), the union by Definition 5.2(1) twice, and `A ≤ U` by the union property of A into U (the common upper bound clause); not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Arrows into a common target cancel on the right. -/
theorem infra_78s_sb_cancel {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y Z : SystemObject K S} {g1 g2 : SystemArrow K S X Y}
    (f : SystemArrow K S Y Z) (h : g1.comp f = g2.comp f) : g1 = g2 :=
  SystemArrow.ext fun v => DFunLike.ext _ _ fun x =>
    (f.onVertex v).injective (DFunLike.congr_fun (congrArg (fun z => z.onVertex v) h) x)

/-- **One union.** A chain of level-`λ` objects with arrows into a level-`κ` object whose images
increase has a level-`λ` union, mapping into the target, covered by the members, with the union
property for every cocone compatible with the factorizations. -/
theorem infra_78s_sb_union_one {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} (hμκ : μ ≤ κ) {Z0 : W.Object κ hκ}
    {ι : Type u} [LinearOrder ι] [Nonempty ι] (hι : #ι ≤ μ)
    (A : ι → W.Object μ hμ)
    (f : ∀ α, SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hκ Z0))
    (hf : ∀ α, W.permitted (X := A α) (Y := Z0) (f α))
    (hm : ∀ α β, α ≤ β → Set.range (f α).mapOcc ⊆ Set.range (f β).mapOcc) :
    ∃ (A' : W.Object μ hμ) (inc : ∀ α, SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hμ A'))
      (f' : SystemArrow K S (W.asSystem hμ A') (W.asSystem hκ Z0)),
      (∀ α, W.permitted (X := A α) (Y := A') (inc α)) ∧ W.permitted (X := A') (Y := Z0) f' ∧
      (∀ α, (inc α).comp f' = f α) ∧
      (∀ v (x : ((W.asSystem hμ A').obj v).carrier), ∃ α y, (inc α).onVertex v y = x) ∧
      ∀ {ν : Cardinal.{u}} (hν : ν ∈ W.eligible) (Z : W.Object ν hν)
        (toZ : ∀ α, SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hν Z)),
        (∀ α, W.permitted (X := A α) (Y := Z) (toZ α)) →
        (∀ α β, α ≤ β → ∀ g : SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hμ (A β)),
          g.comp (f β) = f α → g.comp (toZ β) = toZ α) →
        μ ≤ ν →
        ∃ toU : SystemArrow K S (W.asSystem hμ A') (W.asSystem hν Z),
          W.permitted (X := A') (Y := Z) toU ∧ ∀ α, (inc α).comp toU = toZ α := by
  classical
  have hU := hW.1
  have hμ0 := W.eligible_infinite μ hμ
  have hr : ∀ α β, α ≤ β → ∀ x, ∃ y, (f α).mapOcc x = (f β).mapOcc y := fun α β h x => by
    obtain ⟨y, hy⟩ := hm α β h ⟨x, rfl⟩
    exact ⟨y, hy.symm⟩
  -- the chain arrows: factorizations through the images (coherence)
  choose le hle hlec using fun α β (h : α ≤ β) =>
    infra_79s_factorImage (f α) (f β) (hf α) (hf β) (hr α β h)
  have hid : ∀ α, le α α le_rfl = SystemArrow.refl _ := fun α =>
    infra_78s_sb_cancel (f α) (by rw [hlec]; rfl)
  have hcomp : ∀ α β γ (h1 : α ≤ β) (h2 : β ≤ γ),
      SystemArrow.comp (le α β h1) (le β γ h2) = le α γ (h1.trans h2) := fun α β γ h1 h2 =>
    infra_78s_sb_cancel (f γ) (by
      rw [hlec α γ]
      show (le α β h1).comp ((le β γ h2).comp (f γ)) = f α
      rw [hlec, hlec])
  have hcard : ∀ v, ∃ Aset : Set (Σ i, ((W.asSystem hμ (A i)).obj v).carrier),
      #Aset ≤ μ ∧ ∀ i (x : ((W.asSystem hμ (A i)).obj v).carrier), ∃ p, p ∈ Aset ∧
        ∃ (k : ι) (hik : i ≤ k) (hpk : p.1 ≤ k),
          (le i k hik).onVertex v x = (le p.1 k hpk).onVertex v p.2 := by
    intro v
    refine ⟨Set.univ, ?_, fun i x => ⟨⟨i, x⟩, trivial, i, le_rfl, le_rfl, rfl⟩⟩
    calc #(Set.univ : Set (Σ i, ((W.asSystem hμ (A i)).obj v).carrier))
        = #(Σ i, ((W.asSystem hμ (A i)).obj v).carrier) := Cardinal.mk_univ
      _ = Cardinal.sum (fun i => #((W.asSystem hμ (A i)).obj v).carrier) := Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : ι => μ) :=
          Cardinal.sum_le_sum _ _ fun i => (W.vertex_card hμ (A i) v).le
      _ = #ι * μ := by rw [Cardinal.sum_const']
      _ ≤ μ * μ := mul_le_mul_left hι μ
      _ = μ := Cardinal.mul_eq_self hμ0
  obtain ⟨A', inc, hinc, hincc, hcov, huniv⟩ := hU.union hμ ι A le hle hid hcomp hcard
  obtain ⟨f', hf', hf'c⟩ := huniv hκ Z0 f hf (fun α β h => hlec α β h) hμκ
  refine ⟨A', inc, f', hinc, hf', hf'c, hcov, ?_⟩
  intro ν hν Z toZ htoZ hcompat hμν
  exact huniv hν Z toZ htoZ (fun α β h => hcompat α β h (le α β h) (hlec α β h)) hμν

/-- **The union pair.** An increasing (by images) chain of level-`λ` pairs inside a level-`κ`
pair `X_i ≤ Y_i`, of length at most `λ`, has a level-`λ` union pair inside `X_i ≤ Y_i` whose
images are the unions of the images. -/
theorem infra_78s_sb_union {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} (hμκ : μ ≤ κ) {Xi Yi : W.Object κ hκ}
    (j : SystemArrow K S (W.asSystem hκ Xi) (W.asSystem hκ Yi))
    (hj : W.permitted (X := Xi) (Y := Yi) j)
    {ι : Type u} [LinearOrder ι] [Nonempty ι] (hι : #ι ≤ μ)
    (A U : ι → W.Object μ hμ)
    (fa : ∀ α, SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hκ Xi))
    (fu : ∀ α, SystemArrow K S (W.asSystem hμ (U α)) (W.asSystem hκ Yi))
    (incl : ∀ α, SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hμ (U α)))
    (hfa : ∀ α, W.permitted (X := A α) (Y := Xi) (fa α))
    (hfu : ∀ α, W.permitted (X := U α) (Y := Yi) (fu α))
    (hincl : ∀ α, W.permitted (X := A α) (Y := U α) (incl α))
    (hsq : ∀ α, SystemArrow.comp (incl α) (fu α) = SystemArrow.comp (fa α) j)
    (hmA : ∀ α β, α ≤ β → Set.range (fa α).mapOcc ⊆ Set.range (fa β).mapOcc)
    (hmU : ∀ α β, α ≤ β → Set.range (fu α).mapOcc ⊆ Set.range (fu β).mapOcc) :
    ∃ (A' U' : W.Object μ hμ)
      (incl' : SystemArrow K S (W.asSystem hμ A') (W.asSystem hμ U'))
      (fa' : SystemArrow K S (W.asSystem hμ A') (W.asSystem hκ Xi))
      (fu' : SystemArrow K S (W.asSystem hμ U') (W.asSystem hκ Yi)),
      W.permitted (X := A') (Y := U') incl' ∧ W.permitted (X := A') (Y := Xi) fa' ∧
      W.permitted (X := U') (Y := Yi) fu' ∧
      SystemArrow.comp incl' fu' = SystemArrow.comp fa' j ∧
      Set.range fa'.mapOcc = ⋃ α, Set.range (fa α).mapOcc ∧
      Set.range fu'.mapOcc = ⋃ α, Set.range (fu α).mapOcc := by
  classical
  obtain ⟨A', incA, fa', hincA, hfa', hfac, hcovA, hunivA⟩ :=
    infra_78s_sb_union_one hW hμκ hι A fa hfa hmA
  obtain ⟨U', incU, fu', hincU, hfu', hfuc, hcovU, -⟩ :=
    infra_78s_sb_union_one hW hμκ hι U fu hfu hmU
  -- "the common upper bound clause gives A ≤ U"
  obtain ⟨incl', hincl', hinclc⟩ := hunivA hμ U' (fun α => (incl α).comp (incU α))
    (fun α => W.comp _ _ (hincl α) (hincU α)) (fun α β h g hg => by
      apply infra_78s_sb_cancel fu'
      show g.comp ((incl β).comp ((incU β).comp fu')) = (incl α).comp ((incU α).comp fu')
      rw [hfuc, hfuc, hsq, hsq]
      show (g.comp (fa β)).comp j = _
      rw [hg]) le_rfl
  refine ⟨A', U', incl', fa', fu', hincl', hfa', hfu', ?_, ?_, ?_⟩
  · refine SystemArrow.ext fun v => DFunLike.ext _ _ fun x => ?_
    obtain ⟨α, y, rfl⟩ := hcovA v x
    have e1 := DFunLike.congr_fun (congrArg (fun z => z.onVertex v) (hinclc α)) y
    have e2 := DFunLike.congr_fun (congrArg (fun z => z.onVertex v) (hfuc α))
      ((incl α).onVertex v y)
    have e3 := DFunLike.congr_fun (congrArg (fun z => z.onVertex v) (hsq α)) y
    have e4 := DFunLike.congr_fun (congrArg (fun z => z.onVertex v) (hfac α)) y
    exact (congrArg (fu'.onVertex v) e1).trans (e2.trans (e3.trans (congrArg (j.onVertex v) e4).symm))
  · ext z
    constructor
    · rintro ⟨⟨v, x⟩, rfl⟩
      obtain ⟨α, y, rfl⟩ := hcovA v x
      exact Set.mem_iUnion.2 ⟨α, ⟨v, y⟩, by rw [← hfac α]; rfl⟩
    · intro hz
      obtain ⟨α, y, rfl⟩ := Set.mem_iUnion.1 hz
      exact ⟨(incA α).mapOcc y, by rw [← hfac α]; rfl⟩
  · ext z
    constructor
    · rintro ⟨⟨v, x⟩, rfl⟩
      obtain ⟨α, y, rfl⟩ := hcovU v x
      exact Set.mem_iUnion.2 ⟨α, ⟨v, y⟩, by rw [← hfuc α]; rfl⟩
    · intro hz
      obtain ⟨α, y, rfl⟩ := Set.mem_iUnion.1 hz
      exact ⟨(incU α).mapOcc y, by rw [← hfuc α]; rfl⟩

end
end AEC
end

/-! ### From infra_78s_st_fodor -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: one fixed list on a stationary set (stationarity of cf > λ stages, continuity of S_i, Fodor, ρ^λ = ρ)
- excerpt: aec.tex 2977-2981 "Suppose not, and choose a failing list d_i at every stage with cf(i) > λ. The set of these stages is stationary in the regular cardinal ρ^+. ... Because S_i is continuous and |d_i| ≤ λ < cf(i), there is j(i) < i with d_i ⊆ S_{j(i)}. Fodor's pressing-down argument [Fod56] makes j(i) constant on a stationary subset. ... There are at most ρ^λ = ρ possible lists in the resulting fixed S_j. Partitioning the stationary subset into these ρ possibilities retains a stationary piece"
- note: piece of `infra_78s_stage`; reuses the order-theoretic `infra_78_stationary_high_cof`, `infra_78_stationary_fixed_list` (MixedDescent.lean). Interpretation: a list is counted up to reindexing by its length, a cardinal ≤ λ (the paper's "at most ρ^λ possible lists"). Stub (Dec 8).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The stage cofinality is the cofinality of the initial segment below the stage. -/
theorem infra_78s_stageCof_eq {ρ : Cardinal.{u}} (i : (Order.succ ρ).ord.ToType) :
    General.stageCof78 i = Order.cof (Set.Iio i) := by
  show (Ordinal.ToType.toOrd i).1.cof = _
  let f : Set.Iio i → Set.Iio (Ordinal.ToType.toOrd i).1 := fun j =>
    ⟨(Ordinal.ToType.toOrd j.1).1, Ordinal.ToType.mk.symm.lt_iff_lt.2 j.2⟩
  have hf : StrictMono f := fun a b hab => by
    show (Ordinal.ToType.toOrd a.1).1 < (Ordinal.ToType.toOrd b.1).1
    exact Ordinal.ToType.mk.symm.lt_iff_lt.2 hab
  have hfs : Function.Surjective f := by
    intro α
    refine ⟨⟨infra_78_stg i α.1 α.2, infra_78_stg_lt i α.1 α.2⟩, ?_⟩
    apply Subtype.ext
    show (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).1 = α.1
    rw [OrderIso.symm_apply_apply]
  have e := (hf.orderIsoOfSurjective f hfs).trans Ordinal.ToType.mk
  rw [OrderIso.cof_congr e, Ordinal.cof_toType]

/-- **One fixed list on a stationary set.** If at every stage of cofinality `> λ` some list of
length `≤ λ` from `S_i` has property `P`, then for one stage `j` and one list `w` in `Y_j` (indexed
by a subset of `λ`), stationarily many stages `i ≥ j` have `P` for `w` moved to `Y_i`, up to
reindexing. -/
theorem infra_78s_st_fodor {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ κ ρ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible}
    {X : W.Object μ hμ} {p : GaloisTypeRep K S W hμ X} {seq : ApproximationSequence p}
    (M : General.Matrix78 W hμ hκ X p seq ρ) (hμ0 : ℵ₀ ≤ μ) (hμρ : μ < ρ) (hpow : ρ ^ μ = ρ)
    (P : ∀ i (J : Type u), (J → Occurrence K S (W.asSystem hκ (M.Ys i))) → Prop)
    (hP : ∀ i, μ < General.stageCof78 i →
      ∃ (J : Type u) (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ μ ∧
        (∀ a, d a ∈ M.Sb i) ∧ P i J d) :
    ∃ (j : (Order.succ ρ).ord.ToType) (T : Set μ.ord.ToType)
      (w : T → Occurrence K S (W.asSystem hκ (M.Ys j))),
      IsStationary {i | ∃ hji : j ≤ i, μ < General.stageCof78 i ∧
        ∃ (J : Type u) (e : J ≃ T), P i J ((M.stY j i hji).mapOcc ∘ w ∘ e)} := by
  classical
  have hρ : ℵ₀ ≤ ρ := hμ0.trans hμρ.le
  -- "Because S_i is continuous and |d_i| ≤ λ < cf(i), there is j(i) < i with d_i ⊆ S_{j(i)}."
  have hearly : ∀ i, μ < General.stageCof78 i →
      ∃ (m : (Order.succ ρ).ord.ToType) (_ : m < i) (T : Set μ.ord.ToType) (w : T → M.Sb m)
        (J : Type u) (e : J ≃ T), P i J ((M.stY m i (le_of_lt ‹m < i›)).mapOcc ∘
          (Subtype.val ∘ w) ∘ e) := by
    intro i hi
    obtain ⟨J, d, hJ, hd, hPd⟩ := hP i hi
    rw [infra_78s_stageCof_eq] at hi
    have hlim : Order.IsSuccLimit i := infra_78_highcof_limit hμ0 hi
    have H : ∀ a, ∃ k : Set.Iio i, ∃ y ∈ M.Sb k.1, (M.stY k.1 i (le_of_lt k.2)).mapOcc y = d a := by
      intro a
      obtain ⟨k, hk, y, hy, hyd⟩ := M.S_cont i hlim (d a) (hd a)
      exact ⟨⟨k, hk⟩, y, hy, hyd⟩
    choose g y hy hyd using H
    have hnc : ¬ IsCofinal (Set.range g) := fun hc =>
      (Order.cof_le hc).not_gt ((Cardinal.mk_range_le.trans hJ).trans_lt hi)
    rw [IsCofinal] at hnc
    push Not at hnc
    obtain ⟨m, hm⟩ := hnc
    have hgm : ∀ a, (g a).1 ≤ m.1 := fun a => le_of_lt (hm _ ⟨a, rfl⟩)
    obtain ⟨emb⟩ : Nonempty (J ↪ μ.ord.ToType) := by
      rw [← Cardinal.le_def, Cardinal.mk_ord_toType]; exact hJ
    let e : J ≃ Set.range emb := Equiv.ofInjective emb emb.injective
    let w : Set.range emb → M.Sb m.1 := fun t =>
      ⟨(M.stY (g (e.symm t)).1 m.1 (hgm _)).mapOcc (y (e.symm t)),
        M.S_mono _ _ (hgm _) ⟨_, hy _, rfl⟩⟩
    refine ⟨m.1, m.2, Set.range emb, w, J, e, ?_⟩
    have heq : (M.stY m.1 i (le_of_lt m.2)).mapOcc ∘ (Subtype.val ∘ w) ∘ e = d := by
      funext a
      simp only [Function.comp_apply, w, Equiv.symm_apply_apply]
      rw [← SystemArrow.mapOcc_comp, M.stY_comp, hyd, Equiv.symm_apply_apply]
    rw [heq]; exact hPd
  choose mf hmf Tf wf Jf ef hPf using hearly
  -- the normalized lists: a stage, an index set `T ⊆ λ`, entries in `S_m`
  let L : Type u := Σ m : (Order.succ ρ).ord.ToType, Σ T : Set μ.ord.ToType, (T → M.Sb m)
  let dd : (Order.succ ρ).ord.ToType → L := fun i =>
    if h : μ < General.stageCof78 i then ⟨mf i h, Tf i h, wf i h⟩
    else ⟨i, ∅, fun t => t.2.elim⟩
  let inS : (Order.succ ρ).ord.ToType → L → Prop := fun j x => x.1 = j
  -- "There are at most ρ^λ = ρ possible lists in the resulting fixed S_j."
  have hcount : ∀ j, #{x : L // inS j x} ≤ ρ := by
    intro j
    have h1 : #{x : L // inS j x} ≤ #(Σ T : Set μ.ord.ToType, (T → M.Sb j)) := by
      let F : {x : L // inS j x} → (Σ T : Set μ.ord.ToType, (T → M.Sb j)) := fun x =>
        match x with
        | ⟨⟨_, T, w⟩, rfl⟩ => ⟨T, w⟩
      refine Cardinal.mk_le_of_injective (f := F) ?_
      rintro ⟨⟨m, T, w⟩, hx⟩ ⟨⟨m', T', w'⟩, hx'⟩ hEq
      simp only [inS] at hx hx'
      subst hx hx'
      simp only [F, Sigma.mk.inj_iff] at hEq
      obtain ⟨rfl, h2⟩ := hEq
      cases eq_of_heq h2
      rfl
    refine h1.trans ?_
    rw [Cardinal.mk_sigma]
    have hterm : ∀ T : Set μ.ord.ToType, #(T → M.Sb j) ≤ ρ := by
      intro T
      rw [← Cardinal.power_def]
      calc #(M.Sb j) ^ #T ≤ ρ ^ #T := Cardinal.power_le_power_right (M.S_card j)
        _ ≤ ρ ^ μ := Cardinal.power_le_power_left (aleph0_pos.trans_le hρ).ne'
            ((Cardinal.mk_set_le T).trans (Cardinal.mk_ord_toType μ).le)
        _ = ρ := hpow
    calc Cardinal.sum (fun T : Set μ.ord.ToType => #(T → M.Sb j))
        ≤ Cardinal.sum (fun _ : Set μ.ord.ToType => ρ) := Cardinal.sum_le_sum _ _ hterm
      _ = #(Set μ.ord.ToType) * ρ := by simp only [Cardinal.sum_const, Cardinal.lift_id]
      _ ≤ ρ * ρ := by
          refine mul_le_mul' ?_ le_rfl
          rw [Cardinal.mk_set, Cardinal.mk_ord_toType, ← hpow]
          exact Cardinal.power_le_power_right
            ((Cardinal.natCast_lt_aleph0 (n := 2)).le.trans hρ)
      _ = ρ := Cardinal.mul_eq_self hρ
  have hT : IsStationary {i : (Order.succ ρ).ord.ToType | μ < General.stageCof78 i} := by
    simp only [infra_78s_stageCof_eq]
    exact infra_78_stationary_high_cof ρ μ hμ0 hμρ
  have hd : ∀ i ∈ {i : (Order.succ ρ).ord.ToType | μ < General.stageCof78 i},
      ∃ j < i, inS j (dd i) := by
    intro i hi
    have hi' : μ < General.stageCof78 i := hi
    refine ⟨mf i hi', hmf i hi', ?_⟩
    simp [inS, dd, hi']
  -- Fodor, then the partition into `ρ` pieces
  obtain ⟨j, d₀, hd₀, hstat⟩ := infra_78_stationary_fixed_list ρ hρ inS hcount hT dd hd
  obtain ⟨m₀, T₀, w₀⟩ := d₀
  simp only [inS] at hd₀
  subst hd₀
  refine ⟨m₀, T₀, Subtype.val ∘ w₀, hstat.mono ?_⟩
  rintro i ⟨hi, hdi⟩
  simp only [Set.mem_ofPred_eq] at hi hdi ⊢
  have key : ∀ (m : (Order.succ ρ).ord.ToType) (hm : m < i) (T : Set μ.ord.ToType)
      (w : T → M.Sb m) (J : Type u) (e : J ≃ T),
      (⟨m, T, w⟩ : L) = ⟨m₀, T₀, w₀⟩ →
      P i J ((M.stY m i (le_of_lt hm)).mapOcc ∘ (Subtype.val ∘ w) ∘ e) →
      ∃ hji : m₀ ≤ i, μ < General.stageCof78 i ∧ ∃ (J : Type u) (e : J ≃ T₀),
        P i J ((M.stY m₀ i hji).mapOcc ∘ (Subtype.val ∘ w₀) ∘ e) := by
    intro m hm T w J e hE hPw
    simp only [L, Sigma.mk.inj_iff] at hE
    obtain ⟨rfl, hE2⟩ := hE
    simp only [heq_eq_eq, Sigma.mk.inj_iff] at hE2
    obtain ⟨rfl, hE3⟩ := hE2
    have := eq_of_heq hE3
    subst this
    exact ⟨le_of_lt hm, hi, J, e, hPw⟩
  have hdd : dd i = ⟨mf i hi, Tf i hi, wf i hi⟩ := by simp [dd, hi]
  have hdi' : (⟨mf i hi, Tf i hi, wf i hi⟩ : L) = ⟨m₀, T₀, w₀⟩ := hdd.symm.trans hdi
  exact key _ (hmf i hi) _ _ _ _ hdi' (hPf i hi)
end
end AEC
end

/-! ### From infra_78s_st_union -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the final union of the matrix ("In the final union, the tuple (b, d) has length at most λ < ρ^+")
- excerpt: aec.tex 2973-2983 "At limits use the working scheme's unions ... All these unions have size κ, since ρ^+ < κ. ... In the final union, the tuple (b, d) has length at most λ < ρ^+. Local character makes its type free from some X_j."
- note: piece of `infra_78s_stage`; general-scheme counterpart of `infra_78_limit_pair_gen` over the whole ρ⁺-chain (`infra_78_matrix_eventually_free`). Proved (Dec 8) with the working-scheme unions `general_54_directed_union` (Lemma 5.4) on both chains; `X_∞ → Y_∞` from the union property. Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The final union of the matrix.** The `ρ⁺`-chains `X_i`, `Y_i` have unions `X_∞ ≤ Y_∞` at
level `κ` (working-scheme unions, `ρ⁺ < κ`), with the squares commuting and `X_∞` covered by the
stages. -/
theorem infra_78s_st_union {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} (hρ : ℵ₀ ≤ ρ) (hρκ : Order.succ ρ < κ)
    {X : W.Object μ hμ} {p : GaloisTypeRep K S W hμ X} {seq : ApproximationSequence p}
    (M : General.Matrix78 W hμ hκ X p seq ρ) :
    ∃ (Xu Yu : W.Object κ hκ)
      (lX : ∀ i, SystemArrow K S (W.asSystem hκ (M.Xs i)) (W.asSystem hκ Xu))
      (lY : ∀ i, SystemArrow K S (W.asSystem hκ (M.Ys i)) (W.asSystem hκ Yu))
      (ju : SystemArrow K S (W.asSystem hκ Xu) (W.asSystem hκ Yu)),
      (∀ i, W.permitted (X := M.Xs i) (Y := Xu) (lX i)) ∧
      (∀ i, W.permitted (X := M.Ys i) (Y := Yu) (lY i)) ∧
      W.permitted (X := Xu) (Y := Yu) ju ∧
      (∀ i k (h : i ≤ k), SystemArrow.comp (M.stX i k h) (lX k) = lX i) ∧
      (∀ i k (h : i ≤ k), SystemArrow.comp (M.stY i k h) (lY k) = lY i) ∧
      (∀ i, SystemArrow.comp (M.j i) (lY i) = SystemArrow.comp (lX i) ju) ∧
      (∀ x : Occurrence K S (W.asSystem hκ Xu), ∃ i y, (lX i).mapOcc y = x) := by
  classical
  haveI : Nonempty (Order.succ ρ).ord.ToType := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]
    exact (Cardinal.aleph0_pos.trans_le (hρ.trans (Order.le_succ ρ))).ne'
  have hι : #(Order.succ ρ).ord.ToType < κ := by rw [Cardinal.mk_ord_toType]; exact hρκ
  have hκ0 : ℵ₀ ≤ κ := W.eligible_infinite κ hκ
  -- "All these unions have size κ, since ρ^+ < κ."
  have hcov : ∀ (Obj : (Order.succ ρ).ord.ToType → W.Object κ hκ)
      (le : ∀ i k : (Order.succ ρ).ord.ToType, i ≤ k →
        SystemArrow K S (W.asSystem hκ (Obj i)) (W.asSystem hκ (Obj k))) v,
      ∃ A : Set (Σ i, ((W.asSystem hκ (Obj i)).obj v).carrier), #A ≤ κ ∧
        ∀ i (x : ((W.asSystem hκ (Obj i)).obj v).carrier), ∃ p, p ∈ A ∧
          ∃ (k : (Order.succ ρ).ord.ToType) (hik : i ≤ k) (hpk : p.1 ≤ k),
            (le i k hik).onVertex v x = (le p.1 k hpk).onVertex v p.2 := by
    intro Obj le v
    refine ⟨Set.univ, ?_, fun i x => ⟨⟨i, x⟩, Set.mem_univ _, i, le_rfl, le_rfl, rfl⟩⟩
    rw [Cardinal.mk_univ, Cardinal.mk_sigma]
    have hc : ∀ i, #((W.asSystem hκ (Obj i)).obj v).carrier = κ := fun i =>
      W.vertex_card hκ (Obj i) v
    simp only [hc, Cardinal.sum_const, Cardinal.lift_id]
    exact Cardinal.mul_le_of_le hκ0 hι.le le_rfl
  obtain ⟨Xu, lX, hlX, hlXc, hcovX, univX⟩ := General.general_54_directed_union W hW hκ _ M.Xs M.stX
    M.stX_arrow M.stX_id M.stX_comp (hcov M.Xs M.stX)
  obtain ⟨Yu, lY, hlY, hlYc, -, -⟩ := General.general_54_directed_union W hW hκ _ M.Ys M.stY
    M.stY_arrow M.stY_id M.stY_comp (hcov M.Ys M.stY)
  obtain ⟨ju, hju, hjuc⟩ := univX hκ Yu (fun i => SystemArrow.comp (M.j i) (lY i))
    (fun i => W.comp _ _ (M.j_arrow i) (hlY i))
    (fun i k h => by
      rw [← SystemArrow.comp_assoc, M.j_sq, SystemArrow.comp_assoc, hlYc]) le_rfl
  refine ⟨Xu, Yu, lX, lY, ju, hlX, hlY, hju, hlXc, hlYc, fun i => (hjuc i).symm, ?_⟩
  rintro ⟨v, x⟩
  obtain ⟨i, y, hy⟩ := hcovX v x
  exact ⟨i, ⟨v, y⟩, by rw [SystemArrow.mapOcc_mk, hy]⟩

end
end AEC
end

/-! ### From infra_78s_eb_seed -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the seed stage X_0 ≤ Y_0 with bookkeeping sets R_0 = I_p (moved to X_0) and S_0 = R_0 ∪ b
- excerpt: aec.tex 2944-2956 "Extend X by a presentation arrow to a level-κ object X_0, and choose Y_0 ≥ X_0 containing a realization b of the free lift of p. ... we also keep increasing continuous sets R_i ⊆ X_i, S_i ⊆ Y_i, R_i ⊆ S_i, |R_i|, |S_i| ≤ ρ, with I_p ⊆ R_i and b ⊆ S_i."
- note: piece of `infra_78s_eb_matrix`; counterpart of the single-model seed stage of `infra_78_pairMatrix`. Proved (Dec 8): R_0 = the image of the coordinates of the approximation list (`|κIndex × p.idx| < λ < ρ`), S_0 = j_0[R_0] ∪ b. Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **The seed stage.** -/
theorem infra_78s_eb_seed {W : WorkingScheme K S} {μ κ ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : GaloisTypeRep K S W hμ X}
    (hμρ : μ < ρ) (hpρ : #p.idx ≤ ρ) (seq : ApproximationSequence p) (X0 Y0 : W.Object κ hκ)
    (ι0 : SystemArrow K S (W.asSystem hμ X) (W.asSystem hκ X0))
    (hι0 : W.permitted (X := X) (Y := X0) ι0)
    (j0 : SystemArrow K S (W.asSystem hκ X0) (W.asSystem hκ Y0))
    (hj0 : W.permitted (X := X0) (Y := Y0) j0)
    (b0 : p.idx → Occurrence K S (W.asSystem hκ Y0))
    (hg : SameGaloisType p ((asTuple j0 hj0 b0).restrict ι0 hι0) (Equiv.refl _) (Equiv.refl _))
    (hf : General.IsTiedFreeMixed ι0 p (asTuple j0 hj0 b0) (Equiv.refl _)) :
    Nonempty (General.Stage78 W hμ hκ X p seq ρ) := by
  have hρ : ℵ₀ ≤ ρ := (W.eligible_infinite μ hμ).trans hμρ.le
  let R0 : Set (Occurrence K S (W.asSystem hκ X0)) :=
    Set.range (fun x : seq.κIndex × p.idx => ι0.mapOcc (seq.family x.1 x.2))
  have hR0 : #R0 ≤ ρ := Cardinal.mk_range_le.trans (seq.concat_bounded.le.trans hμρ.le)
  exact ⟨{ Xo := X0, Yo := Y0, j := j0, j_arrow := hj0, ι := ι0, ι_arrow := hι0, b := b0
           R := R0, Sb := j0.mapOcc '' R0 ∪ Set.range b0
           R_card := hR0
           S_card := (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hρ
             (Cardinal.mk_image_le.trans hR0) (Cardinal.mk_range_le.trans hpρ))
           R_sub_S := Set.subset_union_left
           anchors := fun a k => ⟨(a, k), rfl⟩
           b_mem := fun a => Or.inr ⟨a, rfl⟩
           mark_type := hg
           inv5 := hf }⟩

end
end AEC
end

/-! ### From infra_78s_el_cocone -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the union pair at a limit stage — working-scheme unions of the chains X_a and Y_a (a below the limit) with compatible, jointly covering legs and the union arrow X_∞ → Y_∞
- excerpt: aec.tex 2973-2975 "At limits use the working scheme's unions ... All these unions have size κ, since ρ^+ < κ."
- note: piece of `infra_78s_eb_limit`; general-scheme counterpart of the single-model `infra_78_limit_pair` (LimitStep.lean). Proved (Dec 8): `general_54_directed_union` on the chains of the X_a and of the Y_a (identity law from idempotence of the injective self-steps), the union arrow by the universal property, as in `infra_78s_st_union`. Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {μ κ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : GaloisTypeRep K S W hμ X}
  {seq : ApproximationSequence p} {ρ : Cardinal.{u}}

/-- **The union pair at a limit stage.** -/
theorem infra_78s_el_cocone (hW : IsWorkingPackage W) (hρ : ℵ₀ ≤ ρ) (hρκ : Order.succ ρ < κ)
    {k : (Order.succ ρ).ord.ToType} (hk : Order.IsSuccLimit k)
    (C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k}) :
    ∃ (Xu Yu : W.Object κ hκ)
      (lX : ∀ a, SystemArrow K S (W.asSystem hκ (C.st a).Xo) (W.asSystem hκ Xu))
      (lY : ∀ a, SystemArrow K S (W.asSystem hκ (C.st a).Yo) (W.asSystem hκ Yu))
      (ju : SystemArrow K S (W.asSystem hκ Xu) (W.asSystem hκ Yu)),
      (∀ a, W.permitted (X := (C.st a).Xo) (Y := Xu) (lX a)) ∧
      (∀ a, W.permitted (X := (C.st a).Yo) (Y := Yu) (lY a)) ∧
      W.permitted (X := Xu) (Y := Yu) ju ∧
      (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fX (lX b) = lX a) ∧
      (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fY (lY b) = lY a) ∧
      (∀ a, SystemArrow.comp (C.st a).j (lY a) = SystemArrow.comp (lX a) ju) ∧
      (∀ x : Occurrence K S (W.asSystem hκ Xu), ∃ a y, (lX a).mapOcc y = x) ∧
      (∀ x : Occurrence K S (W.asSystem hκ Yu), ∃ a y, (lY a).mapOcc y = x) := by
  classical
  haveI : Nonempty {a // a < k} := by
    obtain ⟨a, ha⟩ := not_isMin_iff.1 hk.not_isMin
    exact ⟨⟨a, ha⟩⟩
  have hkc : #{a // a < k} ≤ ρ := by
    have h := Cardinal.mk_Iio_lt k (by rw [mk_ord_toType, Ordinal.type_toType])
    rw [mk_ord_toType] at h
    exact Order.lt_succ_iff.1 h
  have hι : #{a // a < k} < κ := hkc.trans_lt ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
  have hκ0 : ℵ₀ ≤ κ := W.eligible_infinite κ hκ
  -- the self-steps are idempotent injective arrows, hence identities
  have hidX : ∀ a, (C.arr a a le_rfl).fX = SystemArrow.refl _ := fun a => by
    apply SystemArrow.ext; intro v; ext x
    have h := DFunLike.congr_fun (congrArg (fun e => e.onVertex v) (C.compX a a a le_rfl le_rfl)) x
    have h' : ((C.arr a a le_rfl).fX.onVertex v) ((C.arr a a le_rfl).fX.onVertex v x) =
        ((C.arr a a le_rfl).fX.onVertex v) x := h
    exact ((C.arr a a le_rfl).fX.onVertex v).injective h'
  have hidY : ∀ a, (C.arr a a le_rfl).fY = SystemArrow.refl _ := fun a => by
    apply SystemArrow.ext; intro v; ext x
    have h := DFunLike.congr_fun (congrArg (fun e => e.onVertex v) (C.compY a a a le_rfl le_rfl)) x
    have h' : ((C.arr a a le_rfl).fY.onVertex v) ((C.arr a a le_rfl).fY.onVertex v x) =
        ((C.arr a a le_rfl).fY.onVertex v) x := h
    exact ((C.arr a a le_rfl).fY.onVertex v).injective h'
  -- "All these unions have size κ, since ρ^+ < κ."
  have hcov : ∀ (Obj : {a // a < k} → W.Object κ hκ)
      (le : ∀ i k : {a // a < k}, i ≤ k →
        SystemArrow K S (W.asSystem hκ (Obj i)) (W.asSystem hκ (Obj k))) v,
      ∃ A : Set (Σ i, ((W.asSystem hκ (Obj i)).obj v).carrier), #A ≤ κ ∧
        ∀ i (x : ((W.asSystem hκ (Obj i)).obj v).carrier), ∃ p, p ∈ A ∧
          ∃ (k : {a // a < k}) (hik : i ≤ k) (hpk : p.1 ≤ k),
            (le i k hik).onVertex v x = (le p.1 k hpk).onVertex v p.2 := by
    intro Obj le v
    refine ⟨Set.univ, ?_, fun i x => ⟨⟨i, x⟩, Set.mem_univ _, i, le_rfl, le_rfl, rfl⟩⟩
    rw [Cardinal.mk_univ, Cardinal.mk_sigma]
    have hc : ∀ i, #((W.asSystem hκ (Obj i)).obj v).carrier = κ := fun i =>
      W.vertex_card hκ (Obj i) v
    simp only [hc, Cardinal.sum_const, Cardinal.lift_id]
    exact Cardinal.mul_le_of_le hκ0 hι.le le_rfl
  obtain ⟨Xu, lX, hlX, hlXc, hcovX, univX⟩ := General.general_54_directed_union W hW hκ _
    (fun a => (C.st a).Xo) (fun a b h => (C.arr a b h).fX) (fun a b h => (C.arr a b h).hfX) hidX
    (fun a b c h1 h2 => C.compX a b c h1 h2) (hcov _ _)
  obtain ⟨Yu, lY, hlY, hlYc, hcovY, -⟩ := General.general_54_directed_union W hW hκ _
    (fun a => (C.st a).Yo) (fun a b h => (C.arr a b h).fY) (fun a b h => (C.arr a b h).hfY) hidY
    (fun a b c h1 h2 => C.compY a b c h1 h2) (hcov _ _)
  obtain ⟨ju, hju, hjuc⟩ := univX hκ Yu (fun a => SystemArrow.comp (C.st a).j (lY a))
    (fun a => W.comp _ _ (C.st a).j_arrow (hlY a))
    (fun a b h => by
      rw [← SystemArrow.comp_assoc, (C.arr a b h).sq, SystemArrow.comp_assoc, hlYc]) le_rfl
  refine ⟨Xu, Yu, lX, lY, ju, hlX, hlY, hju, hlXc, hlYc, fun a => (hjuc a).symm, ?_, ?_⟩
  · rintro ⟨v, x⟩
    obtain ⟨i, y, hy⟩ := hcovX v x
    exact ⟨i, ⟨v, y⟩, by rw [SystemArrow.mapOcc_mk, hy]⟩
  · rintro ⟨v, x⟩
    obtain ⟨i, y, hy⟩ := hcovY v x
    exact ⟨i, ⟨v, y⟩, by rw [SystemArrow.mapOcc_mk, hy]⟩

end
end AEC
end

/-! ### From infra_78s_sc_close -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the successor bookkeeping closure — enlarge the bookkeeping sets of a successor stage so that they serve all at-most-λ requests of the preceding stage (level-λ pairs and Lemma 6.9 copies), keeping the pair, the arrows and size ≤ ρ
- excerpt: aec.tex 2969 "At successor stages, process all at-most-λ lists in the current parameter sets. There are at most ρ^λ = ρ of them. Mixed Löwenheim--Skolem supplies the requested level-λ pairs. Lemma 6.9 supplies copies of each top list in the current base, at the test sizes below λ and with the displayed exception estimate. Their total number of coordinates is at most ρ."
- note: piece of `infra_78s_eb_succ`; general-scheme counterpart of the single-model RnextClosure / Bookkeeping (successor part). Enlarging the bookkeeping sets does not change the pair, so the dichotomy of the step is kept. Proved (Dec 8) from `infra_78s_scc_pair` and `infra_78s_scc_copy`; the list requests are served through one representative list per (subset of λ, values in S_i).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {μ κ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : GaloisTypeRep K S W hμ X}
  {seq : ApproximationSequence p} {ρ : Cardinal.{u}}

/-- **The successor bookkeeping closure.** -/
theorem infra_78s_sc_close (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.ContinuityTiedAt p hκ)) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (s : General.Stage78 W hμ hκ X p seq ρ),
          ∀ (t : General.Stage78 W hμ hκ X p seq ρ) (f : General.StageArr78 s t),
          ∃ t', ∃ f' : General.StageArr78 s t',
            General.BkS1_78 s t' f' ∧ General.BkS2_78 s t' f' ∧
              (General.DichS78 s t f → General.DichS78 s t' f') := by
  classical
  obtain ⟨Tc, hc, Hc⟩ := infra_78s_scc_copy W hW T5 hT5
  refine ⟨Tc, hc, ?_⟩
  intro μ κ ρ hμT hκT hμ hκ hμρ hpow hρκ X p θ hθ hθμ hp hν seq s t f
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hμκ : μ < κ := hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
  have hρ0 : ℵ₀ ≤ ρ := hμ0.trans hμρ.le
  have hμρ' : μ ≤ ρ := hμρ.le
  have hρne : ρ ≠ 0 := (Cardinal.aleph0_pos.trans_le hρ0).ne'
  have hUn : ∀ {α ι : Type u} (F : ι → Set α), #ι ≤ ρ → (∀ i, #(F i) ≤ ρ) → #(⋃ i, F i) ≤ ρ :=
    fun F h1 h2 => (Cardinal.mk_iUnion_le F).trans (Cardinal.mul_le_of_le hρ0 h1 (ciSup_le' h2))
  have hsub : ∀ {α : Type u} (A : Set α), #A ≤ ρ → #{B : Set A // #B ≤ μ} ≤ ρ := by
    intro α A hA
    refine (Cardinal.mk_bounded_set_le A μ).trans ?_
    exact (Cardinal.power_le_power_right (max_le hA hρ0)).trans hpow.le
  -- "There are at most ρ^λ = ρ of them": the requests of the preceding stage
  -- (1) "Mixed Löwenheim--Skolem supplies the requested level-λ pairs"
  let Pr := {A : Set s.R // #A ≤ μ} × {B : Set s.Sb // #B ≤ μ}
  have hPr : #Pr ≤ ρ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_le_of_le hρ0 (hsub _ s.R_card) (hsub _ s.S_card)
  have hP := fun ab : Pr => infra_78s_scc_pair hW hμ hκ hμκ.le t.j t.j_arrow
    (f.fX.mapOcc '' (Subtype.val '' ab.1.1)) (f.fY.mapOcc '' (Subtype.val '' ab.2.1))
    (Cardinal.mk_image_le.trans (Cardinal.mk_image_le.trans ab.1.2))
    (Cardinal.mk_image_le.trans (Cardinal.mk_image_le.trans ab.2.2))
  choose A V fa fv incl hfa hfv hincl hsq hcA hcB hrA hrB using hP
  -- (2) "Lemma 6.9 supplies copies of each top list in the current base": one representative
  -- list per subset of `λ` and values in `S_i`
  let Rp := Σ U : Set (Quotient.out μ), (U → s.Sb)
  have hRp : #Rp ≤ ρ := by
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_mk_mul_iSup _).trans (Cardinal.mul_le_of_le hρ0 ?_ (ciSup_le' fun U => ?_))
    · rw [Cardinal.mk_set, Cardinal.mk_out]
      exact (Cardinal.power_le_power_right
        ((Cardinal.natCast_lt_aleph0 (n := 2)).le.trans hρ0)).trans hpow.le
    · rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
      refine (Cardinal.power_le_power_right s.S_card).trans
        ((Cardinal.power_le_power_left hρne ?_).trans hpow.le)
      exact (Cardinal.mk_set_le U).trans (Cardinal.mk_out μ).le
  have hC := fun r : Rp => Hc μ κ hκT hμκ hμ0 hκ t.j t.j_arrow
    (fun u : r.1 => f.fY.mapOcc (r.2 u).1) ((Cardinal.mk_set_le r.1).trans (Cardinal.mk_out μ).le)
  choose κI fam hκI hfam using hC
  -- the enlarged bookkeeping sets; "Their total number of coordinates is at most ρ"
  let R' : Set (Occurrence K S (W.asSystem hκ t.Xo)) :=
    t.R ∪ (⋃ ab, Set.range (fa ab).mapOcc) ∪ (⋃ r, ⋃ l, Set.range (fam r l))
  let Sb' : Set (Occurrence K S (W.asSystem hκ t.Yo)) :=
    t.Sb ∪ (⋃ ab, Set.range (fv ab).mapOcc) ∪ t.j.mapOcc '' R'
  have hR' : #R' ≤ ρ := by
    refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hρ0
      ((Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hρ0 t.R_card
        (hUn _ hPr fun ab => (hrA ab).trans hμρ'))) (hUn _ hRp fun r => hUn _ ?_ fun l => ?_))
    · rw [hκI r]; exact hμρ'
    · exact Cardinal.mk_range_le.trans ((Cardinal.mk_set_le r.1).trans ((Cardinal.mk_out μ).le.trans hμρ'))
  have hS' : #Sb' ≤ ρ :=
    (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hρ0
      ((Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hρ0 t.S_card
        (hUn _ hPr fun ab => (hrB ab).trans hμρ'))) (Cardinal.mk_image_le.trans hR'))
  let t' : General.Stage78 W hμ hκ X p seq ρ :=
    { Xo := t.Xo, Yo := t.Yo, j := t.j, j_arrow := t.j_arrow, ι := t.ι, ι_arrow := t.ι_arrow,
      b := t.b, R := R', Sb := Sb', R_card := hR', S_card := hS',
      R_sub_S := fun x hx => Or.inr hx,
      anchors := fun a k => Or.inl (Or.inl (t.anchors a k)),
      b_mem := fun a => Or.inl (Or.inl (t.b_mem a)),
      mark_type := t.mark_type, inv5 := t.inv5 }
  let f' : General.StageArr78 s t' :=
    ⟨f.fX, f.fY, f.hfX, f.hfY, f.sq, f.ι_comp, f.b_comp,
      f.R_mono.trans fun x h => Or.inl (Or.inl h), f.S_mono.trans fun x h => Or.inl (Or.inl h)⟩
  refine ⟨t', f', ?_, ?_, fun h => h⟩
  · -- the pairs
    intro A0 B0 hA0 hB0 hA hB
    let ab : Pr := (⟨Subtype.val ⁻¹' A0,
        (Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective).trans hA⟩,
      ⟨Subtype.val ⁻¹' B0, (Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective).trans hB⟩)
    have hvA : Subtype.val '' (Subtype.val ⁻¹' A0 : Set s.R) = A0 := by
      rw [Subtype.image_preimage_coe]; exact Set.inter_eq_right.2 hA0
    have hvB : Subtype.val '' (Subtype.val ⁻¹' B0 : Set s.Sb) = B0 := by
      rw [Subtype.image_preimage_coe]; exact Set.inter_eq_right.2 hB0
    refine ⟨A ab, V ab, fa ab, fv ab, incl ab, hfa ab, hfv ab, hincl ab, hsq ab, ?_, ?_, ?_, ?_⟩
    · intro x hx; apply hcA ab
      change x ∈ f.fX.mapOcc '' (Subtype.val '' (Subtype.val ⁻¹' A0 : Set s.R))
      rw [hvA]; exact hx
    · intro x hx; apply hcB ab
      change x ∈ f.fY.mapOcc '' (Subtype.val '' (Subtype.val ⁻¹' B0 : Set s.Sb))
      rw [hvB]; exact hx
    · exact fun x hx => Or.inl (Or.inr (Set.mem_iUnion.2 ⟨ab, hx⟩))
    · exact fun x hx => Or.inl (Or.inr (Set.mem_iUnion.2 ⟨ab, hx⟩))
  · -- the copies, through the representative of the list
    intro J d hJ hdS
    have hJo : #J ≤ #(Quotient.out μ) := hJ.trans (Cardinal.mk_out μ).ge
    obtain ⟨emb⟩ := (Cardinal.le_def _ _).1 hJo
    let e : J ≃ Set.range emb := Equiv.ofInjective emb emb.injective
    let r : Rp := ⟨Set.range emb, fun u => ⟨d (e.symm u), hdS _⟩⟩
    refine ⟨κI r, fun l a => fam r l (e a), (hκI r).ge, ?_, fun l a => ?_, fun {ι} Z hι => ?_⟩
    · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hκI r]
      exact (Cardinal.mul_le_of_le hμ0 le_rfl hJ).trans_lt hμκ
    · exact Or.inr (Set.mem_iUnion.2 ⟨r, Set.mem_iUnion.2 ⟨l, ⟨e a, rfl⟩⟩⟩)
    · refine le_trans ?_ (hfam r Z hι)
      refine Cardinal.mk_le_of_injective (f := fun l => ⟨l.1, fun h => l.2 ?_⟩)
        (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
      refine (W.diagram_reindex _ _ (Equiv.sumCongr e (Equiv.refl ι)) _ _).2
        (infra_613s_diagramEq_of_eq h (fun x => ?_) (fun x => ?_))
      · rcases x with x | x <;> rfl
      · rcases x with x | x
        · show fam r l x = fam r l (e (e.symm x))
          rw [Equiv.apply_symm_apply]
        · rfl

end
end AEC
end

/-! ### From infra_78s_sb_chain -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the θ⁺-chain of level-λ pairs A_α ≤ U_α inside R_i, S_i, with copies of every bounded list from the chain inside the chain
- excerpt: aec.tex 2987-2995 "Construct increasing pairs A_α ≤ U_α (α < θ^+) of level-λ subobjects inside R_i, S_i. Keep I_p in every base and b in every top. At successor stage α + 1, take a tuple enumerating U_α. By the second closure requirement it has λ approximation copies in R_i. Include every coordinate of these copies in A_{α+1}, and include A_α, U_α in the next pair, using the first closure requirement. The requests have cardinality λ. ... Let c have length at most θ in U. Regularity of θ^+ puts (b, c) inside some U_α. The next base contains λ copies of its type over X_i, with the exception estimates above."
- note: piece of `infra_78s_sh_build`. The pairs are recorded with their arrows into X_i ≤ Y_i and increasing images (the union is taken in `infra_78s_sb_union`); the copies clause is stated for every list of length ≤ θ whose entries lie in the images of the chain ("Regularity of θ^+ puts (b, c) inside some U_α"). Interpretation (not a repair): lists with repeated entries are handled by enumerating `U_α × Θ` (`|Θ| = λ`), so that every bounded list is an injective sub-list of a requested one (the single-model repetition lists, `infra_78_bkRep`). Assembled (Dec 8) by well-founded recursion on θ⁺ from `infra_78s_sb_step` (one step, applied at every stage α to I_p ∪ the earlier base images and b ∪ the earlier top images) and `infra_78s_sb_regular` (regularity of θ⁺). Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The θ⁺-chain of pairs.** -/
theorem infra_78s_sb_chain {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} {X : W.Object μ hμ}
    {p : GaloisTypeRep K S W hμ X} (θ : Cardinal.{u}) (hθ : ℵ₀ ≤ θ) (hθμ : θ < μ)
    (hidx : #p.idx ≤ θ) (seq : ApproximationSequence p) (M : General.Matrix78 W hμ hκ X p seq ρ)
    (i : (Order.succ ρ).ord.ToType) (h1 : M.Req1 i) (h2 : M.Req2 i) :
    ∃ (A U : (Order.succ θ).ord.ToType → W.Object μ hμ)
      (fa : ∀ α, SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hκ (M.Xs i)))
      (fu : ∀ α, SystemArrow K S (W.asSystem hμ (U α)) (W.asSystem hκ (M.Ys i)))
      (incl : ∀ α, SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hμ (U α))),
      (∀ α, W.permitted (X := A α) (Y := M.Xs i) (fa α)) ∧
      (∀ α, W.permitted (X := U α) (Y := M.Ys i) (fu α)) ∧
      (∀ α, W.permitted (X := A α) (Y := U α) (incl α)) ∧
      (∀ α, SystemArrow.comp (incl α) (fu α) = SystemArrow.comp (fa α) (M.j i)) ∧
      (∀ α β, α ≤ β → Set.range (fa α).mapOcc ⊆ Set.range (fa β).mapOcc) ∧
      (∀ α β, α ≤ β → Set.range (fu α).mapOcc ⊆ Set.range (fu β).mapOcc) ∧
      (∀ α, Set.range (fu α).mapOcc ⊆ M.Sb i) ∧
      (∀ α a k, ∃ y, (fa α).mapOcc y = (M.ι i).mapOcc (seq.family a k)) ∧
      (∀ α a, ∃ y, (fu α).mapOcc y = M.b i a) ∧
      ∀ {J : Type u} (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ θ →
        (∀ a, ∃ α y, (fu α).mapOcc y = d a) →
        ∃ (κI : Type u) (fam : κI → J → Occurrence K S (W.asSystem hκ (M.Xs i))),
          μ ≤ #κI ∧ (∀ k a, ∃ α y, (fa α).mapOcc y = fam k a) ∧
          ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ (M.Xs i))), #ι < μ →
            #{k : κI // ¬ W.DiagramEq (X := M.Ys i) (Y := M.Xs i)
              (typeJoint (p := asTuple (M.j i) (M.j_arrow i) d) Z) (seqJoint (fam k) Z)} ≤
              #ι + ℵ₀ := by
  classical
  have hμ0 := W.eligible_infinite μ hμ
  have hcard : #(Order.succ θ).ord.ToType = Order.succ θ := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  have hιμ : #(Order.succ θ).ord.ToType ≤ μ := hcard.trans_le (Order.succ_le_of_lt hθμ)
  -- "Keep I_p in every base and b in every top."
  let anc : Set (Occurrence K S (W.asSystem hκ (M.Xs i))) :=
    Set.range (fun ka : seq.κIndex × p.idx => (M.ι i).mapOcc (seq.family ka.1 ka.2))
  let bset : Set (Occurrence K S (W.asSystem hκ (M.Ys i))) := Set.range (M.b i)
  have hanc : #anc ≤ μ := Cardinal.mk_range_le.trans seq.concat_bounded.le
  have hbset : #bset ≤ μ := Cardinal.mk_range_le.trans (hidx.trans hθμ.le)
  have hancR : anc ⊆ M.R i := by rintro _ ⟨ka, rfl⟩; exact M.anchors i ka.1 ka.2
  have hbS : bset ⊆ M.Sb i := by rintro _ ⟨a, rfl⟩; exact M.b_mem i a
  -- the requests at stage α: the earlier images
  let A0 : ∀ α : (Order.succ θ).ord.ToType,
      (∀ β, β < α → General.SbPair78 W hμ (M.j i) (M.R i) (M.Sb i)) →
        Set (Occurrence K S (W.asSystem hκ (M.Xs i))) := fun α IH =>
    anc ∪ ⋃ β : {β // β < α}, Set.range (IH β.1 β.2).fa.mapOcc
  let B0 : ∀ α : (Order.succ θ).ord.ToType,
      (∀ β, β < α → General.SbPair78 W hμ (M.j i) (M.R i) (M.Sb i)) →
        Set (Occurrence K S (W.asSystem hκ (M.Ys i))) := fun α IH =>
    bset ∪ ⋃ β : {β // β < α}, Set.range (IH β.1 β.2).fv.mapOcc
  have hA0 : ∀ α IH, A0 α IH ⊆ M.R i := fun α IH =>
    Set.union_subset hancR (Set.iUnion_subset fun β => (IH β.1 β.2).rA)
  have hB0 : ∀ α IH, B0 α IH ⊆ M.Sb i := fun α IH =>
    Set.union_subset hbS (Set.iUnion_subset fun β => (IH β.1 β.2).rV)
  have hcA0 : ∀ α IH, #(A0 α IH) ≤ μ := fun α IH => by
    refine (Cardinal.mk_union_le _ _).trans ((add_le_add hanc ?_).trans (add_eq_self hμ0).le)
    refine (Cardinal.mk_iUnion_le _).trans ((mul_le_mul' ((mk_subtype_le _).trans hιμ)
      (ciSup_le' fun β => Cardinal.mk_range_le.trans (General.cardOcc _))).trans
      (mul_eq_self hμ0).le)
  have hcB0 : ∀ α IH, #(B0 α IH) ≤ μ := fun α IH => by
    refine (Cardinal.mk_union_le _ _).trans ((add_le_add hbset ?_).trans (add_eq_self hμ0).le)
    refine (Cardinal.mk_iUnion_le _).trans ((mul_le_mul' ((mk_subtype_le _).trans hιμ)
      (ciSup_le' fun β => Cardinal.mk_range_le.trans (General.cardOcc _))).trans
      (mul_eq_self hμ0).le)
  -- "At successor stage α + 1 ... using the first closure requirement" (one step at every stage)
  have hstep := fun α IH => infra_78s_sb_step hW θ hθ hθμ seq M i h1 h2 (A0 α IH) (B0 α IH)
    (hA0 α IH) (hB0 α IH) (hcA0 α IH) (hcB0 α IH)
  choose F hF using hstep
  obtain ⟨st, hst⟩ : ∃ st : (Order.succ θ).ord.ToType →
      General.SbPair78 W hμ (M.j i) (M.R i) (M.Sb i), ∀ α, st α = F α (fun β _ => st β) :=
    ⟨fun α => (wellFounded_lt (α := (Order.succ θ).ord.ToType)).fix F α,
      fun α => WellFounded.fix_eq _ _ _⟩
  have spec : ∀ α, A0 α (fun β _ => st β) ⊆ Set.range (st α).fa.mapOcc ∧
      B0 α (fun β _ => st β) ⊆ Set.range (st α).fv.mapOcc ∧
      ∀ {J : Type u} (d : J → Occurrence K S (W.asSystem hκ (M.Ys i))), #J ≤ θ →
        (∀ a, d a ∈ B0 α (fun β _ => st β)) →
        ∃ (κI : Type u) (fam : κI → J → Occurrence K S (W.asSystem hκ (M.Xs i))),
          μ ≤ #κI ∧ (∀ k a, fam k a ∈ Set.range (st α).fa.mapOcc) ∧
          ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ (M.Xs i))), #ι < μ →
            #{k : κI // ¬ W.DiagramEq (X := M.Ys i) (Y := M.Xs i)
              (typeJoint (p := asTuple (M.j i) (M.j_arrow i) d) Z) (seqJoint (fam k) Z)} ≤
              #ι + ℵ₀ := fun α => by
    rw [hst α]
    exact hF α (fun β _ => st β)
  refine ⟨fun α => (st α).A, fun α => (st α).V, fun α => (st α).fa, fun α => (st α).fv,
    fun α => (st α).incl, fun α => (st α).hfa, fun α => (st α).hfv, fun α => (st α).hincl,
    fun α => (st α).sq, ?_, ?_, fun α => (st α).rV, ?_, ?_, ?_⟩
  · intro α β hαβ
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact subset_rfl
    · intro z hz
      exact (spec β).1 (Or.inr (Set.mem_iUnion.2 ⟨⟨α, hlt⟩, hz⟩))
  · intro α β hαβ
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact subset_rfl
    · intro z hz
      exact (spec β).2.1 (Or.inr (Set.mem_iUnion.2 ⟨⟨α, hlt⟩, hz⟩))
  · intro α a k
    exact (spec α).1 (Or.inl ⟨(a, k), rfl⟩)
  · intro α a
    exact (spec α).2.1 (Or.inl ⟨a, rfl⟩)
  · intro J d hJ hd
    choose αa ya hya using hd
    -- "Regularity of θ^+ puts (b, c) inside some U_α."
    obtain ⟨α, hα⟩ := infra_78s_sb_regular hθ αa hJ
    obtain ⟨κI, fam, hκI, hfam, hexc⟩ := (spec α).2.2 d hJ
      (fun a => Or.inr (Set.mem_iUnion.2 ⟨⟨αa a, hα a⟩, ya a, hya a⟩))
    exact ⟨κI, fam, hκI, fun k a => by
      obtain ⟨y, hy⟩ := hfam k a
      exact ⟨α, y, hy⟩, hexc⟩

end
end AEC
end

/-! ### From infra_78s_sh_build -/
section
/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the θ⁺-chain of level-λ pairs A_α ≤ U_α inside R_i, S_i and its union A ≤ U, with bounded copies of every (b, c) inside A
- excerpt: aec.tex 2987-2995 "Construct increasing pairs A_α ≤ U_α (α < θ^+) of level-λ subobjects inside R_i, S_i. Keep I_p in every base and b in every top. At successor stage α + 1, take a tuple enumerating U_α. By the second closure requirement it has λ approximation copies in R_i. Include every coordinate of these copies in A_{α+1}, and include A_α, U_α in the next pair, using the first closure requirement. The requests have cardinality λ. At proper limits take unions; the upper bound clause into X_i, Y_i keeps them strong there. ... Both unions are level-λ objects, and the common upper bound clause gives A ≤ U. Let c have length at most θ in U. Regularity of θ^+ puts (b, c) inside some U_α. The next base contains λ copies of its type over X_i, with the exception estimates above. For any fixed sufficient testing arity below λ, select a bounded subsequence longer than that arity's exception bound."
- note: piece of `infra_78s_shrink`; general-scheme counterpart of the single-model ThetaShrink.lean. Assembled (Dec 8) from `infra_78s_sb_chain` (the θ⁺-chain with copies of every bounded list from the chain), `infra_78s_sb_union` (the union pair, Definition 5.2(1)) and `infra_78s_sb_select` (the bounded subsequence). The levels λ are taken in `T5 ∩ Lim T5` (Convention 5.3 `EligibleSubclass.lim`), so that λ is a limit cardinal and the bounded subsequence (τ + θ + ℵ₀)⁺ stays below λ. Interpretation (not a repair).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The θ⁺-chain of pairs and its union.** -/
theorem infra_78s_sh_build {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (κ ρ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : GaloisTypeRep K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        #p.idx ≤ θ →
        ∀ (seq : ApproximationSequence p) (M : General.Matrix78 W hμ hκ X p seq ρ) i,
          μ < General.stageCof78 i → M.Req1 i → M.Req2 i →
          ∃ (A U : W.Object μ hμ)
            (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
            (hincl : W.permitted (X := A) (Y := U) incl)
            (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ (M.Xs i)))
            (hfa : W.permitted (X := A) (Y := M.Xs i) fa)
            (fu : SystemArrow K S (W.asSystem hμ U) (W.asSystem hκ (M.Ys i)))
            (hfu : W.permitted (X := U) (Y := M.Ys i) fu)
            (b : p.idx → Occurrence K S (W.asSystem hμ U)),
            SystemArrow.comp incl fu = SystemArrow.comp fa (M.j i) ∧
            (∀ a k, ∃ y, fa.mapOcc y = (M.ι i).mapOcc (seq.family a k)) ∧
            (∀ a, fu.mapOcc (b a) = M.b i a) ∧
            Set.range fu.mapOcc ⊆ M.Sb i ∧
            ∀ {J : Type u} (c : J → Occurrence K S (W.asSystem hμ U)), #J ≤ θ →
              ∀ τ, τ < μ → ∃ (κI : Type u) (fam : κI → p.idx ⊕ J → Occurrence K S (W.asSystem hμ A)),
                τ + ℵ₀ < #κI ∧ #(κI × (p.idx ⊕ J)) < μ ∧
                ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ (M.Xs i))), #ι ≤ τ →
                  #{k : κI // ¬ W.DiagramEq (X := M.Ys i) (Y := M.Xs i)
                    (typeJoint (p := asTuple (M.j i) (M.j_arrow i) (fu.mapOcc ∘ seqJoint b c)) Z)
                    (seqJoint (fa.mapOcc ∘ fam k) Z)} ≤ #ι + ℵ₀ := by
  classical
  have hT5' : EligibleSubclass T5 T5 := ⟨subset_rfl, hT5.2.1, hT5.2.2⟩
  refine ⟨T5 ∩ Lim T5, hT5'.lim, ?_⟩
  rintro μ ⟨-, hμL⟩ κ ρ hμ hκ hμρ hpow hρκ X p θ hθ hθμ hidx seq M i hcof h1 h2
  have hμ0 := W.eligible_infinite μ hμ
  -- λ is a limit cardinal (Convention 5.3: λ = sup (T ∩ λ))
  have hlim : ∀ x, x < μ → Order.succ x < μ := by
    intro x hx
    have hne : (T5 ∩ Set.Iio μ).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have h' := hμL.1
      rw [h, csSup_empty] at h'
      exact hμL.2.ne' (h'.symm.trans bot_eq_zero)
    obtain ⟨y, ⟨-, hyμ⟩, hxy⟩ := exists_lt_of_lt_csSup hne (by rw [hμL.1]; exact hx)
    exact (Order.succ_le_of_lt hxy).trans_lt hyμ
  have hμκ : μ ≤ κ :=
    (hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)).le
  -- "Construct increasing pairs A_α ≤ U_α (α < θ^+) of level-λ subobjects inside R_i, S_i"
  obtain ⟨A, U, fa, fu, incl, hfa, hfu, hincl, hsq, hmA, hmU, hUS, hanc, hb, hcop⟩ :=
    infra_78s_sb_chain hW θ hθ hθμ hidx seq M i h1 h2
  have hcard : #(Order.succ θ).ord.ToType = Order.succ θ := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  have hι : #(Order.succ θ).ord.ToType ≤ μ := hcard.trans_le (Order.succ_le_of_lt hθμ)
  have : Nonempty (Order.succ θ).ord.ToType := mk_ne_zero_iff.mp (by
    rw [hcard]; exact ne_of_gt ((zero_le (a := θ)).trans_lt (Order.lt_succ_of_not_isMax (not_isMax θ))))
  -- "Both unions are level-λ objects, and the common upper bound clause gives A ≤ U."
  obtain ⟨A', U', incl', fa', fu', hincl', hfa', hfu', hsq', hrA, hrU⟩ :=
    infra_78s_sb_union hW hμκ (M.j i) (M.j_arrow i) hι A U fa fu incl hfa hfu hincl hsq hmA hmU
  have memA : ∀ α y, ∃ z, fa'.mapOcc z = (fa α).mapOcc y := fun α y => by
    have : (fa α).mapOcc y ∈ Set.range fa'.mapOcc := hrA ▸ Set.mem_iUnion.2 ⟨α, y, rfl⟩
    exact this
  have memU : ∀ α y, ∃ z, fu'.mapOcc z = (fu α).mapOcc y := fun α y => by
    have : (fu α).mapOcc y ∈ Set.range fu'.mapOcc := hrU ▸ Set.mem_iUnion.2 ⟨α, y, rfl⟩
    exact this
  let α0 : (Order.succ θ).ord.ToType := Classical.arbitrary _
  -- "Keep I_p in every base and b in every top."
  have hbU : ∀ a, ∃ z, fu'.mapOcc z = M.b i a := by
    intro a
    obtain ⟨y, hy⟩ := hb α0 a
    obtain ⟨z, hz⟩ := memU α0 y
    exact ⟨z, hz.trans hy⟩
  choose bU hbU using hbU
  refine ⟨A', U', incl', hincl', fa', hfa', fu', hfu', bU, hsq', ?_, hbU, ?_, ?_⟩
  · intro a k
    obtain ⟨y, hy⟩ := hanc α0 a k
    obtain ⟨z, hz⟩ := memA α0 y
    exact ⟨z, hz.trans hy⟩
  · rw [hrU]
    exact Set.iUnion_subset hUS
  · intro J c hJ τ hτ
    -- "Let c have length at most θ in U. Regularity of θ^+ puts (b, c) inside some U_α."
    have hdJ : #(p.idx ⊕ J) ≤ θ := by
      rw [mk_sum, lift_id, lift_id]
      exact (add_le_add hidx hJ).trans (add_eq_self hθ).le
    have hdin : ∀ a, ∃ α y, (fu α).mapOcc y = (fu'.mapOcc ∘ seqJoint bU c) a := by
      intro a
      have : (fu'.mapOcc ∘ seqJoint bU c) a ∈ ⋃ α, Set.range (fu α).mapOcc :=
        hrU ▸ ⟨_, rfl⟩
      obtain ⟨α, y, hy⟩ := Set.mem_iUnion.1 this
      exact ⟨α, y, hy⟩
    -- "The next base contains λ copies of its type over X_i, with the exception estimates above."
    obtain ⟨κI, fam, hκI, hfamA, hexc⟩ := hcop (fu'.mapOcc ∘ seqJoint bU c) hdJ hdin
    -- "select a bounded subsequence longer than that arity's exception bound"
    obtain ⟨s, hs1, hs2⟩ := infra_78s_sb_select hlim (hθ.trans_lt hθμ) hτ (hdJ.trans_lt hθμ) hκI
    have hfamA' : ∀ k a, ∃ z, fa'.mapOcc z = fam k a := by
      intro k a
      obtain ⟨α, y, hy⟩ := hfamA k a
      obtain ⟨z, hz⟩ := memA α y
      exact ⟨z, hz.trans hy⟩
    choose g hg using hfamA'
    have hfun : ∀ k, (fa'.mapOcc ∘ fun a => g k a) = fam k := fun k => funext fun a => hg k a
    refine ⟨s, fun k a => g k.1 a, hs1, hs2, ?_⟩
    intro ι Z hιτ
    refine le_trans ?_ (hexc Z (hιτ.trans_lt hτ))
    refine Cardinal.mk_le_of_injective (f := fun k => ⟨k.1.1, by rw [← hfun k.1.1]; exact k.2⟩) ?_
    intro a b h
    have h' : a.1.1 = b.1.1 := Subtype.mk.inj h
    exact Subtype.ext (Subtype.ext h')

end
end AEC
end
