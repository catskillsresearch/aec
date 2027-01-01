module

public import AEC.Section11.Infra_11_7_Part1
public import AEC.Section11.Proposition116
public import AEC.Section11.GLPreScheme
public import AEC.Section5.SingleModelScheme
public import AEC.Section11.Lemma115Union
public import AEC.Section5.EligibleSubclass
public import AEC.Section11.ResultsSupport
public import AEC.Section4.ClosedLevels
public import AEC.Section10.ResultsSupport
public import AEC.Section11.TiledOrbitBound
public import AEC.Section11.GLShape

@[expose] public section
/-! ### From infra_11_7_reversal -/
section
/-!
- result: Proposition 11.7, eventual reversal at each fixed arity (Stage B6, second half)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:424-436
- excerpt: "For completeness, the contradiction uses two orbit names p, r with p → r and
  r ̸→ p. Repeatedly choose aligned small copies, each containing the previous one, and process
  their at most a^θ tuples in the large level. Whenever a tuple can still be sent to p, send it
  onward to r. From that point it cannot reach p. Coherence makes the successive small copies a
  chain of arrows. After θ⁺ rounds every θ-tuple of their union occurred at a proper round.
  Both unions exist by Lemma 11.5: the small union has total size a, and the large
  construction has total size µ. Alignment says that none of the tuples of the small union can
  reach p. Categoricity of that union at a says that its orbit p is realized, a contradiction.
  This proves eventual reversal at each fixed arity."

**Organisation** (the same as for Theorem 3.11, `AEC/Section3/RenamingKill.lean`).
- Categoricity makes every stage of a same-level chain a copy of one object, so a chain is a
  coherent family of self-arrows; it is continued through limits by the union of Lemma 11.5
  (`exists_systemChain_union`) followed by an arrow of the union back to the object
  (`selfMap_hasChainBases`).
- `exists_dead_systemMap`: the `a^θ ≤ µ` steps of one round, at the large level.
- `exists_small_dead_systemMap`: one round seen from the small object. It is placed in a large
  presentation over `H(β)`, its tuples are processed there, and `infra_11_7_aligned` gives an
  aligned small system around the image. Coherence (Lemma 11.5) makes the old small object a
  subobject of the new one, and the common profile transfers the large names.
- `exists_killed_system`: `θ⁺` rounds and their union at the small level.
- `infra_11_7_reversal`: the contradiction with the pigeonhole of
  `infra_11_7_common_profile`.
- `infra_11_7_reversal_le`, `infra_11_7_reversal_on`: the same bound for all lists of
  cardinality at most `σ` and for arrows between two objects of a level, which is the reversal
  input of the first route of Proposition 5.8.

**Differences from the wording of the text, none of them a change of hypotheses.**
- The text runs one large chain of `θ⁺ · a^θ` stages. Here, as in the formalization of
  Theorem 3.11, each round uses its own large chain of at most `a^θ` stages, starting from a
  presentation over `H(β)`; categoricity at `µ` makes every large stage a copy of that
  presentation, and the small chain of `θ⁺` rounds is a chain of self-arrows of one object of
  level `a`. The unions are those of Lemma 11.5 (`Lemma115Union`, used directly on pointed
  systems: the chains consist of self-arrows of one object, so no object codes are needed).
- "Orbit names" are the values of an arbitrary numbering (`SystemNaming.NumbersAt`); the
  final theorem uses `recordNaming`.

**Not covered here.** This file settles the reversal obligation of Proposition 11.7 only. The
first-route construction of diagrams from reversal and the orbit bound (Proposition 5.8),
saturation, naturality, exhaustion and chain unions over arbitrary linear orders remain
separate obligations of `infra_11_7_objects`.

**Hypotheses used.** Categoricity of `G_L` at the two levels `a < µ` produced by the
pigeonhole, Proposition 11.6 and Lemma 11.5 above their thresholds, and the cardinal facts
`θ⁺ ≤ a`, `a^θ ≤ µ` of the pigeonhole. No closure property of the class of categorical levels
is used, and neither profile recurrence nor reversal is assumed. Consequently the conclusion
holds at every sufficiently large level at which `G_L` is categorical, in particular on any
unbounded class of eligible levels as in the statement of Proposition 11.7.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
  {n : ℕ} {L : Set (Finset (Fin n))} {ι Name : Type u}

/-- **Reversal at a level, for one arity** (Proposition 5.8, first route,
`AEC/Section5/text.md:122`: "the relation of being sent to another list by an arrow is
reversible on lists of cardinality at most σ"): every self-arrow of an object of the level is
undone, on each `ι`-tuple, by a self-arrow. -/
def SystemReversalAt (D : MinimalTypeData K) (n : ℕ) (L : Set (Finset (Fin n))) (ι : Type u)
    (κ : Cardinal.{u}) : Prop :=
  ∀ (X : GeometricSystem K n L) (PX : X.IsPointed D), X.UniformAt κ →
    ∀ (f : PointedSystemMap PX PX) (xs : ι → Σ t, (X.vertex t).carrier),
      ∃ g : PointedSystemMap PX PX, g.mapTuple (f.mapTuple xs) = xs

/-- At a categorical level, reversal of self-arrows gives reversal of every arrow between
two objects of the level. -/
theorem SystemReversalAt.between {κ : Cardinal.{u}} (hrev : SystemReversalAt D n L ι κ)
    (hc : Lemma115Comp D n L κ) (cat : GLCategoricalAt D n L κ)
    {X Y : GeometricSystem K n L} {PX : X.IsPointed D} {PY : Y.IsPointed D}
    (hX : X.UniformAt κ) (hY : Y.UniformAt κ) (f : PointedSystemMap PX PY)
    (xs : ι → Σ t, (X.vertex t).carrier) :
    ∃ g : PointedSystemMap PY PX, g.mapTuple (f.mapTuple xs) = xs := by
  obtain ⟨ψ, -⟩ := cat Y X PY PX hY hX
  obtain ⟨g', hg'⟩ := hrev X PX hX (PointedSystemMap.compAt hc hX f ψ) xs
  refine ⟨PointedSystemMap.compAt hc hY ψ g', ?_⟩
  rw [PointedSystemMap.mapTuple_compAt] at hg' ⊢
  exact hg'

/-! ### The named arrow relation at a numbered level -/

section Named

variable (N : SystemNaming D n L ι Name) {κ : Cardinal.{u}}

/-- The named arrow relation is transitive: align the intermediate representatives by an
isomorphism. -/
theorem namedSystemArrow_trans (hN : N.NumbersAt κ) (hc : Lemma115Comp D n L κ)
    {p q r : Name} (h₁ : NamedSystemArrow N κ p q) (h₂ : NamedSystemArrow N κ q r) :
    NamedSystemArrow N κ p r := by
  obtain ⟨X, Y, PX, PY, hX, hY, f, xs, rfl, rfl⟩ := h₁
  obtain ⟨X', Y', PX', PY', hX', hY', f', xs', hxs', rfl⟩ := h₂
  obtain ⟨φ, -, hφ⟩ := (hN PY PX' hY hX' _ _).mp hxs'.symm
  refine ⟨X, Y', PX, PY', hX, hY',
    PointedSystemMap.compAt hc hX (PointedSystemMap.compAt hc hX f φ) f', xs, rfl, ?_⟩
  rw [PointedSystemMap.mapTuple_compAt, PointedSystemMap.mapTuple_compAt, hφ]

/-- A named arrow out of the name of a given tuple is realized by a self-arrow applied to
that tuple. -/
theorem exists_selfMap_of_namedSystemArrow (hN : N.NumbersAt κ) (hc : Lemma115Comp D n L κ)
    (cat : GLCategoricalAt D n L κ) {M : GeometricSystem K n L} {PM : M.IsPointed D}
    (hM : M.UniformAt κ) (xs : ι → Σ t, (M.vertex t).carrier) {q : Name}
    (h : NamedSystemArrow N κ (N.name PM xs) q) :
    ∃ k : PointedSystemMap PM PM, N.name PM (k.mapTuple xs) = q := by
  obtain ⟨X, Y, PX, PY, hX, hY, f, xs', hxs', rfl⟩ := h
  obtain ⟨φ, -, hφ⟩ := (hN PM PX hM hX _ _).mp hxs'.symm
  obtain ⟨ψ, hψ⟩ := cat Y M PY PM hY hM
  refine ⟨PointedSystemMap.compAt hc hM (PointedSystemMap.compAt hc hM φ f) ψ, ?_⟩
  rw [PointedSystemMap.mapTuple_compAt, PointedSystemMap.mapTuple_compAt, hφ]
  exact ((hN PY PM hY hM _ _).mpr ⟨ψ, hψ, rfl⟩).symm

/-- Failure of reversal gives an asymmetric named arrow (`text.md:120`: "two orbit names p, r
with p → r and r ̸→ p"). -/
theorem exists_asymmetric_namedSystemArrow (hN : N.NumbersAt κ) (hc : Lemma115Comp D n L κ)
    (hfail : ¬ SystemReversalAt D n L ι κ) :
    ∃ p r : Name, NamedSystemArrow N κ p r ∧ ¬ NamedSystemArrow N κ r p := by
  unfold SystemReversalAt at hfail
  push Not at hfail
  obtain ⟨X, PX, hX, f, xs, hno⟩ := hfail
  refine ⟨N.name PX xs, N.name PX (f.mapTuple xs), namedSystemArrow_of_map N hX hX f xs, ?_⟩
  rintro ⟨X', Y', PX', PY', hX', hY', f', xs', hxs', hys'⟩
  obtain ⟨φ, -, hφ⟩ := (hN PX PX' hX hX' _ _).mp hxs'.symm
  obtain ⟨ψ, -, hψ⟩ := (hN PY' PX hY' hX _ _).mp hys'
  apply hno (PointedSystemMap.compAt hc hX (PointedSystemMap.compAt hc hX φ f') ψ)
  rw [PointedSystemMap.mapTuple_compAt, PointedSystemMap.mapTuple_compAt, hφ, hψ]

end Named

/-! ### Chains of self-arrows of one object -/

section SelfMaps

variable {μ : Cardinal.{u}} {M : GeometricSystem K n L} {PM : M.IsPointed D}

theorem PointedSystemMap.selfMul_assoc (hc : Lemma115Comp D n L μ) (hM : M.UniformAt μ)
    (x y z : PointedSystemMap PM PM) :
    PointedSystemMap.compAt hc hM z (PointedSystemMap.compAt hc hM y x) =
      PointedSystemMap.compAt hc hM (PointedSystemMap.compAt hc hM z y) x := by
  apply PointedSystemMap.ext_onVertex
  intro t
  apply Language.Embedding.ext
  intro w
  simp only [PointedSystemMap.compAt_apply]

/-- **The union of a chain of self-arrows** (Lemma 11.5, `text.md:120`: "Both unions exist by
Lemma 11.5"). A coherent chain of self-arrows of an object of level `µ`, of length of
cardinality at most `µ`, has a union at level `µ` with a compatible covering cocone. -/
theorem exists_systemChain_union (hu : Lemma115Union D n L μ) (hM : M.UniformAt μ)
    (δ : Ordinal.{u}) (hδ : δ ≠ 0) (hδμ : δ.card ≤ μ)
    (e : Ordinal.{u} → Ordinal.{u} → PointedSystemMap PM PM)
    (hgood : ∀ β, β < δ → ∀ γ, γ < β → ∀ ε, ε < γ → ∀ t x,
      (e β γ).onVertex t ((e γ ε).onVertex t x) = (e β ε).onVertex t x) :
    ∃ (U : GeometricSystem K n L) (PU : U.IsPointed D)
      (g : Ordinal.{u} → PointedSystemMap PM PU), U.UniformAt μ ∧
      (∀ β, β < δ → ∀ γ, γ < β → ∀ t x,
        (g β).onVertex t ((e β γ).onVertex t x) = (g γ).onVertex t x) ∧
      ∀ t (y : (U.vertex t).carrier), ∃ β, β < δ ∧ ∃ x, (g β).onVertex t x = y := by
  classical
  let I := δ.ToType
  haveI : Nonempty I := ⟨Ordinal.ToType.mk ⟨0, pos_of_ne_zero hδ⟩⟩
  have hI : #I ≤ μ := by
    rw [mk_toType]
    exact hδμ
  let o : I → Ordinal.{u} := fun i => (Ordinal.ToType.mk.symm i : Set.Iio δ).1
  have ho_lt : ∀ i, o i < δ := fun i => (Ordinal.ToType.mk.symm i : Set.Iio δ).2
  have ho_mono : ∀ {i j : I}, i < j → o i < o j := fun {i j} h =>
    Subtype.coe_lt_coe.mpr (Ordinal.ToType.mk.symm.lt_iff_lt.mpr h)
  have ho_mk : ∀ β (hβ : β < δ), o (Ordinal.ToType.mk ⟨β, hβ⟩) = β := fun β hβ => by
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨β, hβ⟩) : Set.Iio δ).1 = β
    rw [OrderIso.symm_apply_apply]
  let F : I → I → PointedSystemMap PM PM := fun i j =>
    if i = j then PointedSystemMap.refl PM else e (o j) (o i)
  have hFrefl : ∀ i, F i i = PointedSystemMap.refl PM := fun i => ite_eq_left rfl
  have hFlt : ∀ {i j : I}, i < j → F i j = e (o j) (o i) := fun {i j} h => ite_eq_right h.ne
  obtain ⟨U, PU, g, hU, hg, hcov, -⟩ := hu I hI (fun _ => M) (fun _ => PM) (fun _ => hM)
    (fun {i j} _ => F i j) (by
      intro i j k hij hjk t
      apply Language.Embedding.ext
      intro x
      change (F i k).onVertex t x = (F j k).onVertex t ((F i j).onVertex t x)
      rcases eq_or_lt_of_le hij with rfl | hij'
      · rw [hFrefl i]
        rfl
      · rcases eq_or_lt_of_le hjk with rfl | hjk'
        · rw [hFrefl j]
          rfl
        · rw [hFlt (hij'.trans hjk'), hFlt hij', hFlt hjk']
          exact (hgood (o k) (ho_lt k) (o j) (ho_mono hjk') (o i) (ho_mono hij') t x).symm)
  have hg' : ∀ {i j : I} (_ : i ≤ j) t x,
      (g j).onVertex t ((F i j).onVertex t x) = (g i).onVertex t x :=
    fun hij t x => DFunLike.congr_fun (hg hij t) x
  refine ⟨U, PU, fun β => if h : β < δ then g (Ordinal.ToType.mk ⟨β, h⟩)
    else g (Classical.arbitrary I), hU, ?_, ?_⟩
  · intro β hβ γ hγ t x
    have hγδ := hγ.trans hβ
    have hlt : (Ordinal.ToType.mk ⟨γ, hγδ⟩ : I) < Ordinal.ToType.mk ⟨β, hβ⟩ :=
      Ordinal.ToType.mk.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr hγ)
    have hF : F (Ordinal.ToType.mk ⟨γ, hγδ⟩) (Ordinal.ToType.mk ⟨β, hβ⟩) = e β γ := by
      rw [hFlt hlt, ho_mk, ho_mk]
    have h1 := hg' hlt.le t x
    rw [hF] at h1
    simp only [hβ, hγδ, ↓reduceDIte]
    exact h1
  · intro t y
    obtain ⟨i, x, hx⟩ := hcov t y
    refine ⟨o i, ho_lt i, x, ?_⟩
    have hi : (Ordinal.ToType.mk ⟨o i, ho_lt i⟩ : I) = i := Ordinal.ToType.mk.apply_symm_apply i
    simp only [ho_lt i, ↓reduceDIte, hi]
    exact hx

/-- Coherent chains of self-arrows of an object of a categorical level continue through
their unions (`AEC/Section3/text.md:192`: "Every large union therefore has size µ and is a
copy of C_µ by categoricity"). -/
theorem selfMap_hasChainBases (hc : Lemma115Comp D n L μ) (hu : Lemma115Union D n L μ)
    (cat : GLCategoricalAt D n L μ) (hM : M.UniformAt μ) :
    HasChainBases (fun f g : PointedSystemMap PM PM => PointedSystemMap.compAt hc hM g f) μ := by
  intro δ hδ hδμ e hgood
  obtain ⟨U, PU, g, hU, hg, -⟩ := exists_systemChain_union hu hM δ hδ hδμ e
    (fun β hβ γ hγ ε hε t x => by
      have h1 : PointedSystemMap.compAt hc hM (e γ ε) (e β γ) = e β ε := hgood β hβ γ hγ ε hε
      rw [← h1, PointedSystemMap.compAt_apply])
  obtain ⟨φ, -⟩ := cat U M PU PM hU hM
  refine ⟨fun β => PointedSystemMap.compAt hc hM (g β) φ, fun β hβ γ hγ => ?_⟩
  apply PointedSystemMap.ext_onVertex
  intro t
  apply Language.Embedding.ext
  intro x
  change (PointedSystemMap.compAt hc hM (e β γ) (PointedSystemMap.compAt hc hM (g β) φ)).onVertex
    t x = (PointedSystemMap.compAt hc hM (g γ) φ).onVertex t x
  rw [PointedSystemMap.compAt_apply, PointedSystemMap.compAt_apply,
    PointedSystemMap.compAt_apply, hg β hβ γ hγ]

/-- **One round at the large level** (`text.md:120`: "process their at most a^θ tuples in the
large level. Whenever a tuple can still be sent to p, send it onward to r. From that point it
cannot reach p"). One self-arrow of an object of level `µ` sends every tuple of a family of
at most `µ` tuples to a tuple whose name cannot reach `p`. -/
theorem exists_dead_systemMap (N : SystemNaming D n L ι Name) (hN : N.NumbersAt μ)
    (hc : Lemma115Comp D n L μ) (hu : Lemma115Union D n L μ) (cat : GLCategoricalAt D n L μ)
    (hinf : ℵ₀ ≤ μ) {p r : Name} (hpr : NamedSystemArrow N μ p r)
    (hrp : ¬ NamedSystemArrow N μ r p) (hM : M.UniformAt μ) {T : Type u} (hT : #T ≤ μ)
    (tup : T → ι → Σ t, (M.vertex t).carrier) :
    ∃ g : PointedSystemMap PM PM,
      ∀ t, ¬ NamedSystemArrow N μ (N.name PM (g.mapTuple (tup t))) p := by
  refine exists_dead_of_chainBases
    (mul := fun f g : PointedSystemMap PM PM => PointedSystemMap.compAt hc hM g f)
    (fun x y z => PointedSystemMap.selfMul_assoc hc hM x y z) (PointedSystemMap.refl PM)
    (act := fun s xs => s.mapTuple xs)
    (fun s s' xs => PointedSystemMap.mapTuple_compAt hc hM s' s xs) hinf
    (selfMap_hasChainBases hc hu cat hM)
    (fun xs => ¬ NamedSystemArrow N μ (N.name PM xs) p) ?_ ?_ hT tup
  · intro s xs hdead h
    exact hdead (namedSystemArrow_trans N hN hc (namedSystemArrow_of_map N hM hM s xs) h)
  · intro xs
    by_cases hreach : NamedSystemArrow N μ (N.name PM xs) p
    · obtain ⟨k, hk⟩ := exists_selfMap_of_namedSystemArrow N hN hc cat hM xs
        (namedSystemArrow_trans N hN hc hreach hpr)
      refine ⟨k, ?_⟩
      change ¬ NamedSystemArrow N μ (N.name PM (k.mapTuple xs)) p
      rw [hk]
      exact hrp
    · exact ⟨PointedSystemMap.refl PM, hreach⟩

end SelfMaps

/-! ### The common profile and alignment of names -/

/-- The output of `infra_11_7_common_profile` for two levels `a < µ`. -/
structure CommonProfile (N : SystemNaming D n L ι Name) (T : PointedOrderTemplate D)
    (σ : ActiveLabel L ↪ ℕ) (θ a μ : Cardinal.{u}) where
  β : Ordinal.{u}
  Deltas : Set Ordinal.{u}
  F : TiledRecordCode T σ ι → Option Name
  β_indec : AdditivelyIndecomposable β
  β_card : β.card = μ
  β_cof : a < Ordinal.cof β
  spec : ∀ δ ∈ Deltas, AdditivelyIndecomposable δ ∧ δ.card = a ∧
    θ < Ordinal.cof δ ∧ δ < (Order.succ a).ord
  cofinal : ∀ η : Ordinal.{u}, η < (Order.succ a).ord → ∃ δ ∈ Deltas, η ≤ δ
  arrows : ∀ p r, NamedSystemArrow N a p r ↔ NamedSystemArrow N μ p r
  small : ∀ δ ∈ Deltas, ∀ (R : HPresentation T σ a δ) (c : TiledRecordCode T σ ι)
    (xs : ι → Σ t, (R.X.vertex t).carrier), c.RealizesTuple R.pres xs →
      F c = some (N.name R.PX xs)
  large : ∀ (R : HPresentation T σ μ β) (c : TiledRecordCode T σ ι)
    (xs : ι → Σ t, (R.X.vertex t).carrier), c.RealizesTuple R.pres xs →
      F c = some (N.name R.PX xs)

section Kill

variable {N : SystemNaming D n L ι Name} {T : PointedOrderTemplate D}
  {σ : ActiveLabel L ↪ ℕ} {θ a μ b : Cardinal.{u}}

/-- **Alignment of names** (`text.md:118`, Proposition 3.9). Inside a presentation over `H(β)`
at level `µ`, at most `a` parameters lie in an aligned small system of level `a`, and the name
of every `θ`-tuple of the small system equals the name of its image in the large one. -/
theorem CommonProfile.exists_aligned (C : CommonProfile N T σ θ a μ) (hT : TiledFacts T n L b)
    (hba : b ≤ a) (hθ : ℵ₀ ≤ θ) (hι : #ι ≤ θ) (hθa : Order.succ θ ≤ a) (haμ : a < μ)
    (R : HPresentation T σ μ C.β) {χ : Type u} (ys : χ → Σ s, (R.X.vertex s).carrier)
    (hχ : #χ ≤ a) :
    ∃ (A' : GeometricSystem K n L) (PA' : A'.IsPointed D) (k : PointedSystemMap PA' R.PX),
      A'.UniformAt a ∧ (∀ s, Model.card (A'.vertex s) = a) ∧
      (∀ j, ∃ x : (A'.vertex (ys j).1).carrier, k.onVertex (ys j).1 x = (ys j).2) ∧
      ∀ xs : ι → Σ t, (A'.vertex t).carrier, N.name PA' xs = N.name R.PX (k.mapTuple xs) := by
  have hainf : ℵ₀ ≤ a := hT.inf.trans hba
  have hβlim : Order.IsSuccLimit C.β :=
    Ordinal.one_lt_cof_iff.1 ((one_le_aleph0.trans hainf).trans_lt C.β_cof)
  have hd := R.isAt hβlim C.β_card
  obtain ⟨δ, hδ, d', hd', heb, het, A', PA', pA', k, hA', hcard, hcov, hrec⟩ :=
    infra_11_7_aligned T σ θ a μ C.β hθ hθa haμ C.β_indec C.β_card C.β_cof C.Deltas C.spec
      C.cofinal (hT.presents a hba) (hT.arrows a μ hba (hba.trans haμ.le)) R.d hd R.eb R.et
      R.pres ys hχ
  let R' : HPresentation T σ a δ :=
    ⟨d', fun i => Classical.choice (heb i), fun i => Classical.choice (het i), A', PA', hA', pA'⟩
  refine ⟨A', PA', k, hA', hcard, hcov, fun xs => ?_⟩
  obtain ⟨c, hc⟩ := TiledRecordCode.exists_realizing (σ := σ) pA' xs
  have h1 := C.small δ hδ R' c xs hc
  have h2 := C.large R c (k.mapTuple xs) (hrec hι c xs hc)
  exact Option.some.inj (h1.symm.trans h2)

/-- **One round seen from the small object** (`text.md:120`). An object of level `a` has a
self-arrow sending every `θ`-tuple to a tuple whose name cannot reach `p` in the arrow
relation of level `µ`. -/
theorem exists_small_dead_systemMap [CategoricalInUnboundedlyMany K] (C : CommonProfile N T σ θ a μ)
    (hT : TiledFacts T n L b) (hba : b ≤ a) (hθ : ℵ₀ ≤ θ) (hι : #ι ≤ θ)
    (hθa : Order.succ θ ≤ a) (haμ : a < μ) (hpow : a ^ θ ≤ μ)
    (hNa : N.NumbersAt a) (hNμ : N.NumbersAt μ)
    (cata : GLCategoricalAt D n L a) (catμ : GLCategoricalAt D n L μ)
    {p r : Name} (hpr : NamedSystemArrow N μ p r) (hrp : ¬ NamedSystemArrow N μ r p)
    {A : GeometricSystem K n L} {PA : A.IsPointed D} (hA : A.UniformAt a) :
    ∃ h : PointedSystemMap PA PA, ∀ us : ι → Σ t, (A.vertex t).carrier,
      ¬ NamedSystemArrow N μ (N.name PA (h.mapTuple us)) p := by
  classical
  have hbμ : b ≤ μ := hba.trans haμ.le
  have hainf : ℵ₀ ≤ a := hT.inf.trans hba
  have hca := hT.comp a hba
  have hβlim : Order.IsSuccLimit C.β :=
    Ordinal.one_lt_cof_iff.1 ((one_le_aleph0.trans hainf).trans_lt C.β_cof)
  obtain ⟨R⟩ := HPresentation.exists_of_presents (hT.presents μ hbμ) σ hβlim C.β_card
  -- A copy of `A` inside the large presentation.
  obtain ⟨A₀, PA₀, f₀, hA₀, hcard₀, -, -⟩ := C.exists_aligned hT hba hθ hι hθa haμ R
    (χ := PEmpty.{u + 1}) (fun z => z.elim) (by simp)
  obtain ⟨ψ, hψ⟩ := cata A A₀ PA PA₀ hA hA₀
  let f : PointedSystemMap PA R.PX := PointedSystemMap.compAt hca hA ψ f₀
  have hcardA : ∀ t, #(A.vertex t).carrier = a := fun t =>
    (Cardinal.mk_congr (Equiv.ofBijective _ (hψ t))).trans (hcard₀ t)
  have hχ : #(Σ t : Finset (Fin n), (A.vertex t).carrier) ≤ a := by
    rw [Cardinal.mk_sigma]
    calc Cardinal.sum (fun t : Finset (Fin n) => #(A.vertex t).carrier)
        = Cardinal.sum (fun _ : Finset (Fin n) => a) := by simp only [hcardA]
      _ = Cardinal.lift.{u} #(Finset (Fin n)) * a := by
          rw [Cardinal.sum_const, Cardinal.lift_uzero]
      _ ≤ ℵ₀ * a :=
          mul_le_mul' (Cardinal.lift_lt_aleph0.mpr (Cardinal.lt_aleph0_of_finite _)).le le_rfl
      _ = a := Cardinal.aleph0_mul_eq hainf
  have hTup : #(ι → Σ t : Finset (Fin n), (A.vertex t).carrier) ≤ μ := by
    rw [← Cardinal.power_def]
    exact ((Cardinal.power_le_power_right hχ).trans
      (Cardinal.power_le_power_left (aleph0_pos.trans_le hainf).ne' hι)).trans hpow
  -- Process all tuples of `A` in the large level.
  obtain ⟨g, hdead⟩ := exists_dead_systemMap N hNμ (hT.comp μ hbμ) (hT.union μ hbμ) catμ
    (hT.inf.trans hbμ) hpr hrp R.uniform hTup (fun us => f.mapTuple us)
  let gf : PointedSystemMap PA R.PX := PointedSystemMap.compAt hca hA f g
  -- An aligned small system around the image.
  obtain ⟨A', PA', k, hA', -, hcov, hnames⟩ := C.exists_aligned hT hba hθ hι hθa haμ R
    (χ := Σ t : Finset (Fin n), (A.vertex t).carrier)
    (fun z => ⟨z.1, gf.onVertex z.1 z.2⟩) hχ
  have hfac : ∀ t, ∃ i : Language.Embedding K.τ (A.vertex t).carrier (A'.vertex t).carrier,
      (k.onVertex t).comp i = gf.onVertex t := fun t =>
    exists_factor_embedding (gf.onVertex t) (k.onVertex t) (fun x => hcov ⟨t, x⟩)
  choose i hi using hfac
  have hi' : ∀ t x, k.onVertex t (i t x) = gf.onVertex t x := fun t x =>
    DFunLike.congr_fun (hi t) x
  -- Coherence: the old small object is a subobject of the aligned one.
  obtain ⟨h₁, hh₁⟩ := hT.coherence a hba A A' R.X PA PA' R.PX hA gf k i
    (by
      intro s t h
      apply Language.Embedding.ext
      intro x
      apply (k.onVertex t).injective
      have e1 := DFunLike.congr_fun (gf.comm h) x
      have e2 := DFunLike.congr_fun (k.comm h) (i s x)
      simp only [Language.Embedding.comp_apply] at e1 e2 ⊢
      rw [hi', e1, e2, hi'])
    (by
      intro t
      apply Language.Embedding.ext
      intro m
      apply (k.onVertex t).injective
      have e1 := DFunLike.congr_fun (gf.pointed t) m
      have e2 := DFunLike.congr_fun (k.pointed t) m
      simp only [Language.Embedding.comp_apply] at e1 e2 ⊢
      rw [hi', e1, e2])
    hi
  obtain ⟨ψ', hψ'⟩ := cata A' A PA' PA hA' hA
  refine ⟨PointedSystemMap.compAt hca hA h₁ ψ', fun us => ?_⟩
  have e1 : N.name PA ((PointedSystemMap.compAt hca hA h₁ ψ').mapTuple us) =
      N.name PA' (h₁.mapTuple us) := by
    rw [PointedSystemMap.mapTuple_compAt]
    exact ((hNa PA' PA hA' hA _ _).mpr ⟨ψ', hψ', rfl⟩).symm
  have e2 : k.mapTuple (h₁.mapTuple us) = g.mapTuple (f.mapTuple us) := by
    funext j
    refine congrArg (Sigma.mk (us j).1) ?_
    change k.onVertex (us j).1 (h₁.onVertex (us j).1 (us j).2) =
      g.onVertex (us j).1 (f.onVertex (us j).1 (us j).2)
    rw [hh₁, hi', PointedSystemMap.compAt_apply]
  rw [e1, hnames, e2]
  exact hdead us

/-- **The `θ⁺` rounds and their union** (`text.md:120`: "After θ⁺ rounds every θ-tuple of
their union occurred at a proper round ... Alignment says that none of the tuples of the small
union can reach p"). Some object of level `a` has no `θ`-tuple named `p`. -/
theorem exists_killed_system [CategoricalInUnboundedlyMany K] (C : CommonProfile N T σ θ a μ)
    (hT : TiledFacts T n L b) (hba : b ≤ a) (hθ : ℵ₀ ≤ θ) (hι : #ι ≤ θ)
    (hθa : Order.succ θ ≤ a) (haμ : a < μ) (hpow : a ^ θ ≤ μ)
    (hNa : N.NumbersAt a) (hNμ : N.NumbersAt μ)
    (cata : GLCategoricalAt D n L a) (catμ : GLCategoricalAt D n L μ)
    {p r : Name} (hpr : NamedSystemArrow N μ p r) (hrp : ¬ NamedSystemArrow N μ r p) :
    ∃ (U : GeometricSystem K n L) (PU : U.IsPointed D), U.UniformAt a ∧
      ∀ xs : ι → Σ t, (U.vertex t).carrier, N.name PU xs ≠ p := by
  classical
  have hca := hT.comp a hba
  obtain ⟨A, -, PA, -, hA, -, -, -, -, -⟩ := (C.arrows p r).mpr hpr
  obtain ⟨h, hdead⟩ := exists_small_dead_systemMap C hT hba hθ hι hθa haμ hpow hNa hNμ cata catμ
    hpr hrp hA (PA := PA)
  let mul : PointedSystemMap PA PA → PointedSystemMap PA PA → PointedSystemMap PA PA :=
    fun f g => PointedSystemMap.compAt hca hA g f
  have hassoc : ∀ x y z, mul (mul x y) z = mul x (mul y z) := fun x y z =>
    PointedSystemMap.selfMul_assoc hca hA x y z
  have hbases : HasChainBases mul a := selfMap_hasChainBases hca (hT.union a hba) cata hA
  let Λ : Ordinal.{u} := (Order.succ θ).ord
  have hΛc : Λ.card ≤ a := by
    change (Order.succ θ).ord.card ≤ a
    rw [card_ord]
    exact hθa
  have hΛlim : Order.IsSuccLimit Λ := isSuccLimit_ord (hθ.trans (Order.le_succ θ))
  have hΛ0 : Λ ≠ 0 := hΛlim.bot_lt.ne'
  let k : Ordinal.{u} → PointedSystemMap PA PA → PointedSystemMap PA PA := fun _ _ => h
  let e := mulChainRec mul (PointedSystemMap.refl PA) k
  have hspec := fun α (hα : α.card ≤ a) =>
    mulChainRec_spec hassoc (PointedSystemMap.refl PA) hbases k α hα
  have hcardlt : ∀ α, α < Λ → α.card ≤ a := fun α hα =>
    (Ordinal.card_le_card hα.le).trans hΛc
  obtain ⟨U, PU, g, hU, hg, hcov⟩ := exists_systemChain_union (hT.union a hba) hA Λ hΛ0 hΛc e
    (fun β hβ γ hγ ε hε t x => by
      have h1 : PointedSystemMap.compAt hca hA (e γ ε) (e β γ) = e β ε :=
        (hspec β (hcardlt β hβ)).1 γ hγ ε hε
      rw [← h1, PointedSystemMap.compAt_apply])
  refine ⟨U, PU, hU, fun xs hxs => ?_⟩
  -- Every coordinate of the tuple lies in a stage; all of them lie before one stage `γ`.
  have hcoord : ∀ j : ι, ∃ β, β < Λ ∧ ∃ x : (A.vertex (xs j).1).carrier,
      (g β).onVertex (xs j).1 x = (xs j).2 := fun j => hcov (xs j).1 (xs j).2
  choose idx hidx y hy using hcoord
  have hsup : (⨆ j, idx j) < Λ := by
    refine Ordinal.iSup_lt_of_lt_cof ?_ hidx
    change #ι < (Order.succ θ).ord.cof
    rw [(isRegular_succ hθ).cof_ord]
    exact hι.trans_lt (Order.lt_succ θ)
  let γ : Ordinal.{u} := Order.succ (⨆ j, idx j)
  have hγ : γ < Λ := hΛlim.succ_lt hsup
  have hidxγ : ∀ j, idx j < γ := fun j => (Ordinal.le_iSup idx j).trans_lt (Order.lt_succ _)
  obtain ⟨bb, hbb⟩ := (hspec γ (hcardlt γ hγ)).2 (zero_le.trans_lt (Order.lt_succ _)).ne'
  let zs : ι → Σ t, (A.vertex t).carrier := fun j =>
    ⟨(xs j).1, (bb (idx j)).onVertex (xs j).1 (y j)⟩
  have hxs_eq : (g γ).mapTuple (h.mapTuple zs) = xs := by
    funext j
    have h1 := hg γ hγ (idx j) (hidxγ j) (xs j).1 (y j)
    have h2 : e γ (idx j) = PointedSystemMap.compAt hca hA (bb (idx j)) h := hbb (idx j) (hidxγ j)
    rw [h2, PointedSystemMap.compAt_apply] at h1
    exact congrArg (Sigma.mk (xs j).1) (h1.trans (hy j))
  have harrow : NamedSystemArrow N a (N.name PA (h.mapTuple zs)) (N.name PU xs) := by
    have h3 := namedSystemArrow_of_map N hA hU (g γ) (h.mapTuple zs)
    rwa [hxs_eq] at h3
  rw [hxs] at harrow
  exact hdead zs ((C.arrows _ _).mp harrow)

end Kill

/-! ### Eventual reversal -/

/-- **Eventual reversal at each fixed arity** (`AEC/Section11/text.md:120`, "This proves
eventual reversal at each fixed arity"). For every arity `ι` there is a bound past which
every level at which `G_L` is categorical has the reversal property for `ι`-tuples: each
self-arrow of an object of the level is undone on each `ι`-tuple by a self-arrow.

The class of categorical levels is not assumed closed in any way; if the failing categorical
levels were unbounded, `infra_11_7_common_profile` would give two of them with a common
profile, and `exists_killed_system` an object of the smaller level omitting an orbit name which
categoricity realizes there. -/
theorem infra_11_7_reversal (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) (ι : Type u) :
    ∃ b : Cardinal.{u}, ∀ κ, b ≤ κ → GLCategoricalAt D n L κ → SystemReversalAt D n L ι κ := by
  classical
  obtain ⟨T, b₀, hT⟩ := exists_tiledFacts K D hD hD0 hls hL
  obtain ⟨labels, hlabels⟩ := Countable.exists_injective_nat (ActiveLabel L)
  let σ : ActiveLabel L ↪ ℕ := ⟨labels, hlabels⟩
  let θ : Cardinal.{u} := ℵ₀ ⊔ #ι
  have hθ : ℵ₀ ≤ θ := le_sup_left
  have hι : #ι ≤ θ := le_sup_right
  let N := recordNaming T σ ι θ
  let S : Set Cardinal.{u} := {κ | b₀ ≤ κ ∧ Order.succ θ ≤ κ ∧ GLCategoricalAt D n L κ ∧
    ¬ SystemReversalAt D n L ι κ}
  by_contra hno
  have hS : ∀ B : Cardinal.{u}, ∃ κ ∈ S, B < κ := by
    intro B
    by_contra hB
    apply hno
    refine ⟨Order.succ (B ⊔ b₀ ⊔ Order.succ θ), fun κ hκ cat => ?_⟩
    by_contra hrev
    have hlt : B ⊔ b₀ ⊔ Order.succ θ < κ := (Order.lt_succ _).trans_le hκ
    exact hB ⟨κ, ⟨(le_sup_right.trans le_sup_left).trans hlt.le, le_sup_right.trans hlt.le,
      cat, hrev⟩, (le_sup_left.trans le_sup_left).trans_lt hlt⟩
  have hN : ∀ κ ∈ S, b₀ ≤ κ → N.NumbersAt κ := fun κ hκ hb =>
    recordNaming_numbersAt hD hls hT σ hθ hι hb hκ.2.1 hκ.2.2.1
  obtain ⟨a, haS, μ, hμS, -, hba, hθa, haμ, hpow, β, Deltas, F, hβind, hβcard, hβcof, hspec,
      hcofinal, harrows, hsmall, hlarge⟩ := infra_11_7_common_profile hT σ hθ hι N S hS hN 0
  let C : CommonProfile N T σ θ a μ :=
    ⟨β, Deltas, F, hβind, hβcard, hβcof, hspec, hcofinal, harrows, hsmall, hlarge⟩
  have hNa : N.NumbersAt a := hN a haS hba
  have hNμ : N.NumbersAt μ := hN μ hμS (hba.trans haμ.le)
  obtain ⟨p, r, hpr, hrp⟩ :=
    exists_asymmetric_namedSystemArrow N hNa (hT.comp a hba) haS.2.2.2
  have hprμ : NamedSystemArrow N μ p r := (harrows p r).mp hpr
  have hrpμ : ¬ NamedSystemArrow N μ r p := fun h => hrp ((harrows r p).mpr h)
  obtain ⟨U, PU, hU, hnone⟩ := exists_killed_system C hT hba hθ hι hθa haμ hpow hNa hNμ
    haS.2.2.1 hμS.2.2.1 hprμ hrpμ
  obtain ⟨X, Y, PX, PY, hX, hY, f, xs, hxs, -⟩ := hpr
  obtain ⟨φ, hφ⟩ := haS.2.2.1 X U PX PU hX hU
  exact hnone (φ.mapTuple xs) (((hNa PX PU hX hU _ _).mpr ⟨φ, hφ, rfl⟩).symm.trans hxs)

/-- **Eventual reversal on lists of cardinality at most `σ`**, the reversal input of the first
route of Proposition 5.8 (`AEC/Section5/text.md:122`: "For each infinite σ, at all sufficiently
large eligible levels, the relation of being sent to another list by an arrow is reversible on
lists of cardinality at most σ"; `AEC/Section11/text.md:124`: "the required arity-by-arity
reversal ... were proved above"). One bound serves all index types of cardinality at most `σ`:
a nonempty shorter tuple is padded by repetitions (`AEC/Section3/text.md:176`), and the bound
also serves arrows between two objects of the level. -/
theorem infra_11_7_reversal_le (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) (σ : Cardinal.{u}) :
    ∃ b : Cardinal.{u}, ∀ κ, b ≤ κ → GLCategoricalAt D n L κ →
      ∀ (ι : Type u), #ι ≤ σ →
        ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
          X.UniformAt κ → Y.UniformAt κ →
          ∀ (f : PointedSystemMap PX PY) (xs : ι → Σ t, (X.vertex t).carrier),
            ∃ g : PointedSystemMap PY PX, g.mapTuple (f.mapTuple xs) = xs := by
  classical
  obtain ⟨b, hb⟩ := infra_11_7_reversal K D hD hD0 hls hL (Below σ)
  obtain ⟨c, hc⟩ := infra_11_5_comp K D hD hls hL
  refine ⟨b ⊔ c, fun κ hκ cat ι hι X Y PX PY hX hY f xs => ?_⟩
  have hrev₀ := hb κ (le_sup_left.trans hκ) cat
  have hcκ := hc κ (le_sup_right.trans hκ)
  have hrev : SystemReversalAt D n L ι κ := by
    intro X PX hX f xs
    by_cases hne : Nonempty ι
    · have hle : #ι ≤ #(Below σ) := by
        rw [mk_ord_toType]
        exact hι
      obtain ⟨i⟩ := (Cardinal.le_def _ _).mp hle
      have hsurj : Function.Surjective (Function.invFun i) :=
        Function.invFun_surjective i.injective
      obtain ⟨g, hg⟩ := hrev₀ X PX hX f (fun j => xs (Function.invFun i j))
      refine ⟨g, funext fun k => ?_⟩
      obtain ⟨j, rfl⟩ := hsurj k
      exact congrFun hg j
    · exact ⟨PointedSystemMap.refl PX, funext fun k => (hne ⟨k⟩).elim⟩
  exact hrev.between hcκ cat hX hY f xs

/-- Eventual reversal on a class of categorical levels, in the form of the hypotheses of
Proposition 11.7 (`AEC/Section11/text.md:110`: "Suppose that G_L is categorical at every level
in an unbounded class of eligible levels"). Neither unboundedness nor any closure property of
the class `T` is needed for this step. -/
theorem infra_11_7_reversal_on (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) (T : Set Cardinal.{u})
    (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ) (σ : Cardinal.{u}) :
    ∃ b : Cardinal.{u}, ∀ μ ∈ T, b ≤ μ →
      ∀ (ι : Type u), #ι ≤ σ →
        ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
          X.UniformAt μ → Y.UniformAt μ →
          ∀ (f : PointedSystemMap PX PY) (xs : ι → Σ t, (X.vertex t).carrier),
            ∃ g : PointedSystemMap PY PX, g.mapTuple (f.mapTuple xs) = xs := by
  obtain ⟨b, hb⟩ := infra_11_7_reversal_le K D hD hD0 hls hL σ
  exact ⟨b, fun μ hμ hbμ => hb μ hbμ (hcat μ hμ)⟩

end
end AEC
end

/-! ### From infra_11_7_template -/
section
/-!
- result: Proposition 11.7, term presentations (Stage B3)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:390-395
- excerpt: "Proposition 11.6 supplies term presentations and mixed presentation arrows before
  categoricity. By the assumed categoricity, every object at an input level is isomorphic to its
  presentation."
- clause: Definition 5.2(2) (`AEC/Section5/text.md`): "For every well-order `I` of eligible
  cardinality `µ`, `F(I)` is an object of `C_µ`. Its elements are represented by labels applied
  to finite increasing lists from `I`; equality, the symbols of the system structure, and the
  specified maps are evaluated from the labels and the finite order and equality patterns.
  Substitution of positions along an order embedding induces an arrow, including when the source
  and target levels differ. Every object at a level is isomorphic to a well-ordered
  presentation."

`GLPreScheme.TermPresentations P b` is the data of `TermPresentationData` (Definition 5.2(2))
for a structural pre-scheme `P`, without the naturality clause of Definition 5.2(3) (which
mentions diagrams, not yet part of a pre-scheme), at the eligible levels `μ ≥ b`.
`GLPreScheme.exists_termPresentations` proves it from Proposition 11.6 and categoricity.

**Proof notes (Dec 14).**
- Route. The template is `glTemplate T σ` for the pointed order template `T` of Proposition 11.6
  and any fixed concatenation order `σ`: for an index order `I`, every tile and buffer is
  `I ×ₗ ℚ` (`text.md:108` "for a presentation indexed by a well-order H, one can use H × Q").
  `F(I)` is an object of `C_µ` by `Prop116Presents` and the realization clause of the pre-scheme
  (`GLPreScheme.realize`): the object is a code, identified with `F(I)` by a vertexwise
  isomorphism commuting with the specified maps (`e`, `e_edge`), not by equality. Substitution
  arrows are `Prop116Arrows` conjugated by these isomorphisms. "Every object at a level is
  isomorphic to a well-ordered presentation" is categoricity at the level, applied to the
  presentation of the well-order `lvlOrder μ`.
- Threshold. Proposition 11.6 holds for `μ ≥ μ₀` ("µ sufficiently large for the pointed
  pregeometry and the no-proper-pair conclusion"); the fields are therefore stated for the
  eligible `μ ≥ b`, with `b = μ₀`. Proposition 11.7 concludes "on an unbounded further class".
- Categoricity is used only in `onto`. The hypotheses `E`, `hT : EligibleSubclass E T` of
  Proposition 11.7 are not used.
- Finite supports. The pattern clauses of `TermTemplate.FiniteSupport` are not taken from
  `EMBlueprint.pattern_determines`; they follow from substitution and order amalgamation
  (`TermTemplate.FiniteSupport.ofSubstitution`), which is also the route of the naturality clause
  (`text.md:128` "Order embeddings and order amalgamation make the diagrams natural on term
  tuples").
- Naturality (Definition 5.2(3)) is not a field. In `infra_11_7_template_arrows`,
  `TermPresentations.exists_amalgam_arrows` gives, for term lists on `I` and their
  `ρ`-substitutes on `J`, two permitted arrows into the presentation of a well-ordered amalgam at
  level `max μ ν` that send the two lists to the same list, and
  `TermPresentations.natural_of_preserved` derives the clause for any relation on lists that is
  symmetric, transitive and preserved by permitted arrows on lists bounded at both levels
  (`WorkingScheme.diagram_preserved`). Remaining for the `natural` field of
  `TermPresentationData W`: the diagrams of `W` themselves (Stage B8).
- The same pointed template and threshold as the reversal argument can be used:
  `GLPreScheme.tiledTermPresentations P T σ b` takes the clauses `Prop116Presents`,
  `Prop116Arrows` above `b` as hypotheses (e.g. `TiledFacts.presents`, `TiledFacts.arrows`).
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K} {n : ℕ}
  {L : Set (Finset (Fin n))}

/-- **Definition 5.2(2) for a structural pre-scheme**, at the eligible levels `μ ≥ b`: a
finite-support term template; for every well-order `I` of eligible cardinality `μ`, an object
`pres I` identified with `F(I)` vertexwise, commuting with the specified maps; substitution along
an order embedding of such well-orders is a permitted arrow, also between different levels; and
every object is isomorphic to a well-ordered presentation. The fields are those of
`TermPresentationData`, except `natural`. -/
structure GLPreScheme.TermPresentations (P : GLPreScheme D n L) (b : Cardinal.{u}) where
  template : TermTemplate K (glShape n)
  fs : template.FiniteSupport
  pres : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (_ : b ≤ μ) (I : Type u) [LinearOrder I]
    [WellFoundedLT I] [Nonempty I], #I = μ → P.Object μ hμ
  e : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hb : b ≤ μ) (I : Type u) [LinearOrder I]
    [WellFoundedLT I] [Nonempty I] (hI : #I = μ) (v : (glShape n).Vertex),
    ((template.present I).obj v).carrier ≃[K.τ]
      ((P.asSystem hμ (pres hμ hb I hI)).obj v).carrier
  e_edge : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hb : b ≤ μ) (I : Type u) [LinearOrder I]
    [WellFoundedLT I] [Nonempty I] (hI : #I = μ) {i j : (glShape n).Vertex}
    (h : (glShape n).specified i j) (x : ((template.present I).obj i).carrier),
    (P.asSystem hμ (pres hμ hb I hI)).edge h (e hμ hb I hI i x) =
      e hμ hb I hI j ((template.present I).edge h x)
  arrow : ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hν : ν ∈ P.eligible) (hbμ : b ≤ μ)
    (hbν : b ≤ ν) (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I = μ) (hJ : #J = ν) (f : I ↪o J),
    ∃ arr : SystemArrow K (glShape n) (P.asSystem hμ (pres hμ hbμ I hI))
        (P.asSystem hν (pres hν hbν J hJ)),
      P.permitted (pres hμ hbμ I hI) (pres hν hbν J hJ) arr ∧
      ∀ v x, arr.onVertex v (e hμ hbμ I hI v x) =
        e hν hbν J hJ v ((template.onOrder f).onVertex v x)
  onto : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hb : b ≤ μ) (X : P.Object μ hμ),
    ∃ (I : Type u) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Nonempty I) (hI : #I = μ)
      (φ : SystemArrow K (glShape n) (P.asSystem hμ (pres hμ hb I hI)) (P.asSystem hμ X)),
      P.IsStructIso (pres hμ hb I hI) X φ

/-! ### The tiled presentation of an index order as an object of the pre-scheme -/

/-- A code of the tiled presentation of the index order `I` in the pre-scheme `P`: a pointed
system `X` presented by the template on `glTiled I` (Proposition 11.6), an object of `P`, and an
isomorphism of `X` with the face of that object (the realization clause of `P`). -/
structure GLPreScheme.TiledCode (P : GLPreScheme D n L) (T : PointedOrderTemplate D)
    (σ : ActiveLabel L ↪ ℕ) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (I : Type u)
    [LinearOrder I] where
  X : GeometricSystem K n L
  PX : X.IsPointed D
  pX : TiledPresentation T (glTiled T.J₀ σ I) PX
  obj : P.Object μ hμ
  φ : GeometricArrow K X (P.face hμ obj)
  pointed : φ.IsPointed PX (P.point hμ obj)
  bij : ∀ t, Function.Bijective (φ.onVertex t)
  onto : ∀ s (hs : s ∈ L), φ.onVertex s '' X.piece s hs = (P.face hμ obj).piece s hs

/-- Proposition 11.6 ("The order template E gives a presentation in G_L") and the realization
clause of the pre-scheme: the tiled presentation of an index order of eligible size is coded. -/
theorem GLPreScheme.exists_tiledCode (P : GLPreScheme D n L) (T : PointedOrderTemplate D)
    (σ : ActiveLabel L ↪ ℕ) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (I : Type u)
    [LinearOrder I] (hI : #I = μ) (hpres : Prop116Presents T n L μ) :
    Nonempty (P.TiledCode T σ hμ I) := by
  obtain ⟨X, PX, hX, -, ⟨pX⟩⟩ :=
    hpres σ (glTiled T.J₀ σ I) (glTiled_isAt σ I hI (P.eligible_infinite μ hμ))
  obtain ⟨Y, φ, hφ, hbij, honto⟩ := P.realize μ hμ X PX hX
  exact ⟨⟨X, PX, pX, Y, φ, hφ, hbij, honto⟩⟩

namespace GLPreScheme.TiledCode

variable {P : GLPreScheme D n L} {T : PointedOrderTemplate D} {σ : ActiveLabel L ↪ ℕ}
  {μ ν : Cardinal.{u}} {hμ : μ ∈ P.eligible} {hν : ν ∈ P.eligible} {I J : Type u}
  [LinearOrder I] [LinearOrder J]

/-- The isomorphism of the presented system with the face of its code, at a vertex. -/
noncomputable def faceEquiv (c : P.TiledCode T σ hμ I) (t : Finset (Fin n)) :
    (c.X.vertex t).carrier ≃[K.τ] ((P.face hμ c.obj).vertex t).carrier where
  toEquiv := Equiv.ofBijective _ (c.bij t)
  map_fun' := fun f x => (c.φ.onVertex t).map_fun f x
  map_rel' := fun r x => (c.φ.onVertex t).map_rel r x

/-- The identification of `F(I)` with the coded object, at a vertex. -/
noncomputable def equiv (c : P.TiledCode T σ hμ I) [Nonempty I] (v : (glShape n).Vertex) :
    (((glTemplate T σ).present I).obj v).carrier ≃[K.τ]
      ((P.asSystem hμ c.obj).obj v).carrier :=
  (c.faceEquiv v.down).comp (c.pX.iso v.down).symm

theorem equiv_iso (c : P.TiledCode T σ hμ I) [Nonempty I] (s : Finset (Fin n))
    (y : (c.X.vertex s).carrier) :
    c.equiv ⟨s⟩ (c.pX.iso s y) = c.φ.onVertex s y := by
  change c.φ.onVertex s ((c.pX.iso s).symm (c.pX.iso s y)) = c.φ.onVertex s y
  rw [Language.Equiv.symm_apply_apply]

/-- The identifications commute with the specified maps. -/
theorem equiv_edge (c : P.TiledCode T σ hμ I) [Nonempty I] {i j : (glShape n).Vertex}
    (h : (glShape n).specified i j) (x : (((glTemplate T σ).present I).obj i).carrier) :
    (P.asSystem hμ c.obj).edge h (c.equiv i x) =
      c.equiv j (((glTemplate T σ).present I).edge h x) := by
  cases i with | up s
  cases j with | up t
  have hst : s ⊆ t := h
  obtain ⟨y, rfl⟩ := (c.pX.iso s).surjective x
  have h1 : ((glTemplate T σ).present I).edge h (c.pX.iso s y) = c.pX.iso t (c.X.le hst y) :=
    (c.pX.comm hst y).symm
  rw [h1, equiv_iso, equiv_iso]
  have hc := DFunLike.congr_fun (c.φ.comm hst) y
  simp only [Language.Embedding.comp_apply] at hc
  exact hc.symm

/-- **Substitution arrows** (Proposition 11.6(2), Definition 5.2(2)): an order embedding of index
orders induces a permitted arrow of the coded presentations, also between different levels,
which is the template map through the identifications. -/
theorem exists_arrow [Nonempty I] [Nonempty J] (cI : P.TiledCode T σ hμ I)
    (cJ : P.TiledCode T σ hν J) (harr : Prop116Arrows T n L μ ν) (hI : #I = μ) (hJ : #J = ν)
    (f : I ↪o J) :
    ∃ arr : SystemArrow K (glShape n) (P.asSystem hμ cI.obj) (P.asSystem hν cJ.obj),
      P.permitted cI.obj cJ.obj arr ∧
      ∀ v x, arr.onVertex v (cI.equiv v x) =
        cJ.equiv v (((glTemplate T σ).onOrder f).onVertex v x) := by
  obtain ⟨g, hg⟩ := harr σ (glTiled T.J₀ σ I) (glTiled T.J₀ σ J)
    (glTiled_isAt σ I hI (P.eligible_infinite μ hμ))
    (glTiled_isAt σ J hJ (P.eligible_infinite ν hν))
    cI.X cJ.X cI.PX cJ.PX cI.pX cJ.pX (glTiledEmb T.J₀ σ f)
  obtain ⟨ψ, ψbij, ψonto, hψφ, -⟩ := cI.φ.exists_inverse cI.bij cI.onto
  have hψ : ψ.IsPointed (P.point hμ cI.obj) cI.PX :=
    GeometricArrow.isPointed_of_leftInverse cI.pointed hψφ
  obtain ⟨g1, hg1⟩ := PointedSystemMap.exists_iso_comp ψ hψ ψbij ψonto g
  obtain ⟨g2, hg2⟩ := PointedSystemMap.exists_comp_iso g1 cJ.φ cJ.pointed cJ.bij cJ.onto
  refine ⟨g2.toSystemArrow, ⟨g2, rfl⟩, fun v x => ?_⟩
  cases v with | up s
  obtain ⟨y, rfl⟩ := (cI.pX.iso s).surjective x
  have h1 : ((glTemplate T σ).onOrder f).onVertex ⟨s⟩ (cI.pX.iso s y) =
      cJ.pX.iso s (g.onVertex s y) := (hg s y).symm
  rw [h1, equiv_iso, equiv_iso]
  change g2.onVertex s (cI.φ.onVertex s y) = cJ.φ.onVertex s (g.onVertex s y)
  rw [hg2, Language.Embedding.comp_apply, hg1, Language.Embedding.comp_apply, hψφ]

end GLPreScheme.TiledCode

/-- **Categoricity** (`text.md:114` "By the assumed categoricity, every object at an input level
is isomorphic to its presentation"): two objects of a categorical level are structurally
isomorphic. -/
theorem GLPreScheme.exists_structIso_of_categorical (P : GLPreScheme D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) (hcat : GLCategoricalAt D n L μ) (X Y : P.Object μ hμ) :
    ∃ φ : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hμ Y),
      P.IsStructIso X Y φ := by
  obtain ⟨f, hf⟩ := hcat _ _ (P.point hμ X) (P.point hμ Y) (P.uniform hμ X) (P.uniform hμ Y)
  exact ⟨f.toSystemArrow, ⟨f, rfl⟩, fun v => hf v.down⟩

/-- A chosen code of the tiled presentation of an index order. -/
noncomputable def GLPreScheme.tiledCode (P : GLPreScheme D n L) (T : PointedOrderTemplate D)
    (σ : ActiveLabel L ↪ ℕ) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (I : Type u)
    [LinearOrder I] (hI : #I = μ) (hpres : Prop116Presents T n L μ) : P.TiledCode T σ hμ I :=
  Classical.choice (P.exists_tiledCode T σ hμ I hI hpres)

/-- **The tiled term presentations of a pre-scheme** (Definition 5.2(2); `text.md:114`), from
the presentation and arrow clauses of Proposition 11.6 and categoricity, at the eligible levels
`μ ≥ b`. The template is `glTemplate T σ` with the finite supports `glFiniteSupport T σ`. -/
noncomputable def GLPreScheme.tiledTermPresentations (P : GLPreScheme D n L)
    (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ) (b : Cardinal.{u})
    (hpres : ∀ μ ∈ P.eligible, b ≤ μ → Prop116Presents T n L μ)
    (harr : ∀ μ ∈ P.eligible, ∀ ν ∈ P.eligible, b ≤ μ → b ≤ ν → Prop116Arrows T n L μ ν)
    (hcat : ∀ μ ∈ P.eligible, b ≤ μ → GLCategoricalAt D n L μ) : P.TermPresentations b where
  template := glTemplate T σ
  fs := glFiniteSupport T σ
  pres := fun {μ} hμ hb I _ _ _ hI => (P.tiledCode T σ hμ I hI (hpres μ hμ hb)).obj
  e := fun {μ} hμ hb I _ _ _ hI v => (P.tiledCode T σ hμ I hI (hpres μ hμ hb)).equiv v
  e_edge := fun {μ} hμ hb I _ _ _ hI {i j} h x =>
    (P.tiledCode T σ hμ I hI (hpres μ hμ hb)).equiv_edge h x
  arrow := fun {μ ν} hμ hν hbμ hbν I J _ _ _ _ _ _ hI hJ f =>
    (P.tiledCode T σ hμ I hI (hpres μ hμ hbμ)).exists_arrow
      (P.tiledCode T σ hν J hJ (hpres ν hν hbν)) (harr μ hμ ν hν hbμ hbν) hI hJ f
  onto := fun {μ} hμ hb X =>
    ⟨lvlOrder μ, inferInstance, inferInstance, inferInstance,
      mk_lvlOrder (P.eligible_infinite μ hμ),
      P.exists_structIso_of_categorical hμ (hcat μ hμ hb) _ X⟩


/-- **Proposition 11.7, term presentations** (`text.md:114`): "Proposition 11.6 supplies term
presentations and mixed presentation arrows before categoricity. By the assumed categoricity,
every object at an input level is isomorphic to its presentation." For a structural pre-scheme
`P` whose levels are categorical, Definition 5.2(2) holds at the eligible levels above the
threshold of Proposition 11.6. -/
theorem GLPreScheme.exists_termPresentations (K : AbstractElementaryClass.{u})
    [CategoricalInUnboundedlyMany K] (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (hls0 : lsNumber K ≤ D.lam0) {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (P : GLPreScheme D n L) (T : Set Cardinal.{u}) (hPT : P.eligible ⊆ T)
    (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ) :
    ∃ b : Cardinal.{u}, Nonempty (P.TermPresentations b) := by
  obtain ⟨Tm, μ0, hlev, harr⟩ := proposition_11_6 K D hD hD0 hls0 hL
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (ActiveLabel L)
  exact ⟨μ0, ⟨P.tiledTermPresentations Tm ⟨f, hf⟩ μ0
    (fun μ hμ hb => (hlev μ hb (P.eligible_infinite μ hμ)).1)
    (fun μ hμ ν hν hbμ hbν =>
      harr μ ν hbμ (P.eligible_infinite μ hμ) hbν (P.eligible_infinite ν hν))
    (fun μ hμ _ => hcat μ (hPT hμ))⟩⟩

end
end AEC
end

/-! ### From infra_11_7_diagrams_scheme -/
section
/-!
- result: Proposition 5.8, first route (used for Proposition 11.7, Stage B8): the working scheme
  with the stabilized diagrams
- source: source/openai-tex/build/sections/05-working-schemes.tex:464-469
- excerpt: "In this case take stabilization bounds and require enough smaller levels below the
  receiving level for the bounded arities in use." ... "Their stabilized equality is canonical,
  and comparisons at different arities commute with restriction: raise the cardinal beyond the
  stabilization thresholds for both arities and restrict an arrow implementing the longer
  comparison. Atomic diagrams are preserved by arrows." (`AEC/Section11/text.md:128`:) "Choose
  receiving levels which remain eligible, are strictly closed under the resulting arity bounds,
  and have sufficiently large smaller input levels below them for every bounded request."

**Organisation.**
- `RouteScheme.Receiving`: a class `R` of receiving levels inside the input levels: countable
  cofinality, and below each `μ ∈ R` and above the threshold `Theta σ` of each `σ < μ` an input
  level (`mid`). It also fixes, for each object `X` of a receiving level `μ`, one arrow
  `X → lift X` into an object of an input level `up μ ≥ Theta μ`.
- `Receiving.DEq`: equality of diagrams. Two lists have equal diagrams when their images in
  the fixed lifts have equal stabilized diagrams. For lists with fewer than `μ` entries this is
  equality of the stabilized diagrams of the lists themselves (`DEq_iff_scmp`); the lift is only
  there to give a meaning to lists that are not bounded at the level of their object.
- `Receiving.scheme`: the working scheme (Definition 5.2 without the package clauses) on the
  receiving levels, with a given term template.

**Fidelity.** Definition 5.2(3) speaks of diagrams of bounded lists only ("For each index set
of bounded cardinality there is an equivalence relation ... on the corresponding lists in all
eligible objects large enough for that index set"). `WorkingScheme.DiagramEq` is a relation on
lists of every length, required to be an equivalence relation respecting reindexing and
restriction, and `IsSaturated` quantifies over witnesses in objects of every level, where the
witnessing list need not be bounded. The fixed lift `X → lift X` extends the stabilized
comparison to all lists so that these clauses hold; on bounded lists nothing is changed. This is
a definition on lists about which the text asserts nothing; no hypothesis is added.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

namespace RouteScheme

/-- An input level above the threshold of `μ`. -/
noncomputable def upLevel (A : RouteScheme K S) (μ : Cardinal.{u}) : Cardinal.{u} :=
  Classical.choose (A.eligible_unbounded (A.Theta μ))

theorem upLevel_mem (A : RouteScheme K S) (μ : Cardinal.{u}) : A.upLevel μ ∈ A.eligible :=
  (Classical.choose_spec (A.eligible_unbounded (A.Theta μ))).2

theorem Theta_le_upLevel (A : RouteScheme K S) (μ : Cardinal.{u}) :
    A.Theta μ ≤ A.upLevel μ :=
  (Classical.choose_spec (A.eligible_unbounded (A.Theta μ))).1

/-- **Receiving levels** (`AEC/Section11/text.md:128`): levels of countable cofinality, with
input levels below them above every stabilization threshold, together with one fixed arrow from
every object of a receiving level into an object of a higher input level. -/
structure Receiving (A : RouteScheme K S) where
  R : Set Cardinal.{u}
  sub : R ⊆ A.eligible
  unbounded : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ R
  cof : ∀ μ ∈ R, Ordinal.cof μ.ord = ℵ₀
  mid : ∀ μ ∈ R, ∀ σ < μ, ∃ κ, ∃ _ : κ ∈ A.eligible, A.Theta σ ≤ κ ∧ κ < μ
  up : Cardinal.{u} → Cardinal.{u}
  up_mem : ∀ μ ∈ R, up μ ∈ A.eligible
  Theta_up : ∀ μ ∈ R, A.Theta μ ≤ up μ
  lift : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ R), A.Object μ (sub hμ) → A.Object (up μ) (up_mem μ hμ)
  liftArrow : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ R) (X : A.Object μ (sub hμ)),
    SystemArrow K S (A.asSystem (sub hμ) X) (A.asSystem (up_mem μ hμ) (lift hμ X))
  liftArrow_permitted : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ R) (X : A.Object μ (sub hμ)),
    A.permitted X (lift hμ X) (liftArrow hμ X)

/-- Receiving levels with chosen lifts, from a class of levels with the closure properties. -/
noncomputable def Receiving.ofLevels (A : RouteScheme K S) (R : Set Cardinal.{u})
    (hsub : R ⊆ A.eligible) (hunb : ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ R)
    (hcof : ∀ μ ∈ R, Ordinal.cof μ.ord = ℵ₀)
    (hmid : ∀ μ ∈ R, ∀ σ < μ, ∃ κ, ∃ _ : κ ∈ A.eligible, A.Theta σ ≤ κ ∧ κ < μ) :
    Receiving A where
  R := R
  sub := hsub
  unbounded := hunb
  cof := hcof
  mid := hmid
  up := A.upLevel
  up_mem := fun μ _ => A.upLevel_mem μ
  Theta_up := fun μ _ => A.Theta_le_upLevel μ
  lift := fun {μ} hμ X => Classical.choose (A.exists_up (hsub hμ) (A.upLevel_mem μ)
    ((A.le_Theta μ).trans (A.Theta_le_upLevel μ)) X)
  liftArrow := fun {μ} hμ X => Classical.choose (Classical.choose_spec
    (A.exists_up (hsub hμ) (A.upLevel_mem μ) ((A.le_Theta μ).trans (A.Theta_le_upLevel μ)) X))
  liftArrow_permitted := fun {μ} hμ X => Classical.choose_spec (Classical.choose_spec
    (A.exists_up (hsub hμ) (A.upLevel_mem μ) ((A.le_Theta μ).trans (A.Theta_le_upLevel μ)) X))

namespace Receiving

variable {A : RouteScheme K S} (E : Receiving A)

theorem Theta_lt {μ σ : Cardinal.{u}} (hμ : μ ∈ E.R) (hσ : σ < μ) : A.Theta σ < μ := by
  obtain ⟨κ, -, h₁, h₂⟩ := E.mid μ hμ σ hσ
  exact h₁.trans_lt h₂

/-- **Equality of diagrams**: equal stabilized diagrams of the images in the fixed lifts. -/
def DEq {α : Type u} {μ ν : Cardinal.{u}} (hμ : μ ∈ E.R) (hν : ν ∈ E.R)
    (X : A.Object μ (E.sub hμ)) (Y : A.Object ν (E.sub hν))
    (xs : α → Occurrence K S (A.asSystem (E.sub hμ) X))
    (ys : α → Occurrence K S (A.asSystem (E.sub hν) Y)) : Prop :=
  A.SCmp (E.lift hμ X) (E.lift hν Y) (fun a => (E.liftArrow hμ X).occImage (xs a))
    (fun a => (E.liftArrow hν Y).occImage (ys a))

section DEqLemmas

variable {α : Type u} {μ ν ρ : Cardinal.{u}}

/-- A list with fewer than `μ` entries in an object of a receiving level `μ` has the stabilized
diagram of its image in the lift. -/
theorem tame (hμ : μ ∈ E.R) (X : A.Object μ (E.sub hμ))
    (xs : α → Occurrence K S (A.asSystem (E.sub hμ) X)) (hw : #(Set.range xs) < μ) :
    A.SCmp X (E.lift hμ X) xs (fun a => (E.liftArrow hμ X).occImage (xs a)) :=
  SCmp.of_arrow _ (E.liftArrow_permitted hμ X) xs (E.Theta_lt hμ hw).le

/-- On bounded lists, equality of diagrams is equality of stabilized diagrams. -/
theorem DEq_iff_scmp (hμ : μ ∈ E.R) (hν : ν ∈ E.R) {X : A.Object μ (E.sub hμ)}
    {Y : A.Object ν (E.sub hν)} {xs : α → Occurrence K S (A.asSystem (E.sub hμ) X)}
    {ys : α → Occurrence K S (A.asSystem (E.sub hν) Y)} (hx : #(Set.range xs) < μ)
    (hy : #(Set.range ys) < ν) : E.DEq hμ hν X Y xs ys ↔ A.SCmp X Y xs ys :=
  ⟨fun h => (E.tame hμ X xs hx).trans (SCmp.trans h (E.tame hν Y ys hy).symm),
    fun h => (E.tame hμ X xs hx).symm.trans (h.trans (E.tame hν Y ys hy))⟩

theorem DEq.refl (hμ : μ ∈ E.R) (X : A.Object μ (E.sub hμ))
    (xs : α → Occurrence K S (A.asSystem (E.sub hμ) X)) : E.DEq hμ hμ X X xs xs := by
  refine ⟨E.up μ, E.up_mem μ hμ, (A.Theta_mono ?_).trans (E.Theta_up μ hμ), le_rfl, le_rfl,
    Cmp.refl _⟩
  rw [mk_range_comp_inj (E.liftArrow hμ X).occImage_injective xs]
  exact (Cardinal.mk_set_le _).trans (A.mk_occurrence_le (E.sub hμ) X)

theorem DEq.symm {hμ : μ ∈ E.R} {hν : ν ∈ E.R} {X : A.Object μ (E.sub hμ)}
    {Y : A.Object ν (E.sub hν)} {xs : α → Occurrence K S (A.asSystem (E.sub hμ) X)}
    {ys : α → Occurrence K S (A.asSystem (E.sub hν) Y)} (h : E.DEq hμ hν X Y xs ys) :
    E.DEq hν hμ Y X ys xs :=
  SCmp.symm h

theorem DEq.trans {hμ : μ ∈ E.R} {hν : ν ∈ E.R} {hρ : ρ ∈ E.R} {X : A.Object μ (E.sub hμ)}
    {Y : A.Object ν (E.sub hν)} {Z : A.Object ρ (E.sub hρ)}
    {xs : α → Occurrence K S (A.asSystem (E.sub hμ) X)}
    {ys : α → Occurrence K S (A.asSystem (E.sub hν) Y)}
    {zs : α → Occurrence K S (A.asSystem (E.sub hρ) Z)} (h₁ : E.DEq hμ hν X Y xs ys)
    (h₂ : E.DEq hν hρ Y Z ys zs) : E.DEq hμ hρ X Z xs zs :=
  SCmp.trans h₁ h₂

theorem DEq.of_isEmpty [IsEmpty α] (hμ : μ ∈ E.R) (hν : ν ∈ E.R) (X : A.Object μ (E.sub hμ))
    (Y : A.Object ν (E.sub hν)) (xs : α → Occurrence K S (A.asSystem (E.sub hμ) X))
    (ys : α → Occurrence K S (A.asSystem (E.sub hν) Y)) : E.DEq hμ hν X Y xs ys := by
  have h0 : ∀ τ : Cardinal.{u},
      A.Theta #(Set.range (fun a => (E.liftArrow hμ X).occImage (xs a))) ≤ A.Theta τ := by
    intro τ
    refine A.Theta_mono ?_
    exact Cardinal.mk_range_le.trans ((Cardinal.mk_eq_zero α).le.trans zero_le)
  rcases le_total (E.up μ) (E.up ν) with h | h
  · exact ⟨E.up μ, E.up_mem μ hμ, (h0 μ).trans (E.Theta_up μ hμ), le_rfl, h,
      Cmp.of_isEmpty _ le_rfl h _ _⟩
  · exact ⟨E.up ν, E.up_mem ν hν, (h0 ν).trans (E.Theta_up ν hν), h, le_rfl,
      Cmp.of_isEmpty _ h le_rfl _ _⟩

/-- Arrows preserve the diagrams of lists bounded at both levels. -/
theorem DEq.of_arrow (hμ : μ ∈ E.R) (hν : ν ∈ E.R) {X : A.Object μ (E.sub hμ)}
    {Y : A.Object ν (E.sub hν)}
    (f : SystemArrow K S (A.asSystem (E.sub hμ) X) (A.asSystem (E.sub hν) Y))
    (hf : A.permitted X Y f) (xs : α → Occurrence K S (A.asSystem (E.sub hμ) X))
    (hαμ : #α < μ) (hαν : #α < ν) : E.DEq hμ hν X Y xs (fun a => f.occImage (xs a)) :=
  (E.DEq_iff_scmp hμ hν (Cardinal.mk_range_le.trans_lt hαμ)
    (Cardinal.mk_range_le.trans_lt hαν)).mpr
    (SCmp.of_arrow f hf xs (E.Theta_lt hμ (Cardinal.mk_range_le.trans_lt hαμ)).le)

theorem DEq.reindex {hμ : μ ∈ E.R} {hν : ν ∈ E.R} {X : A.Object μ (E.sub hμ)}
    {Y : A.Object ν (E.sub hν)} {xs : α → Occurrence K S (A.asSystem (E.sub hμ) X)}
    {ys : α → Occurrence K S (A.asSystem (E.sub hν) Y)} (h : E.DEq hμ hν X Y xs ys)
    {β : Type u} (r : β → α) : E.DEq hμ hν X Y (fun b => xs (r b)) (fun b => ys (r b)) :=
  SCmp.reindex h r

/-- **Homogeneity** (Definition 5.2(3)): at a receiving level, two bounded lists have equal
diagrams exactly when an arrow that is bijective at every vertex carries one to the other. -/
theorem DEq_iff_iso (hμ : μ ∈ E.R) {X Y : A.Object μ (E.sub hμ)}
    (xs : α → Occurrence K S (A.asSystem (E.sub hμ) X))
    (ys : α → Occurrence K S (A.asSystem (E.sub hμ) Y)) (hα : #α < μ) :
    E.DEq hμ hμ X Y xs ys ↔
      ∃ f : SystemArrow K S (A.asSystem (E.sub hμ) X) (A.asSystem (E.sub hμ) Y),
        (A.permitted X Y f ∧ ∀ v, Function.Bijective (f.onVertex v)) ∧
        ∀ a, ys a = f.occImage (xs a) := by
  have hx : #(Set.range xs) < μ := Cardinal.mk_range_le.trans_lt hα
  have hy : #(Set.range ys) < μ := Cardinal.mk_range_le.trans_lt hα
  refine ⟨fun h => ?_, ?_⟩
  · have hs : A.SCmp X Y xs ys := (E.DEq_iff_scmp hμ hμ hx hy).mp h
    let M₀ : Set (Occurrence K S (A.asSystem (E.sub hμ) X) ×
        Occurrence K S (A.asSystem (E.sub hμ) Y)) := Set.range (fun a => (xs a, ys a))
    have hM₀ : A.Match X Y M₀ := by
      refine ⟨Cardinal.mk_range_le.trans_lt hα, ?_⟩
      choose sec hsec using fun p : M₀ => p.2
      have c : A.SCmp X Y (fun p : M₀ => xs (sec p)) (fun p : M₀ => ys (sec p)) :=
        hs.reindex sec
      have e1 : (fun p : M₀ => xs (sec p)) = fun p : M₀ => p.1.1 :=
        funext fun p => congrArg Prod.fst (hsec p)
      have e2 : (fun p : M₀ => ys (sec p)) = fun p : M₀ => p.1.2 :=
        funext fun p => congrArg Prod.snd (hsec p)
      rw [e1, e2] at c
      exact c
    obtain ⟨F, hF, hbij, hmatch⟩ := exists_iso_of_match (E.cof μ hμ) (E.mid μ hμ) hM₀
    exact ⟨F, ⟨hF, hbij⟩, fun a => (hmatch (xs a, ys a) ⟨a, rfl⟩).symm⟩
  · rintro ⟨f, ⟨hf, -⟩, hfy⟩
    obtain rfl : ys = fun a => f.occImage (xs a) := funext hfy
    exact DEq.of_arrow E hμ hμ f hf xs hα hα

/-- **The number of diagrams at a fixed arity is bounded independently of the level**
(Definition 5.2(3)): the lists are moved by arrows to one input level above the orbit
threshold. -/
theorem count_bound (α : Type u) :
    ∃ B : Cardinal.{u}, ∀ {ι : Type u} (μ : ι → Cardinal.{u}) (hμ : ∀ i, μ i ∈ E.R)
      (X : ∀ i, A.Object (μ i) (E.sub (hμ i)))
      (xs : ∀ i, α → Occurrence K S (A.asSystem (E.sub (hμ i)) (X i))),
      (∀ i, #α < μ i) →
      (∀ i j, i ≠ j → ¬ E.DEq (hμ i) (hμ j) (X i) (X j) (xs i) (xs j)) → #ι ≤ B := by
  obtain ⟨b, B, hB⟩ := A.orb α
  refine ⟨B, fun {ι} μ hμ X xs hα hdist => ?_⟩
  obtain ⟨lam, hlam, hlamE⟩ := A.eligible_unbounded (b ⊔ A.Theta #α ⊔ ⨆ i, μ i)
  have hμlam : ∀ i, μ i ≤ lam := fun i =>
    (le_ciSup (f := μ) bddAbove_of_small i).trans (le_sup_right.trans hlam)
  have hΘlam : A.Theta #α ≤ lam := (le_sup_right.trans le_sup_left).trans hlam
  choose Z u hu using fun i => A.exists_up (E.sub (hμ i)) hlamE (hμlam i) (X i)
  refine hB hlamE ((le_sup_left.trans le_sup_left).trans hlam) Z
    (fun i a => (u i).occImage (xs i a)) ?_
  rintro i j hij ⟨f, hf, hfz⟩
  apply hdist i j hij
  have wi : ∀ i, #(Set.range (xs i)) < μ i := fun i => Cardinal.mk_range_le.trans_lt (hα i)
  rw [E.DEq_iff_scmp (hμ i) (hμ j) (wi i) (wi j)]
  have s1 : ∀ i, A.SCmp (X i) (Z i) (xs i) (fun a => (u i).occImage (xs i a)) := fun i =>
    SCmp.of_arrow (u i) (hu i) (xs i) (E.Theta_lt (hμ i) (wi i)).le
  have s2 : A.SCmp (Z i) (Z j) (fun a => (u i).occImage (xs i a))
      (fun a => f.occImage ((u i).occImage (xs i a))) :=
    SCmp.of_arrow f hf _ ((A.Theta_mono Cardinal.mk_range_le).trans hΘlam)
  have e : (fun a => f.occImage ((u i).occImage (xs i a))) = fun a => (u j).occImage (xs j a) :=
    funext fun a => (hfz a).symm
  rw [e] at s2
  exact (s1 i).trans (s2.trans (s1 j).symm)

end DEqLemmas

/-- **The working scheme of the first route** on the receiving levels: the objects and arrows
of the input scheme, structural isomorphisms the arrows that are bijective at every vertex, and
the stabilized diagrams. -/
noncomputable def scheme (F : TermTemplate K S) : WorkingScheme K S where
  eligible := E.R
  eligible_unbounded := E.unbounded
  eligible_infinite := fun μ hμ => A.eligible_infinite μ (E.sub hμ)
  Object := fun μ hμ => A.Object μ (E.sub hμ)
  asSystem := fun {μ} hμ X => A.asSystem (E.sub hμ) X
  vertex_card := fun {μ} hμ X v => A.vertex_card (E.sub hμ) X v
  template := F
  permitted := fun {μ ν} {hμ} {hν} X Y f => A.permitted X Y f
  IsStructIso := fun {μ} {hμ} X Y f => A.permitted X Y f ∧ ∀ v, Function.Bijective (f.onVertex v)
  isStructIso_bijective := fun {μ} {hμ} X Y f h => h.2
  isStructIso_refl := fun {μ} {hμ} X => ⟨A.permitted_refl X, fun _ => Function.bijective_id⟩
  structural_iso := fun {μ} {hμ} X Y f h => h.1
  comp := fun {μ ν ρ} {hμ} {hν} {hρ} {X} {Y} {Z} f g hf hg => A.comp f g hf hg
  coherent := fun {μ ν ρ} {hμ} {hν} {hρ} {X} {Y} {Z} xy xz yz hxz hyz h =>
    A.coherent xy xz yz hxz hyz h
  DiagramEq := fun {α μ ν} {hμ} {hν} X Y xs ys => E.DEq hμ hν X Y xs ys
  diagram_refl := fun {α μ} {hμ} X xs => DEq.refl E hμ X xs
  diagram_symm := fun {α μ ν} {hμ} {hν} X Y xs ys h => DEq.symm E h
  diagram_trans := fun {α μ ν ρ} {hμ} {hν} {hρ} X Y Z xs ys zs h₁ h₂ => DEq.trans E h₁ h₂
  diagram_empty := fun {μ ν} {hμ} {hν} X Y => DEq.of_isEmpty E hμ hν X Y _ _
  diagram_preserved := fun {α μ ν} {hμ} {hν} X Y f hf xs hαμ hαν =>
    DEq.of_arrow E hμ hν f hf xs hαμ hαν
  diagram_reindex := fun {α β μ ν} {hμ} {hν} X Y e xs ys =>
    ⟨fun h => DEq.reindex E h e.symm, fun h => by
      have h' := DEq.reindex E h e
      simpa only [Equiv.symm_apply_apply] using h'⟩
  diagram_restrict := fun {α β μ ν} {hμ} {hν} X Y xs ys xs' ys' h =>
    ⟨DEq.reindex E h Sum.inl, DEq.reindex E h Sum.inr⟩
  diagram_iso := fun {α μ} {hμ} X Y xs ys hα => E.DEq_iff_iso hμ xs ys hα
  diagram_count_bound := fun α => E.count_bound α

/-- Mixed downward closure of the scheme of the first route is that of its input. -/
theorem scheme_mixedDownward (F : TermTemplate K S) : HasMixedDownward (E.scheme F) where
  downward := fun {μ ν} hμ hν X ι occ hνμ hι => A.down (E.sub hμ) (E.sub hν) X ι occ hνμ hι

end Receiving

end RouteScheme

end
end AEC
end

/-! ### From infra_11_7_downward -/
section
/-!
- result: Proposition 11.7, mixed downward closure (Stage B7), and the reversal input for
  the pre-scheme
- source: source/openai-tex/build/sections/11-geometric-systems.tex:438-447
- excerpt: "Mixed Löwenheim–Skolem closure also has the required form. In a presentation,
  close the supports of a prescribed small set under finitely many intermediate and exterior
  positions in every tile and buffer, repeat countably many times, and pad each order to the
  chosen smaller eligible size. The resulting dense endpoint-free suborders give a small
  presentation containing the set. The initial pointed order is retained in full. Its
  inclusion is an arrow by Proposition 11.6. Transport through a presentation of an arbitrary
  large object gives mixed containment; coherence supplies comparisons between such
  subobjects."

**Organisation.**
- `exists_dense_suborder`, `TiledOrders.exists_small_embedding`
  (`infra_11_7_downward_order.lean`): the closure and padding in every tile and buffer.
- `infra_11_7_downward_presentation`: "The resulting dense endpoint-free suborders give a
  small presentation containing the set ... Its inclusion is an arrow by Proposition 11.6."
  No categoricity is used.
- `infra_11_7_downward_system`: "Transport through a presentation of an arbitrary large
  object gives mixed containment", for pointed uniform systems. Categoricity is used at the
  large level only, to identify the object with a presentation (`text.md:114`).
- `GLPreScheme.mixed_downward`: the clause `HasMixedDownward.downward` of Definition 5.2(2)
  for the objects and permitted arrows of the pre-scheme. The small presentation is realized
  by an object code through `GLPreScheme.realize`.
- `GLPreScheme.reversal_on`: `infra_11_7_reversal_on` for objects and permitted arrows of the
  pre-scheme, the reversal input of the first route of Proposition 5.8.

**Fidelity.**
- The set of `ν` occurrences is first written by terms; the prescribed positions are the
  finitely many support positions of each term (`text.md:122` "the supports of a prescribed
  small set").
- The text closes first and pads afterwards; `exists_dense_suborder` pads the prescribed set
  to size `ν` first and then closes `ω` times, which gives the same suborder property.
- "coherence supplies comparisons between such subobjects" is not part of the downward clause
  of Definition 5.2. It is `GLPreScheme.comparison` and `GLPreScheme.common_section` in
  `infra_11_7_downward_common.lean`, from `GLPreScheme.coherent` (Lemma 11.5).
- The threshold `b` is the one of Proposition 11.6 and Lemma 11.5 (`TiledFacts`); the levels
  of a pre-scheme are only known to be infinite, so it cannot be dropped. Both levels are
  above it since `b ≤ ν ≤ μ`.
- No hypothesis beyond categoricity on a class containing the levels of the pre-scheme is
  used; no closure property of the levels is needed for this clause.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
  {n : ℕ} {L : Set (Finset (Fin n))}

/-- **A small presentation inside a presentation** (`text.md:122`). Given `ν` elements of a
system presented over tiled orders at `μ ≥ ν`, there are tiled suborders at `ν` whose
presentation maps into the given one by the arrow of Proposition 11.6(2), and whose image
contains the given elements. -/
theorem infra_11_7_downward_presentation (T : PointedOrderTemplate D)
    {σ : ActiveLabel L ↪ ℕ} {μ ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (hνμ : ν ≤ μ)
    (hpres : Prop116Presents T n L ν) (hmaps : Prop116Arrows T n L ν μ)
    (d : TiledOrders T.J₀ σ) (hd : d.IsAt μ)
    {Z : GeometricSystem K n L} {PZ : Z.IsPointed D} (pZ : TiledPresentation T d PZ)
    {χ : Type u} (zs : χ → Σ s, (Z.vertex s).carrier) (hχ : #χ ≤ ν) :
    ∃ (d' : TiledOrders T.J₀ σ) (e : TiledOrders.Embedding d' d), d'.IsAt ν ∧
      ∃ (W : GeometricSystem K n L) (PW : W.IsPointed D) (pW : TiledPresentation T d' PW)
        (f : PointedSystemMap PW PZ),
        W.UniformAt ν ∧ (∀ s, Model.card (W.vertex s) = ν) ∧
        (∀ s (x : (W.vertex s).carrier),
          pZ.iso s (f.onVertex s x) = T.E.map (e.vertexMap s) (pW.iso s x)) ∧
        ∀ j, ∃ w : (W.vertex (zs j).1).carrier, f.onVertex (zs j).1 w = (zs j).2 := by
  classical
  choose terms hterms using fun j => T.E.realize_surjective (pZ.iso (zs j).1 (zs j).2)
  let Args := Σ j : χ, Fin (T.E.arity (terms j).label)
  have hargs : #Args ≤ ν := by
    let f : Args → χ × ULift.{u} ℕ := fun p => (p.1, ⟨p.2.val⟩)
    have hf : Function.Injective f := by
      rintro ⟨i, k⟩ ⟨j, l⟩ h
      have hij : i = j := congrArg Prod.fst h
      subst j
      have hkl : k = l := Fin.ext (congrArg (fun p => p.2.down) h)
      subst l
      rfl
    calc
      #Args ≤ #(χ × ULift.{u} ℕ) := Cardinal.mk_le_of_injective hf
      _ = #χ * ℵ₀ := by simp
      _ ≤ ν * ν := mul_le_mul' hχ hν
      _ = ν := Cardinal.mul_eq_self hν
  obtain ⟨d', e, hd', hcover⟩ :=
    TiledOrders.exists_small_embedding hν hνμ d hd
      (fun p : Args => ((terms p.1).pos p.2).val) hargs
  obtain ⟨W, PW, hW, hcard, ⟨pW⟩⟩ := hpres σ d' hd'
  obtain ⟨f, hf⟩ := hmaps σ d' d hd' hd W Z PW PZ pW pZ e
  refine ⟨d', e, hd', W, PW, pW, f, hW, hcard, hf, fun j => ?_⟩
  have hpos : ∀ k, (terms j).pos k ∈ Set.range (e.vertexMap (zs j).1) := by
    intro k
    obtain ⟨q, hq⟩ := hcover ⟨j, k⟩
    have hret : d'.Retained (zs j).1 q := by
      intro i hi
      apply ((terms j).pos k).property i
      rw [← hq, e.tileOf_posMap]
      exact hi
    exact ⟨⟨q, hret⟩, Subtype.ext hq⟩
  choose pos hpos using hpos
  have hinc : StrictMono pos := by
    intro k l hkl
    apply (e.vertexMap (zs j).1).lt_iff_lt.mp
    rw [hpos, hpos]
    exact (terms j).increasing hkl
  let t := EMTerm.mk (terms j).label pos hinc
  refine ⟨(pW.iso (zs j).1).symm (T.E.realize t), ?_⟩
  apply (pZ.iso (zs j).1).injective
  rw [hf, FirstOrder.Language.Equiv.apply_symm_apply, T.E.realize_map]
  have ht : EMTerm.mk t.label ((e.vertexMap (zs j).1) ∘ t.pos)
      ((e.vertexMap (zs j).1).strictMono.comp t.increasing) = terms j :=
    EMTerm.ext_of_label_eq rfl (fun k => hpos k)
  rw [ht, hterms]

/-- **Mixed containment for pointed systems** (`text.md:122`: "Transport through a
presentation of an arbitrary large object gives mixed containment"). At a categorical level
`μ`, any `ν` elements of a pointed uniform system lie in the image of an arrow of `G_L` from
a tiled presentation at `ν`, for `b ≤ ν ≤ μ`. -/
theorem infra_11_7_downward_system [CategoricalInUnboundedlyMany K] (hD : D.ProductAxioms)
    (hls : lsNumber K ≤ D.lam0) {T : PointedOrderTemplate D} {b : Cardinal.{u}}
    (hT : TiledFacts T n L b) (σ : ActiveLabel L ↪ ℕ) {μ ν : Cardinal.{u}}
    (hbν : b ≤ ν) (hνμ : ν ≤ μ) (cat : GLCategoricalAt D n L μ)
    {X : GeometricSystem K n L} (PX : X.IsPointed D) (hX : X.UniformAt μ)
    {χ : Type u} (xs : χ → Σ s, (X.vertex s).carrier) (hχ : #χ ≤ ν) :
    ∃ (d' : TiledOrders T.J₀ σ) (W : GeometricSystem K n L) (PW : W.IsPointed D)
      (_ : TiledPresentation T d' PW) (g : PointedSystemMap PW PX),
      d'.IsAt ν ∧ W.UniformAt ν ∧ (∀ s, Model.card (W.vertex s) = ν) ∧
      ∀ j, ∃ w : (W.vertex (xs j).1).carrier, g.onVertex (xs j).1 w = (xs j).2 := by
  have hinfν : ℵ₀ ≤ ν := hT.inf.trans hbν
  have hbμ : b ≤ μ := hbν.trans hνμ
  obtain ⟨I, inst, hdense, hmin, hmax, hcard, -⟩ := infra_11_6_strips μ (hT.inf.trans hbμ)
  let d : TiledOrders T.J₀ σ := ⟨fun _ => I, fun _ => I, fun _ => inst, fun _ => inst⟩
  have hd : d.IsAt μ :=
    ⟨fun _ => ⟨hdense, hmin, hmax, hcard⟩, fun _ => ⟨hdense, hmin, hmax, hcard⟩⟩
  obtain ⟨Z, PZ, hZ, -, ⟨pZ⟩⟩ := hT.presents μ hbμ σ d hd
  obtain ⟨ψ, hψ⟩ := cat X Z PX PZ hX hZ
  obtain ⟨ψ', -, hψ'ψ, -⟩ :=
    ψ.exists_inverse_iso hD hls (hX.largeVertices (hT.lam.trans hbμ)) hψ
  obtain ⟨d', e, hd', W, PW, pW, f, hW, hWcard, -, hcov⟩ :=
    infra_11_7_downward_presentation T hinfν hνμ (hT.presents ν hbν)
      (hT.arrows ν μ hbν hbμ) d hd pZ (ψ.mapTuple xs) hχ
  refine ⟨d', W, PW, pW, PointedSystemMap.compAt (hT.comp ν hbν) hW f ψ', hd', hW, hWcard,
    fun j => ?_⟩
  obtain ⟨w, hw⟩ := hcov j
  have hw' : f.onVertex (xs j).1 w = ψ.onVertex (xs j).1 (xs j).2 := hw
  exact ⟨w, (PointedSystemMap.compAt_apply (hT.comp ν hbν) hW f ψ' (xs j).1 w).trans
    ((congrArg (ψ'.onVertex (xs j).1) hw').trans (hψ'ψ (xs j).1 (xs j).2))⟩

/-- **Mixed downward closure** (Definition 5.2(2), `HasMixedDownward.downward`; Proposition
11.7, `text.md:122`). Above one threshold, at most `ν` occurrences in an object of level `μ`
lie in the image of a permitted arrow from an object of level `ν ≤ μ`. -/
theorem GLPreScheme.mixed_downward (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (T : Set Cardinal.{u}) (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ)
    (P : GLPreScheme D n L) (hPT : P.eligible ⊆ T) :
    ∃ b : Cardinal.{u}, ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hν : ν ∈ P.eligible)
      (X : P.Object μ hμ) (ι : Type u)
      (occ : ι → Occurrence K (glShape n) (P.asSystem hμ X)),
      b ≤ ν → ν ≤ μ → #ι ≤ ν →
      ∃ Y : P.Object ν hν, ∃ f : SystemArrow K (glShape n) (P.asSystem hν Y) (P.asSystem hμ X),
        P.permitted Y X f ∧ ∀ i, ∃ y : Occurrence K (glShape n) (P.asSystem hν Y),
          occ i = ⟨y.1, f.onVertex y.1 y.2⟩ := by
  obtain ⟨E, b, hE⟩ := exists_tiledFacts K D hD hD0 hls0 hL
  obtain ⟨labels, hlabels⟩ := Countable.exists_injective_nat (ActiveLabel L)
  let σ : ActiveLabel L ↪ ℕ := ⟨labels, hlabels⟩
  refine ⟨b, fun {μ ν} hμ hν X ι occ hbν hνμ hι => ?_⟩
  obtain ⟨d', W, PW, pW, g, -, hW, -, hcov⟩ :=
    infra_11_7_downward_system hD hls0 hE σ hbν hνμ (hcat μ (hPT hμ)) (P.point hμ X)
      (P.uniform hμ X)
      (fun i => (⟨(occ i).1.down, (occ i).2⟩ : Σ s, ((P.face hμ X).vertex s).carrier)) hι
  obtain ⟨Y, φ, hφ, bij, onto⟩ := P.realize ν hν W PW hW
  obtain ⟨φ', bij', onto', hφ'φ, -⟩ := φ.exists_inverse bij onto
  have hφ' : φ'.IsPointed (P.point hν Y) PW :=
    GeometricArrow.isPointed_of_leftInverse hφ hφ'φ
  obtain ⟨h, hh⟩ := PointedSystemMap.exists_iso_comp φ' hφ' bij' onto' g
  refine ⟨Y, h.toSystemArrow, ⟨h, rfl⟩, fun i => ?_⟩
  obtain ⟨w, hw⟩ := hcov i
  refine ⟨⟨(occ i).1, φ.onVertex (occ i).1.down w⟩, Sigma.ext rfl (heq_of_eq ?_)⟩
  change (occ i).2 = h.onVertex (occ i).1.down (φ.onVertex (occ i).1.down w)
  rw [hh]
  change (occ i).2 = g.onVertex (occ i).1.down
    (φ'.onVertex (occ i).1.down (φ.onVertex (occ i).1.down w))
  rw [hφ'φ]
  exact hw.symm

/-- **Eventual reversal for the pre-scheme** (Proposition 5.8, first route,
`AEC/Section5/text.md:122`: "at all sufficiently large eligible levels, the relation of being
sent to another list by an arrow is reversible on lists of cardinality at most σ";
`AEC/Section11/text.md:120`, `124`). Above one threshold depending on `σ`, every permitted
arrow between two objects of a level is undone on every list of at most `σ` occurrences by a
permitted arrow back. This is `infra_11_7_reversal_on` read through `GLPreScheme.permitted`. -/
theorem GLPreScheme.reversal_on (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (T : Set Cardinal.{u}) (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ)
    (P : GLPreScheme D n L) (hPT : P.eligible ⊆ T) (σ : Cardinal.{u}) :
    ∃ b : Cardinal.{u}, ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible), b ≤ μ →
      ∀ (X Y : P.Object μ hμ)
        (f : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hμ Y)),
        P.permitted X Y f →
        ∀ (ι : Type u) (xs : ι → Occurrence K (glShape n) (P.asSystem hμ X)), #ι ≤ σ →
          ∃ g : SystemArrow K (glShape n) (P.asSystem hμ Y) (P.asSystem hμ X),
            P.permitted Y X g ∧
            ∀ i, g.onVertex (xs i).1 (f.onVertex (xs i).1 (xs i).2) = (xs i).2 := by
  obtain ⟨b, hb⟩ := infra_11_7_reversal_on K D hD hD0 hls0 hL T hcat σ
  refine ⟨b, fun {μ} hμ hbμ X Y f hf ι xs hι => ?_⟩
  obtain ⟨f', rfl⟩ := hf
  obtain ⟨g, hg⟩ := hb μ (hPT hμ) hbμ ι hι (P.face hμ X) (P.face hμ Y) (P.point hμ X)
    (P.point hμ Y) (P.uniform hμ X) (P.uniform hμ Y) f'
    (fun i => (⟨(xs i).1.down, (xs i).2⟩ : Σ s, ((P.face hμ X).vertex s).carrier))
  refine ⟨g.toSystemArrow, ⟨g, rfl⟩, fun i => ?_⟩
  have h := congrFun hg i
  exact eq_of_heq (Sigma.mk.inj h).2

end
end AEC
end

/-! ### From infra_11_7_template_arrows -/
section
/-!
- result: Proposition 11.7, term presentations (Stage B3): substitution arrows on term lists
- source: source/openai-tex/build/sections/11-geometric-systems.tex:480-482
- clause: Definition 5.2(3) (`AEC/Section5/text.md`): "On term lists diagrams are natural: they
  depend only on labels and the order and equality pattern of all positions used, including in
  comparisons between eligible levels."

Consequences of the fields of `GLPreScheme.TermPresentations` alone (no further property of the
tiled template is used):

* `TermPresentations.arrow_realize`, `exists_arrow_realize`: the substitution arrow of an order
  embedding `f : I ↪o J` sends the term `label(p)` of `pres I` to the term `label(f ∘ p)` of
  `pres J`.
* `TermPresentations.exists_iso_arrow`: an order isomorphism induces a structural isomorphism of
  the presentations, acting on terms in the same way.
* `TermPresentations.arrow_unique`, `arrow_refl`, `arrow_comp`: substitution arrows are determined
  by the order embedding, and are functorial.
* `TermPresentations.exists_amalgam_square`: order amalgamation of two embeddings `X ↪o I`,
  `X ↪o J` of well-orders yields a commuting square of permitted substitution arrows.
* `TermPresentations.exists_amalgam_arrows`: for well-orders `I`, `J` of eligible sizes `μ`, `ν`
  and an order embedding `ρ` of a set `U ⊆ I` into `J`, there are a well-order `Lw` of size
  `max μ ν` and permitted arrows `pres I → pres Lw ← pres J` that send a term on positions in
  `U` and its `ρ`-substitute to the same element.
* `TermPresentations.natural_of_preserved`: the naturality clause of `TermPresentationData`, for
  any relation between lists of occurrences that is symmetric, transitive and preserved by
  permitted arrows on lists bounded at both levels.

**Proof notes (Dec 14).** For a working scheme `W` whose levels are a class `El ⊆ P.eligible`
of levels `≥ b`, with `W.Object μ hμ = P.Object μ (hEl hμ)`, `W.asSystem`, `W.permitted`,
`W.IsStructIso` those of `P` and `W.template = Tp.template` (definitionally), the fields of
`TermPresentationData W` are `Tp.fs`, `Tp.pres (hEl hμ) (hElb μ hμ)`, `Tp.e`, `Tp.e_edge`,
`Tp.arrow`, `Tp.onto`, and `natural` is `Tp.natural_of_preserved El hEl hElb` applied to
`W.DiagramEq`, `W.diagram_symm`, `W.diagram_trans`, `W.diagram_preserved`. This was checked
against a scheme of that form (not kept in the repository, since the diagram fields of that
scheme are Stage B8). The class `El` needs no closure property: `max μ ν` is `μ` or `ν`.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}


namespace GLPreScheme.TermPresentations

variable {D : MinimalTypeData K} {n : ℕ} {L : Set (Finset (Fin n))} {P : GLPreScheme D n L}
  {b : Cardinal.{u}}


/-- **Order amalgamation** (`text.md:128`). For well-orders `I`, `J` of eligible sizes `μ`, `ν`
and an order embedding `ρ` of a set `U` of positions of `I` into `J`, there are a well-order `Lw`
of size `κ = max μ ν`, order embeddings `F : I ↪o Lw`, `H : J ↪o Lw` agreeing through `ρ`, and
their permitted substitution arrows `pres I → pres Lw ← pres J`, which send a term on positions
in `U` and its `ρ`-substitute to the same element of `pres Lw`. -/
theorem exists_amalgam_arrows (Tp : P.TermPresentations b) {μ ν κ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) (hν : ν ∈ P.eligible) (hκ : κ ∈ P.eligible) (hbμ : b ≤ μ)
    (hbν : b ≤ ν) (hbκ : b ≤ κ) (hκmax : κ = max μ ν) (I J : Type u) [LinearOrder I]
    [WellFoundedLT I] [Nonempty I] [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I = μ)
    (hJ : #J = ν) (U : Set I) (ρ : ↥U ↪o J) :
    ∃ (Lw : Type u) (_ : LinearOrder Lw) (_ : WellFoundedLT Lw) (_ : Nonempty Lw)
      (hLw : #Lw = κ) (F : I ↪o Lw) (H : J ↪o Lw)
      (arrF : SystemArrow K (glShape n) (P.asSystem hμ (Tp.pres hμ hbμ I hI))
        (P.asSystem hκ (Tp.pres hκ hbκ Lw hLw)))
      (arrH : SystemArrow K (glShape n) (P.asSystem hν (Tp.pres hν hbν J hJ))
        (P.asSystem hκ (Tp.pres hκ hbκ Lw hLw))),
      (∀ x : ↥U, F x = H (ρ x)) ∧
      P.permitted (Tp.pres hμ hbμ I hI) (Tp.pres hκ hbκ Lw hLw) arrF ∧
      P.permitted (Tp.pres hν hbν J hJ) (Tp.pres hκ hbκ Lw hLw) arrH ∧
      (∀ v x, arrF.onVertex v (Tp.e hμ hbμ I hI v x) =
        Tp.e hκ hbκ Lw hLw v ((Tp.template.onOrder F).onVertex v x)) ∧
      (∀ v x, arrH.onVertex v (Tp.e hν hbν J hJ v x) =
        Tp.e hκ hbκ Lw hLw v ((Tp.template.onOrder H).onVertex v x)) ∧
      ∀ v (t : EMTerm (Tp.fs.Lab v) (Tp.fs.arity v) I) (hU : ∀ a, t.pos a ∈ U),
        arrF.onVertex v (Tp.e hμ hbμ I hI v (Tp.fs.realize v t)) =
          arrH.onVertex v (Tp.e hν hbν J hJ v (Tp.fs.realize v
            ⟨t.label, fun a => ρ ⟨t.pos a, hU a⟩,
              fun _ _ h => ρ.strictMono (t.increasing h)⟩)) := by
  have hIinf : ℵ₀ ≤ #I := hI ▸ P.eligible_infinite μ hμ
  obtain ⟨Lw, linL, wfL, neL, F, H, hcard, hFH⟩ :=
    exists_wellOrder_amalgam_card (OrderEmbedding.subtype (fun x : I => x ∈ U)) ρ hIinf
  have hLw : #Lw = κ := by rw [hcard, hI, hJ, hκmax]
  obtain ⟨arrF, hF, hFe⟩ := Tp.arrow hμ hκ hbμ hbκ I Lw hI hLw F
  obtain ⟨arrH, hH, hHe⟩ := Tp.arrow hν hκ hbν hbκ J Lw hJ hLw H
  refine ⟨Lw, linL, wfL, neL, hLw, F, H, arrF, arrH, hFH, hF, hH, hFe, hHe, fun v t hU => ?_⟩
  rw [hFe, hHe, Tp.fs.realize_map, Tp.fs.realize_map]
  congr 2
  exact EMTerm.ext_of_label_eq rfl (fun a => hFH ⟨t.pos a, hU a⟩)

/-- **Naturality of term lists** (Definition 5.2(3); `text.md:128` "Order embeddings and order
amalgamation make the diagrams natural on term tuples"). Let `DEq` be a relation between lists
of occurrences in objects of the levels of a class `El` of eligible levels `≥ b`, which is
symmetric, transitive, and preserved by permitted arrows on lists bounded at both levels
(`WorkingScheme.diagram_symm`, `diagram_trans`, `diagram_preserved`). Then a term list on `I` and
the same labels on positions moved by an order embedding `ρ` of a set `U ⊇` all positions used
into `J` are `DEq`-related: this is the `natural` field of `TermPresentationData`. -/
theorem natural_of_preserved (Tp : P.TermPresentations b) (El : Set Cardinal.{u})
    (hEl : El ⊆ P.eligible) (hElb : ∀ μ ∈ El, b ≤ μ)
    (DEq : ∀ {α : Type u} {μ ν : Cardinal.{u}} (hμ : μ ∈ El) (hν : ν ∈ El)
      (X : P.Object μ (hEl hμ)) (Y : P.Object ν (hEl hν)),
      (α → Occurrence K (glShape n) (P.asSystem (hEl hμ) X)) →
      (α → Occurrence K (glShape n) (P.asSystem (hEl hν) Y)) → Prop)
    (symm : ∀ {α : Type u} {μ ν : Cardinal.{u}} (hμ : μ ∈ El) (hν : ν ∈ El)
      (X : P.Object μ (hEl hμ)) (Y : P.Object ν (hEl hν))
      (xs : α → Occurrence K (glShape n) (P.asSystem (hEl hμ) X))
      (ys : α → Occurrence K (glShape n) (P.asSystem (hEl hν) Y)),
      DEq hμ hν X Y xs ys → DEq hν hμ Y X ys xs)
    (trans : ∀ {α : Type u} {μ ν κ : Cardinal.{u}} (hμ : μ ∈ El) (hν : ν ∈ El) (hκ : κ ∈ El)
      (X : P.Object μ (hEl hμ)) (Y : P.Object ν (hEl hν)) (Z : P.Object κ (hEl hκ))
      (xs : α → Occurrence K (glShape n) (P.asSystem (hEl hμ) X))
      (ys : α → Occurrence K (glShape n) (P.asSystem (hEl hν) Y))
      (zs : α → Occurrence K (glShape n) (P.asSystem (hEl hκ) Z)),
      DEq hμ hν X Y xs ys → DEq hν hκ Y Z ys zs → DEq hμ hκ X Z xs zs)
    (preserved : ∀ {α : Type u} {μ ν : Cardinal.{u}} (hμ : μ ∈ El) (hν : ν ∈ El)
      (X : P.Object μ (hEl hμ)) (Y : P.Object ν (hEl hν))
      (f : SystemArrow K (glShape n) (P.asSystem (hEl hμ) X) (P.asSystem (hEl hν) Y)),
      P.permitted X Y f → ∀ xs : α → Occurrence K (glShape n) (P.asSystem (hEl hμ) X),
      #α < μ → #α < ν →
      DEq hμ hν X Y xs (fun i => ⟨(xs i).1, f.onVertex (xs i).1 (xs i).2⟩))
    {μ ν : Cardinal.{u}} (hμ : μ ∈ El) (hν : ν ∈ El) (I J : Type u) [LinearOrder I]
    [WellFoundedLT I] [Nonempty I] [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hI : #I = μ)
    (hJ : #J = ν) {α : Type u} (hαμ : #α < μ) (hαν : #α < ν) (v : α → (glShape n).Vertex)
    (t : ∀ i, EMTerm (Tp.fs.Lab (v i)) (Tp.fs.arity (v i)) I) (U : Set I)
    (hU : ∀ i a, (t i).pos a ∈ U) (ρ : ↥U ↪o J) :
    DEq hμ hν (Tp.pres (hEl hμ) (hElb μ hμ) I hI) (Tp.pres (hEl hν) (hElb ν hν) J hJ)
      (fun i => ⟨v i, Tp.e (hEl hμ) (hElb μ hμ) I hI (v i) (Tp.fs.realize (v i) (t i))⟩)
      (fun i => ⟨v i, Tp.e (hEl hν) (hElb ν hν) J hJ (v i) (Tp.fs.realize (v i)
        ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          fun _ _ h => ρ.strictMono ((t i).increasing h)⟩)⟩) := by
  have hκ : max μ ν ∈ El := by
    rcases max_choice μ ν with h | h
    · rw [h]; exact hμ
    · rw [h]; exact hν
  obtain ⟨Lw, linL, wfL, neL, hLw, F, H, arrF, arrH, -, hF, hH, -, -, hcomm⟩ :=
    Tp.exists_amalgam_arrows (hEl hμ) (hEl hν) (hEl hκ) (hElb μ hμ) (hElb ν hν)
      (hElb _ hκ) rfl I J hI hJ U ρ
  have h1 := preserved hμ hκ _ _ arrF hF
    (fun i => ⟨v i, Tp.e (hEl hμ) (hElb μ hμ) I hI (v i) (Tp.fs.realize (v i) (t i))⟩)
    hαμ (lt_max_of_lt_left hαμ)
  have h2 := preserved hν hκ _ _ arrH hH
    (fun i => ⟨v i, Tp.e (hEl hν) (hElb ν hν) J hJ (v i) (Tp.fs.realize (v i)
      ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
        fun _ _ h => ρ.strictMono ((t i).increasing h)⟩)⟩)
    hαν (lt_max_of_lt_right hαν)
  have heq : (fun i => (⟨v i, arrF.onVertex (v i)
        (Tp.e (hEl hμ) (hElb μ hμ) I hI (v i) (Tp.fs.realize (v i) (t i)))⟩ :
        Occurrence K (glShape n) (P.asSystem (hEl hκ) (Tp.pres (hEl hκ) (hElb _ hκ) Lw hLw)))) =
      fun i => ⟨v i, arrH.onVertex (v i) (Tp.e (hEl hν) (hElb ν hν) J hJ (v i)
        (Tp.fs.realize (v i) ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          fun _ _ h => ρ.strictMono ((t i).increasing h)⟩))⟩ :=
    funext fun i => congrArg (Sigma.mk (v i)) (hcomm (v i) (t i) (hU i))
  refine trans hμ hκ hν _ _ _ _ _ _ h1 (symm hν hκ _ _ _ _ ?_)
  rw [heq]
  exact h2

end GLPreScheme.TermPresentations

end
end AEC
end

/-! ### From infra_11_7_saturation -/
section
/-!
- result: Proposition 5.8, first route (used for Proposition 11.7, Stage B8): saturation
- source: source/openai-tex/build/sections/05-working-schemes.tex:508-534
- excerpt: "A prescribed bounded extension is realized over an actual list in a sufficiently
  high same-level object by placing a witness and the actual list into objects of one common
  eligible size and using the reversible comparison to map the witness list to the actual one.
  This gives the joint extension as well." ... "The same smaller-level construction realizes a
  possible bounded extension diagram over an actual tuple."
- clause: Definition 5.2(3): "A possible joint diagram of bounded length extending the diagram
  of an actual bounded list is realized over that list at its level. Here "possible" includes a
  diagram witnessed at any larger eligible level, provided the total requested length is bounded
  at the receiving level."

**Organisation.**
- `RouteScheme.exists_realization`: the witness list and the actual list are put into
  subobjects of one common input level `κ`; the reversible comparison gives an arrow from a
  section containing the whole witness into a section of the object of the actual list, and the
  image of the witness is the realization. It lies in the given object, so no extension of the
  object is needed.
- `Receiving.scheme_saturated`: the clause `IsSaturated` for the scheme of the first route.

**Fidelity.** `IsSaturated` quantifies over a witness in an object of any eligible level `ν`,
also `ν` smaller than the receiving level `μ`, where the witness list (of length below `μ`) need
not be bounded at `ν`; the text only speaks of witnesses at larger levels. The statement is
proved as it stands: the witness is first moved along the fixed arrow `Y → lift Y` used in the
definition of the diagrams, which is where diagrams of unbounded lists are read.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

namespace RouteScheme

variable {A : RouteScheme K S}

/-- **Realization of a possible extension** at a common input level `κ` below both objects and
above the threshold of the witness list. -/
theorem exists_realization {μ ν : Cardinal.{u}} {hμ : μ ∈ A.eligible} {hν : ν ∈ A.eligible}
    (X : A.Object μ hμ) (Y : A.Object ν hν) {α β : Type u}
    (xs : α → Occurrence K S (A.asSystem hμ X))
    (ext : α ⊕ β → Occurrence K S (A.asSystem hν Y))
    (h : A.SCmp X Y xs (fun a => ext (Sum.inl a))) {κ : Cardinal.{u}} (hκ : κ ∈ A.eligible)
    (hκμ : κ ≤ μ) (hκν : κ ≤ ν) (hθ : A.Theta #(Set.range ext) ≤ κ) :
    ∃ zs : α ⊕ β → Occurrence K S (A.asSystem hμ X),
      (∀ a, zs (Sum.inl a) = xs a) ∧ A.Cmp hκ X Y zs ext := by
  have hsub : #(Set.range (fun a => ext (Sum.inl a))) ≤ #(Set.range ext) := by
    refine Cardinal.mk_le_mk_of_subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨Sum.inl a, rfl⟩
  have hwx : #(Set.range xs) ≤ #(Set.range ext) := h.mk_range_eq.le.trans hsub
  have hrev : A.revBound #(Set.range ext) ≤ κ := (A.revBound_le_Theta le_rfl).trans hθ
  have hwκ : #(Set.range ext) ≤ κ := (A.le_Theta _).trans hθ
  have c : A.Cmp hκ X Y xs (fun a => ext (Sum.inl a)) :=
    h.cmp hκ ((A.Theta_mono hwx).trans hθ) hκμ hκν
  obtain ⟨Y₁, X₁, j₁, i₁, h₁, bs, hj₁, hi₁, hh₁, hb, hx⟩ := Cmp.symm hrev hwx c
  obtain ⟨Y₂, f₂, g₁, -, hf₂, hg₁, -, hgf, -, hcov⟩ :=
    A.common_section hν hκ Y Y₁ Y₁ j₁ j₁ hj₁ hj₁ (Set.range ext) (fun o => o.1) hκν hwκ
  choose pre hpre using hcov
  let e₂ : α ⊕ β → Occurrence K S (A.asSystem hκ Y₂) := fun k => pre ⟨ext k, k, rfl⟩
  have he₂ : ∀ k, ext k = f₂.occImage (e₂ k) := fun k => hpre ⟨ext k, k, rfl⟩
  have hmeet : ∀ a, e₂ (Sum.inl a) = g₁.occImage (bs a) := by
    intro a
    apply f₂.occImage_injective
    have e : f₂.occImage (g₁.occImage (bs a)) = j₁.occImage (bs a) :=
      congrArg (fun q : SystemArrow K S _ _ => q.occImage (bs a)) hgf
    rw [e, ← he₂ (Sum.inl a)]
    exact hb a
  have hwb : #(Set.range bs) ≤ #(Set.range ext) := by
    have e : (fun a => ext (Sum.inl a)) = fun a => j₁.occImage (bs a) := funext hb
    rw [e, mk_range_comp_inj j₁.occImage_injective bs] at hsub
    exact hsub
  obtain ⟨r, hr, hrg⟩ := A.reverse hrev g₁ hg₁ bs hwb
  let H : SystemArrow K S (A.asSystem hκ Y₂) (A.asSystem hκ X₁) := SystemArrow.comp r h₁
  let zs : α ⊕ β → Occurrence K S (A.asSystem hμ X) := fun k => i₁.occImage (H.occImage (e₂ k))
  have hzs : ∀ a, zs (Sum.inl a) = xs a := by
    intro a
    change i₁.occImage (h₁.occImage (r.occImage (e₂ (Sum.inl a)))) = xs a
    rw [hmeet a, hrg a]
    exact (hx a).symm
  have c' : A.Cmp hκ Y X ext zs :=
    ⟨Y₂, X₁, f₂, i₁, H, e₂, hf₂, hi₁, A.comp r h₁ hr hh₁, he₂, fun _ => rfl⟩
  exact ⟨zs, hzs, Cmp.symm hrev le_rfl c'⟩

namespace Receiving

variable (E : Receiving A)

/-- **Saturation** (Definition 5.2(3)) for the scheme of the first route. The realization is
found in the given object itself. -/
theorem scheme_saturated (F : TermTemplate K S) : IsSaturated (E.scheme F) where
  saturated := by
    intro μ ν hμ hν α β X Y xs base ext hα hβ hext hdiag
    have hinf : ℵ₀ ≤ μ := A.eligible_infinite μ (E.sub hμ)
    have hαβ : #(α ⊕ β) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hinf hα hβ
    obtain rfl : base = fun a => ext (Sum.inl a) := funext fun a => (hext a).symm
    let ext' : α ⊕ β → Occurrence K S (A.asSystem (E.up_mem ν hν) (E.lift hν Y)) :=
      fun k => (E.liftArrow hν Y).occImage (ext k)
    have hwext : #(Set.range ext') = #(Set.range ext) :=
      mk_range_comp_inj (E.liftArrow hν Y).occImage_injective ext
    have hw₁ : #(Set.range ext') < μ := Cardinal.mk_range_le.trans_lt hαβ
    have hw₂ : #(Set.range ext') ≤ ν := by
      rw [hwext]
      exact (Cardinal.mk_set_le _).trans (A.mk_occurrence_le (E.sub hν) Y)
    have hs : A.SCmp X (E.lift hν Y) xs (fun a => ext' (Sum.inl a)) :=
      (E.tame hμ X xs (Cardinal.mk_range_le.trans_lt hα)).trans hdiag
    have hreal : ∃ zs : α ⊕ β → Occurrence K S (A.asSystem (E.sub hμ) X),
        (∀ a, zs (Sum.inl a) = xs a) ∧ A.SCmp X (E.lift hν Y) zs ext' := by
      rcases le_total μ (E.up ν) with hle | hle
      · obtain ⟨zs, hzs, hc⟩ := exists_realization X (E.lift hν Y) xs ext' hs (E.sub hμ)
          le_rfl hle (E.Theta_lt hμ hw₁).le
        exact ⟨zs, hzs, μ, E.sub hμ, hc.mk_range_eq ▸ (E.Theta_lt hμ hw₁).le, le_rfl, hle, hc⟩
      · have hθ : A.Theta #(Set.range ext') ≤ E.up ν :=
          (A.Theta_mono hw₂).trans (E.Theta_up ν hν)
        obtain ⟨zs, hzs, hc⟩ := exists_realization X (E.lift hν Y) xs ext' hs (E.up_mem ν hν)
          hle le_rfl hθ
        exact ⟨zs, hzs, E.up ν, E.up_mem ν hν, hc.mk_range_eq ▸ hθ, hle, le_rfl, hc⟩
    obtain ⟨zs, hzs, hc⟩ := hreal
    have hwz : #(Set.range zs) < μ := Cardinal.mk_range_le.trans_lt hαβ
    exact ⟨X, SystemArrow.refl _, zs, A.permitted_refl X, hzs,
      (E.tame hμ X zs hwz).symm.trans hc⟩

end Receiving

end RouteScheme

end
end AEC
end

/-! ### From infra_11_7_exhaustion -/
section
/-!
- result: Proposition 11.7, the exhaustion condition (Stage B9)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:484-495
- excerpt: "It remains to check the additional exhaustion condition, which Proposition 5.8
  explicitly leaves as a separate obligation. A finite tuple independent modulo the proper
  lower vertices stays so when its target diagram agrees with a tuple placed along an actual
  presentation arrow: the comparison is realized by a system isomorphism, and such an
  isomorphism preserves relative independence. Every tuple in an exhaustive sequence is handled
  at a stage containing it. The finite relative-independence criterion in Lemma 11.4 then
  supplies the additional arrow condition. Componentwise strongness is the conclusion of the
  same proposition's exhaustion argument."

**Organisation.**
- `RouteScheme.Receiving.scheme_exhaustion`: the clause `SatisfiesExhaustion` for the scheme of
  the first route, from the finite character of the arrow condition (`RouteScheme.loc`).
  "Every tuple in an exhaustive sequence is handled at a stage containing it": a finite set of
  occurrences lies in one stage, whose diagram match "is realized by a system isomorphism"
  (homogeneity, `Receiving.DEq_iff_iso`).
- `GLPreScheme.permitted_of_local`: the finite character of the arrow condition of `G_L`.
  A system embedding which on every finite set is implemented by arrows through subobjects
  preserves the copies of `M₀` and relative independence of finite tuples, so it is an arrow
  by the finite criterion of Lemma 11.4 (`infra_11_4_extend_of_preserves`). Arrows preserve
  relative independence (`PointedSystemMap.preservesRelIndep`) and reflect it
  (`PointedSystemEmb.indepOver_reflect`).

**Fidelity.**
- Componentwise strongness is a hypothesis of `SatisfiesExhaustion` (the map is given as a
  `SystemArrow`), so only the additional arrow condition is proved, as in the text.
- The same finite-character statement is used for the union of the alternating chain of matches
  in the proof of homogeneity (`RouteScheme.exists_iso_of_match`), where the text says "The
  union is a bijection preserving and reflecting every atomic formula, hence an isomorphism of
  systems"; there the stages are implemented through sections of a smaller input level, so
  reflection of relative independence along the section `X' → X` is used as well.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

namespace RouteScheme.Receiving

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {A : RouteScheme K S}
  (E : Receiving A)

/-- **The exhaustion criterion** (Definition 5.2(4)) for the scheme of the first route. -/
theorem scheme_exhaustion (F : TermTemplate K S) : SatisfiesExhaustion (E.scheme F) where
  exhaustion := by
    intro μ hμ X Y f α xs hα hmono hcov hdiag
    refine A.loc X Y f (fun s => ?_)
    have hrange : ∀ m n, m ≤ n → ∀ i, ∃ j, xs n j = xs m i := by
      intro m n hmn
      induction hmn with
      | refl => exact fun i => ⟨i, rfl⟩
      | step _ ih =>
        rename_i k _
        intro i
        obtain ⟨j, hj⟩ := ih i
        obtain ⟨e, he⟩ := hmono k
        exact ⟨e j, (he j).trans hj⟩
    choose N idx hN using hcov
    obtain ⟨g, ⟨hg, -⟩, hgf⟩ := (E.DEq_iff_iso hμ (xs (s.sup N)) _ (hα (s.sup N))).mp
      (hdiag (s.sup N))
    refine ⟨μ, E.sub hμ, X, Y, SystemArrow.refl _, SystemArrow.refl _, g, A.permitted_refl X,
      A.permitted_refl Y, hg, fun o ho => ⟨o, rfl, ?_⟩⟩
    obtain ⟨j, hj⟩ := hrange (N o) (s.sup N) (Finset.le_sup ho) (idx o)
    have hjo : xs (s.sup N) j = o := hj.trans (hN o)
    rw [← hjo]
    exact (hgf j).symm

end RouteScheme.Receiving

variable {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
  {n : ℕ} {L : Set (Finset (Fin n))}

/-- **Finite character of the arrows of `G_L`** (Lemma 11.4, finite relative-independence
criterion; `AEC/Section11/text.md:130`). A system embedding between two objects which, on every
finite set of occurrences, is implemented by arrows through subobjects `X' → X`, `X' → Y'`,
`Y' → Y` is an arrow. -/
theorem GLPreScheme.permitted_of_local [CategoricalInUnboundedlyMany K] (P : GLPreScheme D n L)
    (hD : D.ProductAxioms) (hls0 : lsNumber K ≤ D.lam0) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hμ0 : D.lam0 ≤ μ) (X Y : P.Object μ hμ)
    (F : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hμ Y))
    (hloc : ∀ s : Finset (Occurrence K (glShape n) (P.asSystem hμ X)),
      ∃ (κ : Cardinal.{u}) (hκ : κ ∈ P.eligible) (_ : D.lam0 ≤ κ) (X' Y' : P.Object κ hκ)
        (i : SystemArrow K (glShape n) (P.asSystem hκ X') (P.asSystem hμ X))
        (j : SystemArrow K (glShape n) (P.asSystem hκ Y') (P.asSystem hμ Y))
        (h : SystemArrow K (glShape n) (P.asSystem hκ X') (P.asSystem hκ Y')),
        P.permitted X' X i ∧ P.permitted Y' Y j ∧ P.permitted X' Y' h ∧
        ∀ o ∈ s, ∃ o' : Occurrence K (glShape n) (P.asSystem hκ X'),
          i.occImage o' = o ∧ j.occImage (h.occImage o') = F.occImage o) :
    P.permitted X Y F := by
  classical
  have hXl : (P.face hμ X).LargeVertices D := (P.uniform hμ X).largeVertices hμ0
  have hYl : (P.face hμ Y).LargeVertices D := (P.uniform hμ Y).largeVertices hμ0
  -- the vertexwise form of the local implementation, for a finite set at one vertex
  have himp : ∀ (t : Finset (Fin n)) (Fs : Finset ((P.face hμ X).vertex t).carrier),
      ∃ (κ : Cardinal.{u}) (hκ : κ ∈ P.eligible) (_ : D.lam0 ≤ κ) (X' Y' : P.Object κ hκ)
        (fi : PointedSystemMap (P.point hκ X') (P.point hμ X))
        (fj : PointedSystemMap (P.point hκ Y') (P.point hμ Y))
        (fh : PointedSystemMap (P.point hκ X') (P.point hκ Y')),
        ∀ x ∈ Fs, ∃ x' : ((P.face hκ X').vertex t).carrier, fi.onVertex t x' = x ∧
          fj.onVertex t (fh.onVertex t x') = F.onVertex ⟨t⟩ x := by
    intro t Fs
    obtain ⟨κ, hκ, hκ0, X', Y', i, j, h, ⟨fi, rfl⟩, ⟨fj, rfl⟩, ⟨fh, rfl⟩, hs⟩ :=
      hloc (Fs.image (fun x => (⟨⟨t⟩, x⟩ : Occurrence K (glShape n) (P.asSystem hμ X))))
    refine ⟨κ, hκ, hκ0, X', Y', fi, fj, fh, fun x hx => ?_⟩
    obtain ⟨⟨w, x'⟩, e₁, e₂⟩ := hs _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨rfl, e₁⟩ := Sigma.mk.inj_iff.mp e₁
    exact ⟨x', eq_of_heq e₁, eq_of_heq (Sigma.mk.inj_iff.mp e₂).2⟩
  let emb : PointedSystemEmb (P.point hμ X) (P.point hμ Y) :=
    { onVertex := fun t => F.onVertex ⟨t⟩
      onVertex_strong := fun t => F.onVertex_strong ⟨t⟩
      comm := fun {s t} hst => F.comm (i := ⟨s⟩) (j := ⟨t⟩) hst
      pointed := by
        intro t
        ext m
        obtain ⟨κ, hκ, hκ0, X', Y', fi, fj, fh, hx⟩ := himp t {(P.point hμ X).copy t m}
        obtain ⟨x', e₁, e₂⟩ := hx _ (Finset.mem_singleton_self _)
        have hx' : x' = (P.point hκ X').copy t m := by
          apply (fi.onVertex t).injective
          rw [e₁]
          exact (DFunLike.congr_fun (fi.pointed t) m).symm
        change F.onVertex ⟨t⟩ ((P.point hμ X).copy t m) = (P.point hμ Y).copy t m
        rw [← e₂, hx']
        have e₃ := DFunLike.congr_fun (fh.pointed t) m
        have e₄ := DFunLike.congr_fun (fj.pointed t) m
        simp only [Language.Embedding.comp_apply] at e₃ e₄
        rw [e₃, e₄] }
  have hpres : emb.PreservesRelIndep := by
    intro t Fs hFs hind
    obtain ⟨κ, hκ, hκ0, X', Y', fi, fj, fh, hx⟩ := himp t hFs.toFinset
    have hX'l : (P.face hκ X').LargeVertices D := (P.uniform hκ X').largeVertices hκ0
    have hY'l : (P.face hκ Y').LargeVertices D := (P.uniform hκ Y').largeVertices hκ0
    let Fs' : Set ((P.face hκ X').vertex t).carrier := fi.onVertex t ⁻¹' Fs
    have hFs' : Fs'.Finite := hFs.preimage (fi.onVertex t).injective.injOn
    have himg : fi.onVertex t '' Fs' = Fs := by
      ext x
      constructor
      · rintro ⟨x', hx', rfl⟩
        exact hx'
      · intro hxF
        obtain ⟨x', e₁, -⟩ := hx x (hFs.mem_toFinset.mpr hxF)
        exact ⟨x', by rw [Set.mem_preimage, e₁]; exact hxF, e₁⟩
    obtain ⟨R, Q, hR, hQ, hRQ⟩ := fi.extends_witness
    have h1 : (P.face hκ X').IndepOver t Fs' :=
      PointedSystemEmb.indepOver_reflect hD hls0 hX'l hXl fi.toEmb hR hQ hRQ t Fs'
        (by rw [show fi.toEmb.onVertex t '' Fs' = Fs from himg]; exact hind)
    have h2 : (P.face hκ Y').IndepOver t (fh.onVertex t '' Fs') :=
      PointedSystemMap.preservesRelIndep K D hD hls0 hX'l hY'l fh t Fs' hFs' h1
    have h3 : (P.face hμ Y).IndepOver t (fj.onVertex t '' (fh.onVertex t '' Fs')) :=
      PointedSystemMap.preservesRelIndep K D hD hls0 hY'l hYl fj t _ (hFs'.image _) h2
    have himg' : fj.onVertex t '' (fh.onVertex t '' Fs') = emb.onVertex t '' Fs := by
      ext y
      constructor
      · rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩
        obtain ⟨x'', e₁, e₂⟩ := hx (fi.onVertex t x') (hFs.mem_toFinset.mpr hx')
        obtain rfl : x'' = x' := (fi.onVertex t).injective e₁
        exact ⟨fi.onVertex t x'', hx', e₂.symm⟩
      · rintro ⟨x, hxF, rfl⟩
        obtain ⟨x', e₁, e₂⟩ := hx x (hFs.mem_toFinset.mpr hxF)
        exact ⟨fh.onVertex t x', ⟨x', by rw [Set.mem_preimage, e₁]; exact hxF, rfl⟩, e₂⟩
    rw [← himg']
    exact h3
  obtain ⟨Q, hQ, hRQ⟩ := infra_11_4_extend_of_preserves K D hD hls0 _ _ (P.point hμ X)
    (P.point hμ Y) hXl hYl emb hpres (P.face hμ X).piece (P.point hμ X).piece_witnessing
  let psm : PointedSystemMap (P.point hμ X) (P.point hμ Y) :=
    { onVertex := emb.onVertex
      onVertex_strong := emb.onVertex_strong
      comm := emb.comm
      pointed := emb.pointed
      extends_witness := ⟨(P.face hμ X).piece, Q, (P.point hμ X).piece_witnessing, hQ, hRQ⟩ }
  exact ⟨psm, SystemArrow.ext fun v => rfl⟩

end
end AEC
end

/-! ### From infra_11_7_assemble_route -/
section
/-!
- result: Proposition 11.7 (Stage B10, first part): the geometric pre-scheme as an input of the
  first route of Proposition 5.8
- source: source/openai-tex/build/sections/11-geometric-systems.tex:449-456
- excerpt: "We now apply the first route of Proposition 5.8. Its structural hypothesis is Lemma
  11.5; its presentation and mixed downward-closure hypotheses are Proposition 11.6 and the
  preceding paragraph. Categoricity is the input assumption, and the required arity-by-arity
  reversal and uniform orbit bounds were proved above. Thus the proposition applies to the
  actual system arrows, including their relative-basis condition."

**Organisation.**
- `GLPreScheme.orbit_bound`: the uniform orbit bound (`infra_11_7_orbit_bound`, stated for the
  automorphism orbits of one system) for families of lists in the objects of a level of the
  pre-scheme: categoricity moves all the lists into one object.
- `GLPreScheme.routeScheme`: the pre-scheme above a threshold `b` as a `RouteScheme`. The
  clauses that hold above thresholds or need the standing hypotheses (categoricity, mixed
  downward closure, reversal, the orbit bound, the finite character of arrows) are arguments;
  they are supplied in `infra_11_7_assemble_package`.
- `EligibleSubclass.strictlyClosedUnder`: Convention 5.3 (`AEC/Section5/text.md:60`), "For a
  fixed definable bound function, choose successive members of T beyond all its values on the
  ordinals below the previous member, and take their countable supremum. This gives arbitrarily
  large members of T strictly closed under that bound. The intersection with the bound-closure
  class is still closed under strictly increasing countable suprema."
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **Convention 5.3, closure under a bound.** The members of an eligible subclass that are
strictly closed under a cardinal function form an eligible subclass. -/
theorem EligibleSubclass.strictlyClosedUnder {S T : Set Cardinal.{u}}
    (h : EligibleSubclass S T) (g : Cardinal.{u} → Cardinal.{u}) :
    EligibleSubclass S {μ ∈ T | ∀ σ < μ, g σ < μ} := by
  classical
  obtain ⟨hsub, hunb, hsup⟩ := h
  have hle : ∀ (f : ℕ → Cardinal.{u}) n, f n ≤ sSup (Set.range f) := fun f n =>
    le_csSup bddAbove_of_small (Set.mem_range_self n)
  let U : Cardinal.{u} → Cardinal.{u} := fun c => ⨆ τ : Set.Iic c, g τ.1
  have hU : ∀ c σ, σ ≤ c → g σ ≤ U c := fun c σ hσ =>
    le_ciSup (f := fun τ : Set.Iic c => g τ.1) bddAbove_of_small ⟨σ, hσ⟩
  refine ⟨fun μ hμ => hsub hμ.1, fun κ => ?_, ⟨fun f hf hs => ?_⟩⟩
  · let c : ℕ → Cardinal.{u} := fun n => Nat.rec (Classical.choose (hunb κ))
      (fun _ c => Classical.choose (hunb (Order.succ (c ⊔ U c)))) n
    have hcT : ∀ n, c n ∈ T := by
      intro n
      cases n with
      | zero => exact (Classical.choose_spec (hunb κ)).2
      | succ n => exact (Classical.choose_spec (hunb (Order.succ (c n ⊔ U (c n))))).2
    have hstep : ∀ n, c n ⊔ U (c n) < c (n + 1) := fun n =>
      (Order.lt_succ _).trans_le
        (Classical.choose_spec (hunb (Order.succ (c n ⊔ U (c n))))).1
    have hmono : StrictMono c :=
      strictMono_nat_of_lt_succ fun n => le_sup_left.trans_lt (hstep n)
    refine ⟨sSup (Set.range c), (Classical.choose_spec (hunb κ)).1.trans (hle c 0),
      hsup.sup c hcT hmono, fun σ hσ => ?_⟩
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (lt_csSup_iff bddAbove_of_small (Set.range_nonempty c)).1 hσ
    exact ((hU (c n) σ hn.le).trans_lt (le_sup_right.trans_lt (hstep n))).trans_le
      (hle c (n + 1))
  · refine ⟨hsup.sup f (fun n => (hf n).1) hs, fun σ hσ => ?_⟩
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (lt_csSup_iff bddAbove_of_small (Set.range_nonempty f)).1 hσ
    exact ((hf n).2 σ hn).trans_le (hle f n)

variable {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
  {n : ℕ} {L : Set (Finset (Fin n))}

/-- **The uniform orbit bound for the pre-scheme** (`AEC/Section11/text.md:116`: "Hence the
system orbits at that arity have a uniform set bound."). At each arity and at all sufficiently
large levels, a family of lists in objects of the level, no one of which is carried to another
by a permitted arrow, has at most `B` members, with `B` independent of the level. -/
theorem GLPreScheme.orbit_bound (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (T : Set Cardinal.{u}) (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ)
    (P : GLPreScheme D n L) (hPT : P.eligible ⊆ T) (α : Type u) :
    ∃ b B : Cardinal.{u}, ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible), b ≤ μ →
      ∀ {ι : Type u} (Z : ι → P.Object μ hμ)
        (zs : ∀ i, α → Occurrence K (glShape n) (P.asSystem hμ (Z i))),
        (∀ i j, i ≠ j →
          ¬ ∃ f : SystemArrow K (glShape n) (P.asSystem hμ (Z i)) (P.asSystem hμ (Z j)),
            P.permitted (Z i) (Z j) f ∧
            ∀ a, zs j a = ⟨(zs i a).1, f.onVertex (zs i a).1 (zs i a).2⟩) →
        #ι ≤ B := by
  obtain ⟨b, B, hB⟩ := infra_11_7_orbit_bound K D hD hD0 hls0 hL α
  refine ⟨b ⊔ D.lam0, B, fun {μ} hμ hbμ {ι} Z zs hsep => ?_⟩
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [Cardinal.mk_eq_zero ι]
    exact zero_le
  have cat := hcat μ (hPT hμ)
  have hlarge : ∀ i, (P.face hμ (Z i)).LargeVertices D := fun i =>
    (P.uniform hμ (Z i)).largeVertices (le_sup_right.trans hbμ)
  choose φ hφ using fun i => cat _ _ (P.point hμ (Z i)) (P.point hμ (Z i₀))
    (P.uniform hμ (Z i)) (P.uniform hμ (Z i₀))
  choose ψ hψφ hφψ using fun i => (φ i).exists_inverse hD hls0 (hlarge i) (hφ i)
  refine hB μ (le_sup_left.trans hbμ) cat (P.face hμ (Z i₀)) (P.point hμ (Z i₀))
    (P.uniform hμ (Z i₀))
    (fun i a => ⟨(zs i a).1.down, (φ i).onVertex (zs i a).1.down (zs i a).2⟩) ?_
  rintro i j hij ⟨a, a', -, -, hmatch⟩
  apply hsep i j hij
  let f : SystemArrow K (glShape n) (P.asSystem hμ (Z i)) (P.asSystem hμ (Z j)) :=
    SystemArrow.comp (SystemArrow.comp (φ i).toSystemArrow a.toSystemArrow)
      (ψ j).toSystemArrow
  have hf : P.permitted (Z i) (Z j) f :=
    P.comp _ _ (P.comp (X := Z i) (Y := Z i₀) (Z := Z i₀) _ _ ⟨φ i, rfl⟩ ⟨a, rfl⟩) ⟨ψ j, rfl⟩
  refine ⟨f, hf, fun k => ?_⟩
  have key : ∀ (o₁ : Occurrence K (glShape n) (P.asSystem hμ (Z i)))
      (o₂ : Occurrence K (glShape n) (P.asSystem hμ (Z j))),
      (⟨o₁.1.down, a.onVertex o₁.1.down ((φ i).onVertex o₁.1.down o₁.2)⟩ :
        Σ t, ((P.face hμ (Z i₀)).vertex t).carrier) =
        ⟨o₂.1.down, (φ j).onVertex o₂.1.down o₂.2⟩ →
      o₂ = ⟨o₁.1, f.onVertex o₁.1 o₁.2⟩ := by
    rintro ⟨⟨t⟩, x⟩ ⟨⟨t'⟩, y⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
    have h' : a.onVertex t ((φ i).onVertex t x) = (φ j).onVertex t y := eq_of_heq h
    refine congrArg (Sigma.mk (⟨t⟩ : (glShape n).Vertex)) ?_
    exact ((congrArg ((ψ j).onVertex t) h').trans (hψφ j t y)).symm
  exact key (zs i k) (zs j k) (hmatch k)

/-- **The geometric pre-scheme as an input of the first route** (`AEC/Section11/text.md:124`),
at its levels above a threshold `b`. The structural clauses are those of the pre-scheme (Lemma
11.5). Categoricity, mixed downward closure (above `b`), reversal, the orbit bound and the
finite character of the arrow condition (above `b`) are the remaining arguments. -/
noncomputable def GLPreScheme.routeScheme (P : GLPreScheme D n L) (b : Cardinal.{u})
    (hcat : ∀ μ ∈ P.eligible, GLCategoricalAt D n L μ)
    (hdown : ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hν : ν ∈ P.eligible)
      (X : P.Object μ hμ) (ι : Type u)
      (occ : ι → Occurrence K (glShape n) (P.asSystem hμ X)),
      b ≤ ν → ν ≤ μ → #ι ≤ ν →
      ∃ Y : P.Object ν hν, ∃ f : SystemArrow K (glShape n) (P.asSystem hν Y) (P.asSystem hμ X),
        P.permitted Y X f ∧ ∀ i, ∃ y : Occurrence K (glShape n) (P.asSystem hν Y),
          occ i = ⟨y.1, f.onVertex y.1 y.2⟩)
    (hrev : ∀ σ : Cardinal.{u}, ∃ b' : Cardinal.{u}, ∀ {μ : Cardinal.{u}}
      (hμ : μ ∈ P.eligible), b' ≤ μ → ∀ (X Y : P.Object μ hμ)
        (f : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hμ Y)),
        P.permitted X Y f →
        ∀ (ι : Type u) (xs : ι → Occurrence K (glShape n) (P.asSystem hμ X)), #ι ≤ σ →
          ∃ g : SystemArrow K (glShape n) (P.asSystem hμ Y) (P.asSystem hμ X),
            P.permitted Y X g ∧
            ∀ i, g.onVertex (xs i).1 (f.onVertex (xs i).1 (xs i).2) = (xs i).2)
    (horb : ∀ α : Type u, ∃ b' B : Cardinal.{u}, ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible),
      b' ≤ μ → ∀ {ι : Type u} (Z : ι → P.Object μ hμ)
        (zs : ∀ i, α → Occurrence K (glShape n) (P.asSystem hμ (Z i))),
        (∀ i j, i ≠ j →
          ¬ ∃ f : SystemArrow K (glShape n) (P.asSystem hμ (Z i)) (P.asSystem hμ (Z j)),
            P.permitted (Z i) (Z j) f ∧
            ∀ a, zs j a = ⟨(zs i a).1, f.onVertex (zs i a).1 (zs i a).2⟩) →
        #ι ≤ B)
    (hloc : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible), b ≤ μ → ∀ (X Y : P.Object μ hμ)
      (F : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hμ Y)),
      (∀ s : Finset (Occurrence K (glShape n) (P.asSystem hμ X)),
        ∃ (κ : Cardinal.{u}) (hκ : κ ∈ P.eligible) (_ : b ≤ κ) (X' Y' : P.Object κ hκ)
          (i : SystemArrow K (glShape n) (P.asSystem hκ X') (P.asSystem hμ X))
          (j : SystemArrow K (glShape n) (P.asSystem hκ Y') (P.asSystem hμ Y))
          (h : SystemArrow K (glShape n) (P.asSystem hκ X') (P.asSystem hκ Y')),
          P.permitted X' X i ∧ P.permitted Y' Y j ∧ P.permitted X' Y' h ∧
          ∀ o ∈ s, ∃ o' : Occurrence K (glShape n) (P.asSystem hκ X'),
            i.occImage o' = o ∧ j.occImage (h.occImage o') = F.occImage o) →
      P.permitted X Y F) :
    RouteScheme K (glShape n) where
  eligible := eligibleTail P.eligible b
  eligible_unbounded := fun κ => by
    obtain ⟨μ, h, hμ⟩ := P.eligible_unbounded (κ ⊔ b)
    exact ⟨μ, le_sup_left.trans h, hμ, le_sup_right.trans h⟩
  eligible_infinite := fun μ hμ => P.eligible_infinite μ hμ.1
  vertex_nonempty := ⟨⟨∅⟩⟩
  Object := fun μ hμ => P.Object μ hμ.1
  nonempty := fun μ hμ => P.nonempty μ hμ.1
  asSystem := fun {μ} hμ X => P.asSystem hμ.1 X
  vertex_card := fun {μ} hμ X v => P.vertex_card hμ.1 X v.down
  permitted := fun {μ ν} {hμ} {hν} X Y f => P.permitted X Y f
  permitted_refl := fun {μ} {hμ} X => P.permitted_refl X
  comp := fun {μ ν ρ} {hμ} {hν} {hρ} {X} {Y} {Z} f g hf hg => P.comp f g hf hg
  coherent := fun {μ ν ρ} {hμ} {hν} {hρ} {X} {Y} {Z} xy xz yz hxz hyz h =>
    P.coherent xy xz yz hxz hyz h
  cat := fun {μ} {hμ} X Y => by
    obtain ⟨f, -⟩ := hcat μ hμ.1 _ _ (P.point hμ.1 X) (P.point hμ.1 Y) (P.uniform hμ.1 X)
      (P.uniform hμ.1 Y)
    exact ⟨f.toSystemArrow, f, rfl⟩
  down := fun {μ ν} hμ hν X ι occ hνμ hι => hdown hμ.1 hν.1 X ι occ hν.2 hνμ hι
  rev := fun σ => by
    obtain ⟨b', h⟩ := hrev σ
    exact ⟨b', fun {μ} hμ hb X Y f hf ι xs hι => h hμ.1 hb X Y f hf ι xs hι⟩
  orb := fun α => by
    obtain ⟨b', B, h⟩ := horb α
    exact ⟨b', B, fun {μ} hμ hb {ι} Z zs hsep => h hμ.1 hb Z zs hsep⟩
  loc := fun {μ} {hμ} X Y F hF => hloc hμ.1 hμ.2 X Y F (fun s => by
    obtain ⟨κ, hκ, X', Y', i, j, h, hi, hj, hh, himp⟩ := hF s
    exact ⟨κ, hκ.1, hκ.2, X', Y', i, j, h, hi, hj, hh, himp⟩)

end
end AEC
end

/-! ### From infra_11_7_natural -/
section
/-!
- result: Proposition 11.7, the presentation clause with naturality of term lists (Stages B3
  and B8 combined)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:390-395
- excerpt: "Proposition 11.6 supplies term presentations and mixed presentation arrows before
  categoricity. By the assumed categoricity, every object at an input level is isomorphic to
  its presentation." ... "Order embeddings and order amalgamation make the diagrams natural on
  term tuples, so Proposition 5.9 also applies."

The clause `HasTermPresentations` (Definition 5.2(2) and the naturality sentence of 5.2(3)) for
the scheme of the first route built on the geometric pre-scheme. The presentations, their
identifications, the substitution arrows and "every object is a presentation" are the term
presentations of the pre-scheme (`GLPreScheme.TermPresentations`). Naturality is
`TermPresentations.natural_of_preserved` applied to the stabilized diagrams: they are symmetric,
transitive, and preserved by arrows on lists bounded at both levels.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalTypeData K}
  {n : ℕ} {L : Set (Finset (Fin n))}

/-- **The presentation clause** for the scheme of the first route over the geometric
pre-scheme, with the template of its term presentations. -/
theorem GLPreScheme.TermPresentations.scheme_presentations {P : GLPreScheme D n L}
    {bT : Cardinal.{u}} (Tp : P.TermPresentations bT) (b : Cardinal.{u}) (hbT : bT ≤ b)
    (hcat : ∀ μ ∈ P.eligible, GLCategoricalAt D n L μ)
    (hdown : ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hν : ν ∈ P.eligible)
      (X : P.Object μ hμ) (ι : Type u)
      (occ : ι → Occurrence K (glShape n) (P.asSystem hμ X)),
      b ≤ ν → ν ≤ μ → #ι ≤ ν →
      ∃ Y : P.Object ν hν, ∃ f : SystemArrow K (glShape n) (P.asSystem hν Y) (P.asSystem hμ X),
        P.permitted Y X f ∧ ∀ i, ∃ y : Occurrence K (glShape n) (P.asSystem hν Y),
          occ i = ⟨y.1, f.onVertex y.1 y.2⟩)
    (hrev : ∀ σ : Cardinal.{u}, ∃ b' : Cardinal.{u}, ∀ {μ : Cardinal.{u}}
      (hμ : μ ∈ P.eligible), b' ≤ μ → ∀ (X Y : P.Object μ hμ)
        (f : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hμ Y)),
        P.permitted X Y f →
        ∀ (ι : Type u) (xs : ι → Occurrence K (glShape n) (P.asSystem hμ X)), #ι ≤ σ →
          ∃ g : SystemArrow K (glShape n) (P.asSystem hμ Y) (P.asSystem hμ X),
            P.permitted Y X g ∧
            ∀ i, g.onVertex (xs i).1 (f.onVertex (xs i).1 (xs i).2) = (xs i).2)
    (horb : ∀ α : Type u, ∃ b' B : Cardinal.{u}, ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible),
      b' ≤ μ → ∀ {ι : Type u} (Z : ι → P.Object μ hμ)
        (zs : ∀ i, α → Occurrence K (glShape n) (P.asSystem hμ (Z i))),
        (∀ i j, i ≠ j →
          ¬ ∃ f : SystemArrow K (glShape n) (P.asSystem hμ (Z i)) (P.asSystem hμ (Z j)),
            P.permitted (Z i) (Z j) f ∧
            ∀ a, zs j a = ⟨(zs i a).1, f.onVertex (zs i a).1 (zs i a).2⟩) →
        #ι ≤ B)
    (hloc : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible), b ≤ μ → ∀ (X Y : P.Object μ hμ)
      (F : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hμ Y)),
      (∀ s : Finset (Occurrence K (glShape n) (P.asSystem hμ X)),
        ∃ (κ : Cardinal.{u}) (hκ : κ ∈ P.eligible) (_ : b ≤ κ) (X' Y' : P.Object κ hκ)
          (i : SystemArrow K (glShape n) (P.asSystem hκ X') (P.asSystem hμ X))
          (j : SystemArrow K (glShape n) (P.asSystem hκ Y') (P.asSystem hμ Y))
          (h : SystemArrow K (glShape n) (P.asSystem hκ X') (P.asSystem hκ Y')),
          P.permitted X' X i ∧ P.permitted Y' Y j ∧ P.permitted X' Y' h ∧
          ∀ o ∈ s, ∃ o' : Occurrence K (glShape n) (P.asSystem hκ X'),
            i.occImage o' = o ∧ j.occImage (h.occImage o') = F.occImage o) →
      P.permitted X Y F)
    (E : (P.routeScheme b hcat hdown hrev horb hloc).Receiving) :
    HasTermPresentations (E.scheme Tp.template) := by
  have hEl : E.R ⊆ P.eligible := fun μ hμ => (E.sub hμ).1
  have hElb : ∀ μ ∈ E.R, bT ≤ μ := fun μ hμ => hbT.trans (E.sub hμ).2
  exact
    { finiteSupport := ⟨Tp.fs⟩
      present := ⟨Tp.fs,
        fun {μ} hμ I _ _ _ hI => Tp.pres (hEl hμ) (hElb μ hμ) I hI,
        fun {μ} hμ I _ _ _ hI v => Tp.e (hEl hμ) (hElb μ hμ) I hI v,
        fun {μ} hμ I _ _ _ hI {i j} h x => Tp.e_edge (hEl hμ) (hElb μ hμ) I hI h x,
        fun {μ ν} hμ hν I J _ _ _ _ _ _ hI hJ f =>
          Tp.arrow (hEl hμ) (hEl hν) (hElb μ hμ) (hElb ν hν) I J hI hJ f,
        fun {μ} hμ X => Tp.onto (hEl hμ) (hElb μ hμ) X,
        fun {μ ν} hμ hν I J _ _ _ _ _ _ hI hJ {α} hαμ hαν v t U hU ρ =>
          Tp.natural_of_preserved E.R hEl hElb
            (fun {α μ ν} hμ hν X Y xs ys => E.DEq hμ hν X Y xs ys)
            (fun {α μ ν} hμ hν X Y xs ys h => RouteScheme.Receiving.DEq.symm E h)
            (fun {α μ ν κ} hμ hν hκ X Y Z xs ys zs h₁ h₂ =>
              RouteScheme.Receiving.DEq.trans E h₁ h₂)
            (fun {α μ ν} hμ hν X Y f hf xs hαμ hαν =>
              RouteScheme.Receiving.DEq.of_arrow E hμ hν f hf xs hαμ hαν)
            hμ hν I J hI hJ hαμ hαν v t U hU ρ⟩ }

end
end AEC
end

/-! ### From infra_11_7_assemble_package -/
section
/-!
- result: Proposition 11.7 (Conditional working package), assembly (Stage B10)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:373-501
- excerpt: "On an unbounded further class of sufficiently closed levels, it satisfies the full
  working package of Definition 5.2, with its actual system isomorphisms and its arrows from
  Definition 11.1. The resulting diagrams, saturation, and calculus include mixed arrows between
  eligible levels, and the output class retains the eligible-subclass hypothesis."

`infra_11_7_package` has the statement of `infra_11_7_objects`. The steps follow the proof in
the text:
1. "The structural conditions are Lemma 11.5": the structural pre-scheme `P`
   (`infra_11_7_prescheme`) on a tail of the input class, and its chain unions
   (`GLPreScheme.chain_union_arrows_linear`).
2. "Proposition 11.6 supplies term presentations and mixed presentation arrows before
   categoricity. By the assumed categoricity, every object at an input level is isomorphic to
   its presentation": `GLPreScheme.exists_termPresentations`.
3. Uniform orbit bounds and eventual reversal at each arity: `GLPreScheme.orbit_bound`,
   `GLPreScheme.reversal_on`.
4. "Mixed Löwenheim–Skolem closure also has the required form": `GLPreScheme.mixed_downward`.
5. "We now apply the first route of Proposition 5.8": the pre-scheme above the thresholds is a
   `RouteScheme`; the receiving levels are the levels of countable cofinality of that tail that
   are strictly closed under the choice `upLevel` of an input level above the stabilization
   threshold ("Choose receiving levels which remain eligible, are strictly closed under the
   resulting arity bounds, and have sufficiently large smaller input levels below them for every
   bounded request"). The scheme is `RouteScheme.Receiving.scheme`, with diagrams, homogeneity,
   the count bound, saturation (`scheme_saturated`) and naturality
   (`TermPresentations.scheme_presentations`).
6. "It remains to check the additional exhaustion condition": `scheme_exhaustion`, with the
   finite criterion of Lemma 11.4 in `GLPreScheme.permitted_of_local`.
7. The output class is an eligible subclass of the input class (Convention 5.3: tail, countable
   cofinality, closure under a bound).

The faces are those of the pre-scheme: the object `X` is read as the pointed system
`P.face X`, with the identity identification of vertices, so `permitted` is literally "there
is an arrow of `G_L` with these vertex maps".
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

theorem infra_11_7_package (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (E T : Set Cardinal.{u})
    (hT : EligibleSubclass E T) (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ) :
    ∃ W : WorkingScheme K (glShape n), IsWorkingPackage W ∧ EligibleSubclass T W.eligible ∧
      (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
      ∃ face : ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ), GLFace D W hμ X n L,
      (∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
        (face μ hμ X).G.UniformAt μ ∧ (face μ hμ X).F.vertex = glVertex n) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (G : GeometricSystem K n L) (PG : G.IsPointed D),
        G.UniformAt μ →
        ∃ (X : W.Object μ hμ) (φ : GeometricArrow K G (face μ hμ X).G),
          φ.IsPointed PG (face μ hμ X).PG ∧ (∀ t, Function.Bijective (φ.onVertex t)) ∧
          ∀ s (hs : s ∈ L), φ.onVertex s '' G.piece s hs = (face μ hμ X).G.piece s hs) ∧
      (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ) (Y : W.Object ν hν)
        (sf : SystemArrow K (glShape n) (W.asSystem hμ X) (W.asSystem hν Y)),
        W.permitted (X := X) (Y := Y) sf ↔
          ∃ f : PointedSystemMap (face μ hμ X).PG (face ν hν Y).PG,
            SchemeFacesAgreeP f sf (face μ hμ X).F (face ν hν Y).F) ∧
      (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ) (Y : W.Object ν hν)
        (f : PointedSystemMap (face μ hμ X).PG (face ν hν Y).PG),
        ∃ sf : SystemArrow K (glShape n) (W.asSystem hμ X) (W.asSystem hν Y),
          SchemeFacesAgreeP f sf (face μ hμ X).F (face ν hν Y).F) := by
  classical
  -- 1. the structural pre-scheme (Lemma 11.5)
  obtain ⟨P, hP⟩ := infra_11_7_prescheme K D hD hD0 hls0 hL E T hT hcat
  have hPT : P.eligible ⊆ T := hP.1
  have hcatP : ∀ μ ∈ P.eligible, GLCategoricalAt D n L μ := fun μ hμ => hcat μ (hPT hμ)
  -- 4. mixed downward closure; 2. term presentations
  obtain ⟨bd, hdown⟩ := GLPreScheme.mixed_downward K D hD hD0 hls0 hL T hcat P hPT
  obtain ⟨bT, ⟨Tp⟩⟩ := GLPreScheme.exists_termPresentations K D hD hD0 hls0 hL P T hPT hcat
  let b : Cardinal.{u} := bd ⊔ bT ⊔ D.lam0
  have hbd : bd ≤ b := le_sup_left.trans le_sup_left
  have hbT : bT ≤ b := le_sup_right.trans le_sup_left
  have hb0 : D.lam0 ≤ b := le_sup_right
  -- 5. the input of the first route of Proposition 5.8
  let A : RouteScheme K (glShape n) := P.routeScheme b hcatP
    (fun {μ ν} hμ hν X ι occ hb hνμ hι => hdown hμ hν X ι occ (hbd.trans hb) hνμ hι)
    (fun σ => GLPreScheme.reversal_on K D hD hD0 hls0 hL T hcat P hPT σ)
    (fun α => GLPreScheme.orbit_bound K D hD hD0 hls0 hL T hcat P hPT α)
    (fun {μ} hμ hb X Y F hF => P.permitted_of_local hD hls0 hμ (hb0.trans hb) X Y F (fun s => by
      obtain ⟨κ, hκ, hκb, rest⟩ := hF s
      exact ⟨κ, hκ, hb0.trans hκb, rest⟩))
  -- the receiving levels
  let R : Set Cardinal.{u} :=
    {μ ∈ {μ ∈ eligibleTail P.eligible b | Ordinal.cof μ.ord = ℵ₀} | ∀ σ < μ, A.upLevel σ < μ}
  have hR : EligibleSubclass T R :=
    ((hP.tail b).countableCofinality).strictlyClosedUnder A.upLevel
  let Ev : RouteScheme.Receiving A := RouteScheme.Receiving.ofLevels A R
    (fun μ hμ => hμ.1.1) hR.2.1 (fun μ hμ => hμ.1.2)
    (fun μ hμ σ hσ => ⟨A.upLevel σ, A.upLevel_mem σ, A.Theta_le_upLevel σ, hμ.2 σ hσ⟩)
  let W : WorkingScheme K (glShape n) := Ev.scheme Tp.template
  have hRP : ∀ {μ : Cardinal.{u}}, μ ∈ R → μ ∈ P.eligible := fun hμ => hμ.1.1.1
  have hR0 : ∀ {μ : Cardinal.{u}}, μ ∈ R → D.lam0 ≤ μ := fun hμ => hb0.trans hμ.1.1.2
  -- chain unions (Lemma 11.5)
  have hunion : HasChainUnions W :=
    { union := fun {μ} hμ index _ _ obj le hle hid hcomp hA => by
        obtain ⟨U, incl, h1, h2, h3, h4⟩ := P.chain_union_arrows_linear hD hls0 hL (hRP hμ)
          (hR0 hμ) index obj le hle hid hcomp hA
        exact ⟨U, incl, h1, h2, h3, fun {ν} hν Z toZ htoZ hc hμν =>
          h4 (hRP hν) Z toZ htoZ hc hμν⟩ }
  have hpres : HasTermPresentations W :=
    Tp.scheme_presentations b hbT hcatP _ _ _ _ Ev
  have hpack : IsWorkingPackage W :=
    ⟨hunion, Ev.scheme_mixedDownward Tp.template, Ev.scheme_saturated Tp.template,
      Ev.scheme_exhaustion Tp.template, hpres⟩
  refine ⟨W, hpack, hR, fun μ hμ => P.nonempty μ (hRP hμ),
    fun μ hμ X => ⟨P.face (hRP hμ) X, P.point (hRP hμ) X,
      ⟨glVertex n, fun v => Equiv.refl _⟩⟩, ?_, ?_, ?_, ?_⟩
  · exact fun μ hμ X => ⟨P.uniform (hRP hμ) X, rfl⟩
  · exact fun μ hμ G PG hG => P.realize μ (hRP hμ) G PG hG
  · intro μ ν hμ hν X Y sf
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨f, fun v => ⟨rfl, fun x => rfl⟩⟩
    · rintro ⟨f, hf⟩
      refine (P.permitted_iff X Y sf).mpr ⟨f, fun t => ?_⟩
      ext x
      obtain ⟨h, hx⟩ := hf ⟨t⟩
      exact (hx x).symm
  · intro μ ν hμ hν X Y f
    exact ⟨f.toSystemArrow, fun v => ⟨rfl, fun x => rfl⟩⟩

end
end AEC
end

/-! ### From infra_11_7_objects -/
section
/-!
- result: Proposition 11.7 (Conditional working package)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:390-395
- step: Proposition 11.6 supplies term presentations and mixed presentation arrows before categoricity.
- arrows: On an unbounded further class of sufficiently closed levels, it satisfies the full working package of Definition 5.2, with its actual system isomorphisms and its arrows from Definition 11.1. (The face `face X` is the scheme's own presentation of `X` as a pointed geometric system; permitted arrows are the pointed geometric arrows read through these faces.)
- excerpt: Proof. The structural conditions are Lemma 11.5. Proposition 11.6 supplies term presentations and mixed presentation arrows before categoricity. By the assumed categoricity, every object at an input level is isomorphic to its presentation.

**Proof notes (Dec 14, final).** The theorem is proved, with no `sorry` and no hypothesis beyond
those of the statement; the proof is `infra_11_7_package` (`infra_11_7_assemble_package.lean`).

*Statement.* Repaired earlier (Stage A of the 11.7 repair plan): the scheme lives on the fixed
shape `glShape n` of Definition 11.1, and a uniform pointed system is realized by an object up to
isomorphism (aec.tex 4428 "isomorphic to its presentation"), not literally. Unchanged here.

*Route, following `text.md:110`–`132`.*
1. "The structural conditions are Lemma 11.5": `infra_11_7_prescheme` (objects are codes, arrows
   are the `PointedSystemMap`s read through the faces), `GLPreScheme.chain_union_arrows_linear`
   (chain unions over arbitrary linear orders).
2. Term presentations and "every object ... is isomorphic to its presentation":
   `GLPreScheme.exists_termPresentations` (`infra_11_7_template*.lean`).
3. Orbit bound and reversal (`text.md:116`–`120`): `infra_11_7_orbit_bound`,
   `infra_11_7_reversal_on`, read for the pre-scheme by `GLPreScheme.orbit_bound`
   (`infra_11_7_assemble_route.lean`) and `GLPreScheme.reversal_on`.
4. Mixed downward closure (`text.md:122`): `GLPreScheme.mixed_downward`.
5. "We now apply the first route of Proposition 5.8" (`text.md:124`–`128`). The Lean
   `proposition_5_8` is only a residual, so the first route is formalized here, for an abstract
   input `RouteScheme` (objects, arrows, categoricity, mixed downward closure, reversal, orbit
   bound, finite character of the arrow condition):
   - `infra_11_7_diagrams.lean`: the level-`κ` comparison `RouteScheme.Cmp` (a list lies in a
     level-`κ` subobject; two choices lie in a third; reversal makes it symmetric);
   - `infra_11_7_diagrams_stab.lean`: stabilization of the comparisons by the `b⁺`-chain of
     strict refinements (`RouteScheme.Jump.false`, `exists_stab`), and the monotone bound `Theta`;
   - `infra_11_7_diagrams_iso.lean`: the stabilized comparison `SCmp` and homogeneity at a
     receiving level of countable cofinality by countable alternating matching
     (`exists_iso_of_match`);
   - `infra_11_7_diagrams_scheme.lean`: receiving levels, `Receiving.DEq`, the `WorkingScheme`
     `Receiving.scheme` with all diagram fields, including `diagram_iso` and
     `diagram_count_bound`;
   - `infra_11_7_saturation.lean`: `IsSaturated`;
   - `infra_11_7_natural.lean`: `HasTermPresentations`, with naturality from
     `TermPresentations.natural_of_preserved` (order amalgamation).
6. Exhaustion (`text.md:130`): `infra_11_7_exhaustion.lean`. `Receiving.scheme_exhaustion`
   handles each finite tuple at a stage containing it, where the diagram match is realized by a
   system isomorphism; `GLPreScheme.permitted_of_local` is the finite relative-independence
   criterion of Lemma 11.4 (`infra_11_4_extend_of_preserves`).
7. The output class: the levels `μ ≥ b` of the pre-scheme of countable cofinality with
   `upLevel σ < μ` for all `σ < μ`, where `upLevel σ` is an input level above the stabilization
   bound `Theta σ` (`text.md:128` "Choose receiving levels which remain eligible, are strictly
   closed under the resulting arity bounds, and have sufficiently large smaller input levels
   below them for every bounded request"). It is an eligible subclass of `T` by
   `EligibleSubclass.tail`, `.countableCofinality` and `.strictlyClosedUnder` (Convention 5.3).

*Differences from the wording of the text; none changes a hypothesis.*
- Projections between comparison levels are onto (`text.md:126`, `AEC/Section5/text.md:130`
  "an object at level κ embeds into one at level γ by identifying it with a chart and using an
  order arrow"): `RouteScheme.exists_up` uses categoricity at `κ` and a level-`κ` section of an
  object of level `γ` (mixed downward closure) instead of the chart.
- Lists are measured by the number of their distinct entries, so that reversal and
  stabilization apply to lists indexed by any type.
- `WorkingScheme.DiagramEq` is a relation on lists of every length and `IsSaturated` allows a
  witness in an object of any level, also a smaller one, where the witness need not be bounded.
  Definition 5.2(3) speaks of bounded lists and of witnesses at larger levels only. To meet the
  Lean clauses as stated, diagrams are read after one fixed arrow `X → lift X` into an object of
  a higher input level; on lists bounded at the level of their object this is the stabilized
  comparison of the text (`Receiving.DEq_iff_scmp`). The realization in the saturation clause is
  found in the given object (`Z = X`).
- "The union is a bijection preserving and reflecting every atomic formula, hence an
  isomorphism of systems" (`AEC/Section5/text.md:134`): that the union is an arrow of `G_L` is
  proved by the finite criterion of Lemma 11.4 (`GLPreScheme.permitted_of_local`), using that
  arrows preserve and reflect relative independence; the same statement gives exhaustion.
- Structural isomorphisms of the scheme are the arrows of `G_L` that are bijective at every
  vertex ("its actual system isomorphisms").

*Not used.* Theorem 1.3, Theorem 14.5, Proposition 5.9, and the `True` placeholders
`infra_11_7_*` of `ResultsSupport.lean`. Strong-limit closure of the receiving levels is not
needed by this proof and is not imposed.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_11_7_remaining -/
section
/-!
# Proposition 11.7

Objects come from the tiled presentations and categoricity. Arrows are the pointed geometric
arrows of Definition 11.1.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_7_assemble`. -/
theorem infra_11_7_remaining (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
    (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (E T : Set Cardinal.{u})
    (hT : EligibleSubclass E T) (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ) :
    ∃ W : WorkingScheme K (glShape n), IsWorkingPackage W ∧ EligibleSubclass T W.eligible ∧
      (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
      ∃ face : ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ), GLFace D W hμ X n L,
      (∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
        (face μ hμ X).G.UniformAt μ ∧ (face μ hμ X).F.vertex = glVertex n) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (G : GeometricSystem K n L) (PG : G.IsPointed D),
        G.UniformAt μ →
        ∃ (X : W.Object μ hμ) (φ : GeometricArrow K G (face μ hμ X).G),
          φ.IsPointed PG (face μ hμ X).PG ∧ (∀ t, Function.Bijective (φ.onVertex t)) ∧
          ∀ s (hs : s ∈ L), φ.onVertex s '' G.piece s hs = (face μ hμ X).G.piece s hs) ∧
      (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ) (Y : W.Object ν hν)
        (sf : SystemArrow K (glShape n) (W.asSystem hμ X) (W.asSystem hν Y)),
        W.permitted (X := X) (Y := Y) sf ↔
          ∃ f : PointedSystemMap (face μ hμ X).PG (face ν hν Y).PG,
            SchemeFacesAgreeP f sf (face μ hμ X).F (face ν hν Y).F) ∧
      (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ) (Y : W.Object ν hν)
        (f : PointedSystemMap (face μ hμ X).PG (face ν hν Y).PG),
        ∃ sf : SystemArrow K (glShape n) (W.asSystem hμ X) (W.asSystem hν Y),
          SchemeFacesAgreeP f sf (face μ hμ X).F (face ν hν Y).F) := by
  have infra_11_7_objects (K : AbstractElementaryClass.{u}) [CategoricalInUnboundedlyMany K]
      (D : MinimalTypeData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : lsNumber K ≤ D.lam0) {n : ℕ}
      {L : Set (Finset (Fin n))} (hL : Admissible n L)
      (E T : Set Cardinal.{u})
      (hT : EligibleSubclass E T) (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ) :
      ∃ W : WorkingScheme K (glShape n), IsWorkingPackage W ∧ EligibleSubclass T W.eligible ∧
        (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
        ∃ face : ∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ), GLFace D W hμ X n L,
        (∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
          (face μ hμ X).G.UniformAt μ ∧ (face μ hμ X).F.vertex = glVertex n) ∧
        (∀ μ (hμ : μ ∈ W.eligible) (G : GeometricSystem K n L) (PG : G.IsPointed D),
          G.UniformAt μ →
          ∃ (X : W.Object μ hμ) (φ : GeometricArrow K G (face μ hμ X).G),
            φ.IsPointed PG (face μ hμ X).PG ∧ (∀ t, Function.Bijective (φ.onVertex t)) ∧
            ∀ s (hs : s ∈ L), φ.onVertex s '' G.piece s hs = (face μ hμ X).G.piece s hs) ∧
        (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ) (Y : W.Object ν hν)
          (sf : SystemArrow K (glShape n) (W.asSystem hμ X) (W.asSystem hν Y)),
          W.permitted (X := X) (Y := Y) sf ↔
            ∃ f : PointedSystemMap (face μ hμ X).PG (face ν hν Y).PG,
              SchemeFacesAgreeP f sf (face μ hμ X).F (face ν hν Y).F) ∧
        (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible) (X : W.Object μ hμ) (Y : W.Object ν hν)
          (f : PointedSystemMap (face μ hμ X).PG (face ν hν Y).PG),
          ∃ sf : SystemArrow K (glShape n) (W.asSystem hμ X) (W.asSystem hν Y),
            SchemeFacesAgreeP f sf (face μ hμ X).F (face ν hν Y).F) :=
    infra_11_7_package K D hD hD0 hls0 hL E T hT hcat
  exact infra_11_7_objects K D hD hD0 hls0 hL E T hT hcat

end
end AEC
end
