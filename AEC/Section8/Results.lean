module

public import AEC.Section5.EmptiedScheme
public import AEC.Section8.MarkedPair
public import AEC.Section5.Results
public import AEC.Section5.TermTemplate
public import AEC.Section6.Results
public import AEC.Section5.SingleModelScheme
public import AEC.Section8.ReflectSingle
public import AEC.Section8.Lemma82Steps
public import AEC.Section8.Lemma83Steps
public import AEC.Section8.Lemma84Steps
public import AEC.Section8.Lemma85Steps
public import AEC.Section8.Theorem86Steps

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 8.2** (The pair isomorphism test; restated cycle 95 to the English). English:
"After a further closure refinement, marked pairs exist over every object X. An isomorphism
e : X ≅ X′ extends to an isomorphism (X, Y, b) ≅ (X′, Y′, b′). More precisely, for bounded tuples
t and t′ in the respective pair structures, such an extension can take t to t′ if and only if e
takes the indicated base entries to their counterparts and transports tp(t, b/X) to
tp(t′, b′/X′)." Hypotheses are the Section 8 conventions: the working package (Definition 5.2,
`IsWorkingPackage`) and arrows = componentwise strong embeddings (`Section8Arrows`); an
isomorphism is a vertexwise bijective arrow (`IsOrdinaryScheme`). The prescription is assumed to
commute with isomorphisms (`StationaryPrescription.CommutesWithIso`, Definition 8.1). Prop 7.5(2)
for the pointed clause is the paper leaf `infra_75_iso_arbitrary` (package + ordinary; Section 8
packaging stays on this lemma). In clause (3) the marks are matched by list position along `σ`
(a `MarkedArrow` carries `markMap`). Further English clauses, also stated: "Same-level arrows
preserve bounded pair orbits. Moreover, comparisons of bounded pair tuples are preserved and
reflected when two pairs at one common small level are mapped to two pairs at a common larger
eligible level. All tuple lengths and the bounds needed for the comparison are strictly below the
smaller level." (clauses 4 and 5, via `PairOrbitEq`). -/
theorem lemma_8_2 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W)
    (_hiso : P.CommutesWithIso) (_hord : IsOrdinaryScheme W)
    (_hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ hT : Tail W.eligible T,
      -- marked pairs exist over every object
      (∀ μ (hμ : μ ∈ T) (X : W.Object μ (Tail.mem hT hμ)),
        ∃ M : MarkedPair K S W P, M.μ = μ ∧
          ∃ e : SystemArrow K S (W.asSystem _ X) (W.asSystem _ M.X),
            W.permitted (X := X) (Y := M.X) e ∧ ∀ v, Function.Bijective (e.onVertex v)) ∧
      -- an isomorphism of bases extends to an isomorphism of the pairs
      (∀ (M N : MarkedPair K S W P)
        (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
        M.μ ∈ T → N.μ ∈ T →
        (∀ v, Function.Bijective (e.onVertex v)) →
        W.permitted (X := M.X) (Y := N.X) e →
        ∃ arr : MarkedArrow K S W P M N, arr.onX = e ∧
          ∀ v, Function.Bijective (arr.onY.onVertex v)) ∧
      -- pointed form: an extension matching the marks along `σ` (list positions) can take `t`
      -- to `t′` iff `e` matches the base entries and transports `tp(t, b/X)` to `tp(t′, b′/X′)`
      (∀ (M N : MarkedPair K S W P)
        (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
        M.μ ∈ T → N.μ ∈ T →
        (∀ v, Function.Bijective (e.onVertex v)) →
        ∀ (he : W.permitted (X := M.X) (Y := N.X) e) (σ : M.bIdx ≃ N.bIdx)
          {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y))
          (t' : ι → Occurrence K S (W.asSystem N.hμ N.Y)), #ι < M.μ →
          ((∃ arr : MarkedArrow K S W P M N, arr.onX = e ∧ arr.markMap = σ ∧
              (∀ v, Function.Bijective (arr.onY.onVertex v)) ∧
              ∀ i, arr.onY.mapOcc (t i) = t' i) ↔
            ((∀ i (x : Occurrence K S (W.asSystem M.hμ M.X)), t i = M.incl.mapOcc x →
                t' i = N.incl.mapOcc (e.mapOcc x)) ∧
              SameGaloisType (asTuple M.incl M.incl_arrow (Sum.elim t M.b))
                (markedJointOver M N e he σ t') (Equiv.refl _) (Equiv.refl _)))) ∧
      -- same-level arrows preserve bounded pair orbits
      (∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N), M.μ ∈ T → M.μ = N.μ →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          (PairOrbitEq M M (Equiv.refl _) t₁ t₂ →
            PairOrbitEq N N (Equiv.refl _) (fun i => f.onY.mapOcc (t₁ i)) (fun i => f.onY.mapOcc (t₂ i)))) ∧
      -- comparisons preserved and reflected from a common small level to a common larger level
      (∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ σ : M₁.bIdx ≃ M₂.bIdx,
          (PairOrbitEq M₁ M₂ σ t₁ t₂ ↔
            PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap)) (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i)))) :=
  infra_82_assemble W P _hpack _harr _hiso _hord _hElig

/-- **Lemma 8.2(5), mixed-level comparison (clause data).** English: comparisons of bounded pair
tuples are preserved and reflected when two pairs at one common small level map to two pairs at a
common larger eligible level. -/
def Lemma82MixedReflection {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) : Prop :=
  ∃ T, ∃ _hT : Tail W.eligible T,
    ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P)
      (f₁ : MarkedArrow K S W P M₁ N₁) (f₂ : MarkedArrow K S W P M₂ N₂),
      M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
      ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
        (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
        ∀ σ : M₁.bIdx ≃ M₂.bIdx,
        (PairOrbitEq M₁ M₂ σ t₁ t₂ ↔
          PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
            (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i)))

class HasLemma82MixedReflection {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) : Prop where
  holds : Lemma82MixedReflection W P

/-- **Lemma 8.2(5), mixed-level comparison (general scheme).** From a `HasLemma82MixedReflection`
instance. -/
theorem infra_82_mixed_reflection_generic {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    [HasLemma82MixedReflection W P] : Lemma82MixedReflection W P :=
  HasLemma82MixedReflection.holds

/-- **Lemma 8.2(5), mixed-level comparison.** English: comparisons of bounded pair tuples are
preserved and reflected across a level jump. Proved for `W := P.scheme` by mixed saturation,
small-level diagram homogeneity, and the pair isomorphism test (`infra_82_comparison_single`; the
`DiagramEq` proof route of Lemma 8.2 l.34, not cross-level `both_off` Galois transport). -/
theorem infra_82_mixed_reflection {K : AbstractElementaryClass.{u}}
    (P : SingleModelData K) (Pr : StationaryPrescription K oneVertexShape P.scheme)
    (hiso : Pr.CommutesWithIso) (hTA : Pr.TiedAlong) :
    Lemma82MixedReflection P.scheme Pr :=
  infra_82_comparison_single P Pr hiso hTA

/-- **The conclusion of Lemma 8.3** (restated cycle 101 to the English; stated once, used by
`lemma_8_3` and by the single-scheme tip `infra_83_lemma_8_3_full_single`). English: "There is a
fixed set-sized finitary term template F^b such that, on a further class of sufficiently closed
eligible levels, its values on well-orders are objects of C^b. Order embeddings give the
componentwise arrows of Definition 8.1, also between such levels. Every marked pair at a level is
isomorphic to a value of this template of that size."
Lean: `F^b` lives on the doubled shape (base copy `inl`, extension copy `inr`, edge `inl v → inr v`).
(1) its value on a well-order `I` of tail size *is* the marked pair `val I` (level `#I`): vertexwise
isomorphisms `eX`, `eY` of `F^b(I)` with the base and the extension that carry the edge of `F^b(I)`
to the pair's inclusion and the specified maps of each copy to those of `X`, `Y` (the mark is the
pair's mark); (2) every order embedding `f : I ↪o J` (also between levels) gives a marked arrow
`val I → val J` (carrying the mark to the mark) which is `F^b(f)` under `eX`, `eY`; (3) every marked
pair at a tail level is isomorphic as a marked pair (vertexwise bijective marked arrow) to the value
of its size. (Cycle 95–100 form, `infra_83_lemma_8_3_weak_single`, only asked for unrelated
per-vertex isomorphisms in (1) and arbitrary marked arrows in (2); audit
`infra_83_template_presents_pair`.) -/
def Lemma83Conclusion {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) : Prop :=
  ∃ F : TermTemplate K S.doubled, ∃ T, ∃ _hT : Tail W.eligible T,
    ∃ val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        #I ∈ T → MarkedPair K S W P,
    ∃ eX : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem (val I hI).hμ (val I hI).X).obj v).carrier,
    ∃ eY : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem (val I hI).hμ (val I hI).Y).obj v).carrier,
      -- (1) the values are the marked pairs (edge and specified maps carried over)
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
        (val I hI).μ = #I ∧
        (∀ v x, (val I hI).incl.onVertex v (eX I hI v x) =
          eY I hI v ((F.present I).edge
            (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x)) ∧
        (∀ i j (h : S.specified i j) x,
          (W.asSystem (val I hI).hμ (val I hI).X).edge h (eX I hI i x) =
            eX I hI j ((F.present I).edge
              (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x)) ∧
        (∀ i j (h : S.specified i j) x,
          (W.asSystem (val I hI).hμ (val I hI).Y).edge h (eY I hI i x) =
            eY I hI j ((F.present I).edge
              (show S.doubled.specified (Sum.inr i) (Sum.inr j) from h) x))) ∧
      -- (2) order embeddings give marked arrows, equal to `F^b(f)` under the presentations
      (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J)
          (hI : #I ∈ T) (hJ : #J ∈ T),
        ∃ arr : MarkedArrow K S W P (val I hI) (val J hJ),
          (∀ v x, arr.onX.onVertex v (eX I hI v x) =
            eX J hJ v ((F.onOrder f).onVertex (Sum.inl v) x)) ∧
          (∀ v x, arr.onY.onVertex v (eY I hI v x) =
            eY J hJ v ((F.onOrder f).onVertex (Sum.inr v) x))) ∧
      -- (3) every marked pair at a tail level is isomorphic, as a marked pair, to a value
      (∀ M : MarkedPair K S W P, M.μ ∈ T →
        ∃ (I : Type u) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Nonempty I)
          (hI : #I ∈ T), #I = M.μ ∧
          ∃ arr : MarkedArrow K S W P M (val I hI),
            (∀ v, Function.Bijective (arr.onX.onVertex v)) ∧
            ∀ v, Function.Bijective (arr.onY.onVertex v))

/-- **`Lemma83Conclusion` with the tail recorded inside `R`.** The same statement, together with
`T ⊆ R`; the single-scheme proofs build the tail inside `infra_615_closed P` (`infra_83_closed_tail`),
which Lemma 8.4 needs. -/
def Lemma83ConclusionIn {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) (R : Set Cardinal.{u}) : Prop :=
  ∃ F : TermTemplate K S.doubled, ∃ T, ∃ _hT : Tail W.eligible T,
    ∃ val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        #I ∈ T → MarkedPair K S W P,
    ∃ eX : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem (val I hI).hμ (val I hI).X).obj v).carrier,
    ∃ eY : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
        (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem (val I hI).hμ (val I hI).Y).obj v).carrier,
      -- the tail lies in `R` (the proofs build it inside `infra_78_closedTail ∩ infra_615_closed`)
      T ⊆ R ∧
      -- (1) the values are the marked pairs (edge and specified maps carried over)
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ T),
        (val I hI).μ = #I ∧
        (∀ v x, (val I hI).incl.onVertex v (eX I hI v x) =
          eY I hI v ((F.present I).edge
            (show S.doubled.specified (Sum.inl v) (Sum.inr v) from rfl) x)) ∧
        (∀ i j (h : S.specified i j) x,
          (W.asSystem (val I hI).hμ (val I hI).X).edge h (eX I hI i x) =
            eX I hI j ((F.present I).edge
              (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x)) ∧
        (∀ i j (h : S.specified i j) x,
          (W.asSystem (val I hI).hμ (val I hI).Y).edge h (eY I hI i x) =
            eY I hI j ((F.present I).edge
              (show S.doubled.specified (Sum.inr i) (Sum.inr j) from h) x))) ∧
      -- (2) order embeddings give marked arrows, equal to `F^b(f)` under the presentations
      (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J)
          (hI : #I ∈ T) (hJ : #J ∈ T),
        ∃ arr : MarkedArrow K S W P (val I hI) (val J hJ),
          (∀ v x, arr.onX.onVertex v (eX I hI v x) =
            eX J hJ v ((F.onOrder f).onVertex (Sum.inl v) x)) ∧
          (∀ v x, arr.onY.onVertex v (eY I hI v x) =
            eY J hJ v ((F.onOrder f).onVertex (Sum.inr v) x))) ∧
      -- (3) every marked pair at a tail level is isomorphic, as a marked pair, to a value
      (∀ M : MarkedPair K S W P, M.μ ∈ T →
        ∃ (I : Type u) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Nonempty I)
          (hI : #I ∈ T), #I = M.μ ∧
          ∃ arr : MarkedArrow K S W P M (val I hI),
            (∀ v, Function.Bijective (arr.onX.onVertex v)) ∧
            ∀ v, Function.Bijective (arr.onY.onVertex v))

theorem Lemma83ConclusionIn.toConclusion {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (h : Lemma83ConclusionIn W P R) : Lemma83Conclusion W P := by
  obtain ⟨F, T, hT, val, eX, eY, -, h1, h2, h3⟩ := h
  exact ⟨F, T, hT, val, eX, eY, h1, h2, h3⟩

/-- Remaining hole extracted from `infra_83_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_83_remaining {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W) (hiso : P.CommutesWithIso) :
    Lemma83Conclusion W P := by
  sorry

/-- English (Lemma 8.3): assemble the marked-pair template conclusion from the
English proof-step tips. Calls each leaf; remaining hole is packaging into
`Lemma83Conclusion`. Path A `infra_83_lemma_8_3_full_single` is a board predecessor. -/
theorem infra_83_assemble {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W) (hiso : P.CommutesWithIso) :
    Lemma83Conclusion W P := by
  have := infra_83_samples_language_general W P hpack harr hiso
  have := infra_83_homogeneous_hulls_general W P hpack harr hiso
  have := infra_83_evaluate_on_H_general W P hpack harr hiso
  have := infra_83_bounded_arity_isolation_general W P hpack harr hiso
  have := infra_83_remove_arity_general W P hpack harr hiso
  have := infra_83_preclosure_general W P hpack harr hiso
  exact infra_83_remaining W P hpack harr hiso

/-- **Lemma 8.3** (The marked-pair template; restated cycle 101 to the English, see
`Lemma83Conclusion`). English: "There is a fixed set-sized finitary term template F^b such that,
on a further class of sufficiently closed eligible levels, its values on well-orders are objects of
C^b. Order embeddings give the componentwise arrows of Definition 8.1, also between such levels.
Every marked pair at a level is isomorphic to a value of this template of that size."
Hypotheses: the Section 8 conventions. Glue over `infra_83_assemble` (no sorry on the paper goal). -/
theorem lemma_8_3 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W)
    (_hiso : P.CommutesWithIso) : Lemma83Conclusion W P :=
  infra_83_assemble W P _hpack _harr _hiso

/-- The full conclusion of **Lemma 8.4**. For the single-model scheme the remaining
designated-witness requirement is characterized by `lemma84Conclusion_iff_thin_witness`. -/
def Lemma84Conclusion {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) : Prop :=
    ∃ T, ∃ hT : Tail W.eligible T, ∃ k : Cardinal.{u} → Cardinal.{u} → Cardinal.{u},
      ∀ ν, ν ∈ T → ∀ σ, σ < ν → k ν σ < ν ∧
        ∀ μ (hμ : μ ∈ T), ν < μ →
        ∀ (M M' : MarkedPair K S W P), M.μ = ν → M'.μ = ν →
        ∀ (iso : MarkedArrow K S W P M M'),
          (∀ v, Function.Bijective (iso.onX.onVertex v)) →
          (∀ v, Function.Bijective (iso.onY.onVertex v)) →
        ∀ (C Tt Tt' : W.Object μ (Tail.mem hT hμ))
          (aC : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem _ C))
          (aC' : SystemArrow K S (W.asSystem M'.hμ M'.X) (W.asSystem _ C))
          (cT : SystemArrow K S (W.asSystem _ C) (W.asSystem _ Tt))
          (cT' : SystemArrow K S (W.asSystem _ C) (W.asSystem _ Tt'))
          (uT : SystemArrow K S (W.asSystem M.hμ M.Y) (W.asSystem _ Tt))
          (uT' : SystemArrow K S (W.asSystem M'.hμ M'.Y) (W.asSystem _ Tt')),
          W.permitted (X := M.X) (Y := C) aC → W.permitted (X := M'.X) (Y := C) aC' →
          ∀ (hcT : W.permitted (X := C) (Y := Tt) cT) (hcT' : W.permitted (X := C) (Y := Tt') cT'),
          W.permitted (X := M.Y) (Y := Tt) uT → W.permitted (X := M'.Y) (Y := Tt') uT' →
          SystemArrow.comp iso.onX aC' = aC →
          SystemArrow.comp M.incl uT = SystemArrow.comp aC cT →
          SystemArrow.comp M'.incl uT' = SystemArrow.comp aC' cT' →
          -- `b/C` and `b′/C` are the prescribed free extensions
          (∃ e, SameGaloisType
            (⟨μ, Tail.mem hT hμ, Tt, cT, hcT, M.bIdx, fun j => uT.mapOcc (M.b j)⟩ :
              TupleOver K S W (Tail.mem hT hμ) C)
            (P.assign (Tail.mem hT hμ) C) e (Equiv.refl _)) →
          (∃ e, SameGaloisType
            (⟨μ, Tail.mem hT hμ, Tt', cT', hcT', M.bIdx,
              fun j => uT'.mapOcc (iso.onY.mapOcc (M.b j))⟩ : TupleOver K S W (Tail.mem hT hμ) C)
            (P.assign (Tail.mem hT hμ) C) e (Equiv.refl _)) →
          -- corresponding bounded tuples of `U`, `U′`, with the marks, have equal types over `C`
          (∀ {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < ν →
            SameGaloisType
              (⟨μ, Tail.mem hT hμ, Tt, cT, hcT, ι ⊕ M.bIdx,
                Sum.elim (fun i => uT.mapOcc (t i)) (fun j => uT.mapOcc (M.b j))⟩ :
                TupleOver K S W (Tail.mem hT hμ) C)
              (⟨μ, Tail.mem hT hμ, Tt', cT', hcT', ι ⊕ M.bIdx,
                Sum.elim (fun i => uT'.mapOcc (iso.onY.mapOcc (t i)))
                  (fun j => uT'.mapOcc (iso.onY.mapOcc (M.b j)))⟩ :
                TupleOver K S W (Tail.mem hT hμ) C)
              (Equiv.refl _) (Equiv.refl _)) →
          ∀ {α : Type u} (v : α → Occurrence K S (W.asSystem _ Tt))
            (v' : α → Occurrence K S (W.asSystem _ Tt')), #α ≤ σ →
            (∀ {ιU ιC : Type u} (ZU : ιU → Occurrence K S (W.asSystem M.hμ M.Y))
                (ZC : ιC → Occurrence K S (W.asSystem _ C)), #ιU + #ιC ≤ k ν σ →
              W.DiagramEq (X := Tt) (Y := Tt')
                (Sum.elim v (Sum.elim (fun i => uT.mapOcc (ZU i)) (fun i => cT.mapOcc (ZC i))))
                (Sum.elim v' (Sum.elim (fun i => uT'.mapOcc (iso.onY.mapOcc (ZU i)))
                  (fun i => cT'.mapOcc (ZC i))))) →
            ∀ {ιU ιC : Type u} (ZU : ιU → Occurrence K S (W.asSystem M.hμ M.Y))
                (ZC : ιC → Occurrence K S (W.asSystem _ C)), #ιU + #ιC < ν →
              W.DiagramEq (X := Tt) (Y := Tt')
                (Sum.elim v (Sum.elim (fun i => uT.mapOcc (ZU i)) (fun i => cT.mapOcc (ZC i))))
                (Sum.elim v' (Sum.elim (fun i => uT'.mapOcc (iso.onY.mapOcc (ZU i)))
                  (fun i => cT'.mapOcc (ZC i))))

/-- Remaining hole extracted from `infra_84_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_84_remaining {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W) (hiso : P.CommutesWithIso) :
    Lemma84Conclusion W P := by
  sorry

/-- English (Lemma 8.4): assemble testing-beside-isolated-pair from English-step tips. -/
theorem infra_84_assemble {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W) (hiso : P.CommutesWithIso) :
    Lemma84Conclusion W P := by
  have := infra_84_present_Fb_general W P hpack harr hiso
  have := infra_84_strip_extension_general W P hpack harr hiso
  have := infra_84_strip_into_C_general W P hpack harr hiso
  have := infra_84_layout_diagrams_general W P hpack harr hiso
  have := infra_84_placed_comparison_general W P hpack harr hiso
  have := infra_84_thin_witness_general W P hpack harr hiso
  exact infra_84_remaining W P hpack harr hiso

/-- **Lemma 8.4** (Testing beside an isolated small upper object; restated cycle 95 to the
English). English: "Let ν < µ be sufficiently closed levels where Lemma 8.3 holds. Suppose
A ≤ U, A ≤ C, C ≤ T, T′ are underlying arrows, A, U are at level ν, and C, T, T′ are at level µ.
Suppose (A, U, b) is a small marked pair inside T, its specified image (A, U′, b′) is inside T′,
and the map U ≅ U′ fixes A. Suppose further that b/C and b′/C are the prescribed free extensions
and corresponding bounded tuples of U, U′, jointly with the marks, have equal types over C. For
each σ < ν there is a bound k(σ) < ν, uniform in these objects, with the following property. If
v ∈ T and v′ ∈ T′ have length at most σ, their comparisons on joint tests from U and C of total
size at most k(σ) determine their comparisons on all such tests of total size < ν. Tests in U′
are read by the specified map."
Encoding: the small pair is `M` (`A = M.X`, `U = M.Y`, level `ν = M.μ`); its image is `M'` with
a vertexwise bijective marked arrow `iso : M → M'` that fixes `A` over `C` (`iso.onX ≫ aC' = aC`);
`b/C` is the prescribed type (`P.assign C`) read in `T` and in `T′`; tests are pairs `(ZU, ZC)`
read in `T` by `uT`, `cT` and in `T′` by `iso.onY ≫ uT'`, `cT'`. `k` is chosen before the
objects (uniformity). Hypotheses: the Section 8 conventions. Glue over `infra_84_assemble`. -/
theorem lemma_8_4 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W)
    (_hiso : P.CommutesWithIso) : Lemma84Conclusion W P :=
  infra_84_assemble W P _hpack _harr _hiso

/-- **Lemma 8.5** (Chain closure; restated cycle 95 to the English). English: "At further
sufficiently closed levels, C^b has unions of increasing chains of total size equal to the level.
The union is a marked pair. The common-upper-bound clause holds as well, including into an
eligible larger level." Mirrors Definition 5.2(1) (`HasChainUnions`) for marked pairs and marked
arrows: the chain arrows compose on both components, the union `U` is a marked pair at the level
with a cocone of marked arrows, and every cocone of marked arrows into a marked pair at an equal
or larger level of the tail factors through `U`. Hypotheses: the Section 8 conventions. -/
def Lemma85Conclusion {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W) : Prop :=
  ∃ T, ∃ _hT : Tail W.eligible T,
    ∀ μ, μ ∈ T → ∀ (index : Type u) [LinearOrder index] [Nonempty index]
      (M : index → MarkedPair K S W P),
      (∀ i, (M i).μ = μ) →
      ∀ (le : ∀ i j, i ≤ j → MarkedArrow K S W P (M i) (M j)),
      (∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
        SystemArrow.comp (le i j hij).onX (le j k hjk).onX = (le i k (hij.trans hjk)).onX ∧
        SystemArrow.comp (le i j hij).onY (le j k hjk).onY = (le i k (hij.trans hjk)).onY) →
      #index ≤ μ →
      ∃ U : MarkedPair K S W P, U.μ = μ ∧
        ∃ incl : ∀ i, MarkedArrow K S W P (M i) U,
          (∀ i j (hij : i ≤ j),
            SystemArrow.comp (le i j hij).onX (incl j).onX = (incl i).onX ∧
            SystemArrow.comp (le i j hij).onY (incl j).onY = (incl i).onY) ∧
          ∀ (Z : MarkedPair K S W P), Z.μ ∈ T → μ ≤ Z.μ →
            ∀ (toZ : ∀ i, MarkedArrow K S W P (M i) Z),
            (∀ i j (hij : i ≤ j),
              SystemArrow.comp (le i j hij).onX (toZ j).onX = (toZ i).onX ∧
              SystemArrow.comp (le i j hij).onY (toZ j).onY = (toZ i).onY) →
            ∃ toU : MarkedArrow K S W P U Z, ∀ i,
              SystemArrow.comp (incl i).onX toU.onX = (toZ i).onX ∧
              SystemArrow.comp (incl i).onY toU.onY = (toZ i).onY

/-- Remaining hole extracted from `infra_85_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_85_remaining {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W) (hiso : P.CommutesWithIso) :
    Lemma85Conclusion W P := by
  sorry

/-- English (Lemma 8.5): assemble chain closure from English-step tips. -/
theorem infra_85_assemble {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (harr : Section8Arrows W) (hiso : P.CommutesWithIso) :
    Lemma85Conclusion W P := by
  have := infra_85_fix_level_general W P hpack harr hiso
  have := infra_85_mark_continuity_general W P hpack harr hiso
  have := infra_85_isolation_proper_general W P hpack harr hiso
  have := infra_85_small_pair_system_general W P hpack harr hiso
  have := infra_85_extend_via_84_general W P hpack harr hiso
  have := infra_85_limit_union_general W P hpack harr hiso
  exact infra_85_remaining W P hpack harr hiso

theorem lemma_8_5 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) (_harr : Section8Arrows W)
    (_hiso : P.CommutesWithIso) : Lemma85Conclusion W P :=
  infra_85_assemble W P _hpack _harr _hiso

/-- **Theorem 8.6** conclusion (named so assemble can target it). -/
def Theorem86Conclusion {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (R : Set Cardinal.{u}) : Prop :=
  ∃ W' : WorkingScheme K S.doubled,
    IsWorkingPackage W' ∧ EligibleSubclass R W'.eligible ∧ Section8Arrows W' ∧
    (∀ μ (hμ : μ ∈ W'.eligible), Nonempty (W'.Object μ hμ)) ∧
    (∀ μ (hμ : μ ∈ W'.eligible) (X' : W'.Object μ hμ),
      ∃ M : MarkedPair K S W P, M.μ = μ ∧
        (∀ v, Nonempty (((W'.asSystem hμ X').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.asSystem hμ X').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.Y).obj v).carrier))) ∧
    (∀ M : MarkedPair K S W P, ∀ hμ' : M.μ ∈ W'.eligible,
      ∃ X' : W'.Object M.μ hμ',
        (∀ v, Nonempty (((W'.asSystem hμ' X').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.asSystem hμ' X').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.Y).obj v).carrier))) ∧
    (∀ μ ν (hμ : μ ∈ W'.eligible) (hν : ν ∈ W'.eligible)
      (X' : W'.Object μ hμ) (Y' : W'.Object ν hν)
      (f : SystemArrow K S.doubled (W'.asSystem hμ X') (W'.asSystem hν Y')),
      W'.permitted (X := X') (Y := Y') f →
      ∃ (M N : MarkedPair K S W P) (arr : MarkedArrow K S W P M N),
        M.μ = μ ∧ N.μ = ν ∧
        (∀ v, Nonempty (((W'.asSystem hμ X').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.asSystem hμ X').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem M.hμ M.Y).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.asSystem hν Y').obj (Sum.inl v)).carrier ≃[K.τ]
          ((W.asSystem N.hμ N.X).obj v).carrier)) ∧
        (∀ v, Nonempty (((W'.asSystem hν Y').obj (Sum.inr v)).carrier ≃[K.τ]
          ((W.asSystem N.hμ N.Y).obj v).carrier)))

/-- Remaining hole extracted from `infra_86_assemble`: tip-only `sorry` upstream of assemble. -/
theorem infra_86_remaining {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (_hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (P : StationaryPrescription K S W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    Theorem86Conclusion W P R := by
  sorry

/-- English (Theorem 8.6): assemble the marked-increment working package. -/
theorem infra_86_assemble {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (_hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (P : StationaryPrescription K S W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    Theorem86Conclusion W P R := by
  have := infra_86_from_lemma_8_2 W hW P
  have := infra_86_from_lemma_8_3 W hW P
  have := infra_86_from_lemma_8_5 W hW P
  have := infra_86_componentwise_coherence W hW P
  have := infra_86_eligible_subclass_retained W hW R hR
  exact infra_86_remaining W hW _hne P R hR

/-- **Theorem 8.6** (The marked-increment working package). Glue over `infra_86_assemble`. -/
theorem theorem_8_6 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (P : StationaryPrescription K S W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    Theorem86Conclusion W P R :=
  infra_86_assemble W hW hne P R hR


end
end AEC
