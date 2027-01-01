module

public import AEC.Section8.Lemma82StepsSupport
public import AEC.Section8.ReflectGeneral
public import AEC.Section8.Infra_82_s0
public import AEC.Section7.Infra_72s

@[expose] public section
/-! ### From infra_82_mixed_compute_marg -/
section
/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:81-82
- step: "The prescribed type of the mark in the second base is the free extension of its type in
  the first base" (3327), used in the mixed-level case (3329): the image of `M₁`'s mark in `N₁`
  along `f₁`, and its image in `N₂` along `f₂ ∘ α` read back along a base isomorphism
  `e : N₁.X ≅ N₂.X`, have the same type over `N₁.X`, position by position.
- note: any-scheme port of `infra_82_mark_transport_cross_single` (ComparisonSingle.lean); uses
  Definition 8.1 (aec.tex 3303 "The assignment commutes with isomorphisms, and, for every arrow
  X → X', including an arrow between eligible levels, p_X' is the free extension of p_X"):
  `infra_82_mark_positional_general` (positional form), `infra_82_mark_type_iso_general`
  (isomorphism invariance), and Galois transitivity at the common level of the `N`s
  (`infra_82_sgt_trans_amalg_general`, amalgamation from `infra_79s_amalgam_subclass`). Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_82_reflect_small_type -/
section
/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:112-120
- step: To check that the small isomorphism transports the types, test a parameter tuple of the size required by the uniform testing bound. Match that test upstairs over both approximation lists.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A marked arrow commutes with the inclusions, on occurrences. -/
theorem infra_82_rst_incl {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {M N : MarkedPair K S W P}
    (f : MarkedArrow K S W P M N) (x : Occurrence K S (W.asSystem M.hμ M.X)) :
    f.onY.mapOcc (M.incl.mapOcc x) = N.incl.mapOcc (f.onX.mapOcc x) := by
  have h := DFunLike.congr_fun (congrArg (fun g => SystemArrow.onVertex g x.1) f.comm) x.2
  exact Sigma.ext rfl (heq_of_eq h)

/-- Lemma 8.2 proof, reflection (aec.tex 3333): "To check that the small isomorphism transports the
types, test a parameter tuple of the size required by the uniform testing bound. Match that test
upstairs over both approximation lists. Each list computes the free extension of its small type
there, and the large pair isomorphism identifies the answers. Transport back to the small bases.
The answers agree on all tests up to the bound, and Theorem 6.6 identifies the whole types."
The small isomorphism `e` carries the first small approximation list `Z` (isolating the joint
`(b₁, t₁)`, all-domination) to the copy `Wcopy`, realized in the second small base jointly with the
second small approximation list `Z₂` (3331 "realize a copy of this list over the second small
approximation list"). The test is `Z` itself: its diagram with `(b₁, t₁)` goes upstairs along the large
pair isomorphism `β ∘ f₁` to the diagram of `β f₁ Z` with the image joint `f₂(b₂, t₂)`; the
diagram of `Wcopy` with `(b₂, t₂)` goes upstairs along `f₂` to that of `f₂ Wcopy`; the second list
computes the image joint (`infra_82_reflect_large_swap`), and `f₂ Wcopy`, `β f₁ Z` have one diagram
over `f₂ Z₂`, so the answers agree. The mark marginal is `infra_82_mark_reflect_general`, and the
isolating list `Z` identifies the whole types (Lemma 7.2 / Definition 7.4, Theorem 6.6).
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): new stub carrying the small-level type match
that `infra_82_mixed_reflect_types` hands to the small pair isomorphism test; the second
approximation list `Z₂` and the joint copy are threaded from `infra_82_mixed_reflect_above`. -/
theorem infra_82_reflect_small_type {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W) (hpack : IsWorkingPackage W)
    (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ (σ : M₁.bIdx ≃ M₂.bIdx) (β : MarkedArrow K S W P N₁ N₂),
            β.markMap = f₁.markMap.symm.trans (σ.trans f₂.markMap) →
            (∀ i, β.onY.mapOcc (f₁.onY.mapOcc (t₁ i)) = f₂.onY.mapOcc (t₂ i)) →
          ∀ {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
            IsIsolatingFragment (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
              (Equiv.refl (M₁.bIdx ⊕ ι)) Z →
          ∀ {γ₂ : Type u} (Z₂ : γ₂ → Occurrence K S (W.asSystem M₂.hμ M₂.X)),
            IsIsolatingFragment (asTuple M₂.incl M₂.incl_arrow (seqJoint M₂.b t₂))
              (Equiv.refl (M₂.bIdx ⊕ ι)) Z₂ →
          ∀ (Wcopy : γ → Occurrence K S (W.asSystem M₂.hμ M₂.X)),
            W.DiagramEq (X := M₂.X) (Y := N₂.X) (Sum.elim Z₂ Wcopy)
              (Sum.elim (fun j => f₂.onX.mapOcc (Z₂ j))
                (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j)))) →
          ∀ (e : SystemArrow K S (W.asSystem M₁.hμ M₁.X) (W.asSystem M₂.hμ M₂.X))
            (he : W.permitted (X := M₁.X) (Y := M₂.X) e),
            (∀ v, Function.Bijective (e.onVertex v)) →
            (∀ j, e.mapOcc (Z j) = Wcopy j) →
            SameGaloisType (asTuple M₁.incl M₁.incl_arrow (Sum.elim t₁ M₁.b))
              (markedJointOver M₁ M₂ e he σ t₂)
              (Equiv.refl (ι ⊕ M₁.bIdx)) (Equiv.refl (ι ⊕ M₁.bIdx)) := by
  classical
  obtain ⟨T1, hT1, hSw⟩ := infra_82_reflect_large_swap W P hpack hiso hTA R hR
  have hT1W : EligibleSubclass W.eligible T1 := EligibleSubclass.trans hT1 hR
  obtain ⟨T, hT, hMk⟩ := infra_82_mark_reflect_general hpack hiso hTA T1 hT1W
  refine ⟨T, EligibleSubclass.trans hT hT1, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hMT hMeq hNT hNeq hlt ι t₁ t₂ hι σ β hβσ hβt γ Z hZ γ₂ Z₂ hZ₂
    Wc hCopy e he hbij hmatch
  -- the mark marginal
  have Hm := hMk f₁ f₂ β σ hβσ hMeq hNeq hlt.le hMT hNT e he hbij
  -- bounds
  have hinfM : ℵ₀ ≤ M₁.μ := W.eligible_infinite M₁.μ M₁.hμ
  have hlt2 : M₂.μ < N₂.μ := hMeq ▸ hNeq ▸ hlt
  have hfin : Finite M₁.bIdx := Finite.of_equiv _ (M₁.realEq.trans (P.arity M₁.hμ M₁.X)).symm
  have hb : #M₁.bIdx < M₁.μ := (Cardinal.lt_aleph0_of_finite _).trans_le hinfM
  have hγ : #γ < M₁.μ := hZ.1
  have hγ₂ : #γ₂ < M₁.μ := by rw [hMeq]; exact hZ₂.1
  have hb1 : #((M₁.bIdx ⊕ ι) ⊕ γ) < M₁.μ := by
    simp only [Cardinal.mk_sum, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinfM (Cardinal.add_lt_of_lt hinfM hb hι) hγ
  have hs2 : #(γ₂ ⊕ γ) < M₁.μ := by
    simp only [Cardinal.mk_sum, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinfM hγ₂ hγ
  have hb1M2 : #((M₁.bIdx ⊕ ι) ⊕ γ) < M₂.μ := hMeq ▸ hb1
  have hb1N2 : #((M₁.bIdx ⊕ ι) ⊕ γ) < N₂.μ := hNeq ▸ (hb1.trans hlt)
  have hs2M : #(γ₂ ⊕ γ) < M₂.μ := hMeq ▸ hs2
  have hs2N : #(γ₂ ⊕ γ) < N₂.μ := hNeq ▸ (hs2.trans hlt)
  -- `f₂ Wcopy` and `β f₁ Z` have one diagram over `f₂ Z₂`
  have hpres2 := W.diagram_preserved M₂.X N₂.X f₂.onX f₂.onX_arrow (Sum.elim Z₂ Wc) hs2M hs2N
  have hSwapHyp : W.DiagramEq (X := N₂.X) (Y := N₂.X)
      (Sum.elim (fun j => f₂.onX.mapOcc (Z₂ j)) (fun j => f₂.onX.mapOcc (Wc j)))
      (Sum.elim (fun j => f₂.onX.mapOcc (Z₂ j))
        (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j)))) := by
    have h := W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hpres2) hCopy
    exact infra_72s_dEq_congr h (by rintro (j | j) <;> rfl) (fun _ => rfl)
  -- the second list computes the image joint upstairs
  have Dsw := hSw M₂ N₂ f₂ (hMeq ▸ hT.1 hMT) (hNeq ▸ hT.1 hNT) hlt2 t₂ (hMeq ▸ hι) Z₂ hZ₂
    _ _ (hMeq ▸ hγ) hSwapHyp
  let ρ : (M₁.bIdx ⊕ ι) ⊕ γ → (M₂.bIdx ⊕ ι) ⊕ γ := Sum.map (Sum.map σ id) id
  have hρ : Function.Injective ρ :=
    Sum.map_injective.2 ⟨Sum.map_injective.2 ⟨σ.injective, fun _ _ h => h⟩, fun _ _ h => h⟩
  have Dsw' := W.diagramEq_precomp N₂.Y N₂.Y _ _ ρ hρ Dsw
  -- the test `Z` goes upstairs along `β ∘ f₁`, its copy along `f₂`
  let q₁ := asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁)
  let q' := (asTuple M₂.incl M₂.incl_arrow (seqJoint (fun k => M₂.b (σ k)) t₂)).restrict e he
  let g := SystemArrow.comp f₁.onY β.onY
  have hg : W.permitted (X := M₁.Y) (Y := N₂.Y) g := W.comp f₁.onY β.onY f₁.onY_arrow β.onY_arrow
  have D1 := W.diagram_preserved M₁.Y N₂.Y g hg (typeJoint (p := q₁) Z) hb1 hb1N2
  have D2 := W.diagram_preserved M₂.Y N₂.Y f₂.onY f₂.onY_arrow (typeJoint (p := q') Z)
    hb1M2 hb1N2
  have E1 := infra_72s_dEq_congr D1 (fun _ => rfl) (ys' := fun j =>
      typeJoint (p := asTuple N₂.incl N₂.incl_arrow
        (seqJoint (fun k => N₂.b (f₂.markMap k)) (fun i => f₂.onY.mapOcc (t₂ i))))
        (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) (ρ j)) (by
    rintro ((k | i) | j)
    · change β.onY.mapOcc (f₁.onY.mapOcc (M₁.b k)) = N₂.b (f₂.markMap (σ k))
      have h1 : f₁.onY.mapOcc (M₁.b k) = N₁.b (f₁.markMap k) := f₁.preserves_mark k
      have h2 : β.onY.mapOcc (N₁.b (f₁.markMap k)) = N₂.b (β.markMap (f₁.markMap k)) :=
        β.preserves_mark _
      rw [h1, h2, hβσ]
      simp
    · exact hβt i
    · change β.onY.mapOcc (f₁.onY.mapOcc (M₁.incl.mapOcc (Z j))) = _
      rw [infra_82_rst_incl f₁, infra_82_rst_incl β]
      rfl)
  have E2 := infra_72s_dEq_congr D2 (fun _ => rfl) (ys' := fun j =>
      typeJoint (p := asTuple N₂.incl N₂.incl_arrow
        (seqJoint (fun k => N₂.b (f₂.markMap k)) (fun i => f₂.onY.mapOcc (t₂ i))))
        (fun j => f₂.onX.mapOcc (Wc j)) (ρ j)) (by
    rintro ((k | i) | j)
    · exact f₂.preserves_mark (σ k)
    · rfl
    · change f₂.onY.mapOcc (M₂.incl.mapOcc (e.mapOcc (Z j))) = _
      rw [hmatch j, infra_82_rst_incl f₂]
      rfl)
  have hdiag0 := W.diagram_trans _ _ _ _ _ _ E1
    (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ Dsw') (W.diagram_symm _ _ _ _ E2))
  have hdiag : W.DiagramEq (X := q₁.host) (Y := q'.host)
      (alignJoint (Equiv.refl _) (typeJoint (p := q₁) Z))
      (alignJoint (Equiv.refl _) (typeJoint (p := q') Z)) :=
    infra_72s_dEq_congr hdiag0 (by rintro ((k | i) | j) <;> rfl)
      (by rintro ((k | i) | j) <;> rfl)
  have hmarg : SameGaloisType (q₁.marginal (Equiv.refl _)) (q'.marginal (Equiv.refl _))
      (Equiv.refl _) (Equiv.refl _) := by
    obtain ⟨ρ', hρ', top, g1, g2, h1, h2, hc, hv⟩ := Hm
    exact ⟨ρ', hρ', top, g1, g2, h1, h2, hc, fun k => hv k⟩
  -- the isolating list `Z` identifies the whole types
  obtain ⟨ρ', hρ', top, g1, g2, h1, h2, hc, hv⟩ :=
    hZ.2 q' (Equiv.refl _) hMeq.symm hmarg hdiag
  refine ⟨ρ', hρ', top, g1, g2, h1, h2, hc, ?_⟩
  rintro (i | k)
  · exact hv (Sum.inr i)
  · exact hv (Sum.inl k)

end
end AEC
end

/-! ### From infra_82_mixed_preserve_compute_type -/
section
/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:94-100
- step: Those lists compute the transported types, and the pair isomorphism test applies at the large level.
- excerpt: Matched small approximation lists can be matched in the two large bases by underlying homogeneity. Those lists compute the transported types, and the pair isomorphism test applies at the large level.
- proof (assembled): the joint type `tp(f₁ t₁, b₁/N₁.X)` is isolated relative to the mark by the
  pushed fragment `f₁ Z` (Lemma 7.2 "Moreover ... using the same isolating fragment as q", mixed
  form `infra_72s_mixed_isolated`); the competitor `(f₂ t₂, b₂)` read over `N₁.X` along `e` has
  the same mark marginal (`infra_82_mixed_compute_marg`, Definition 8.1) and the same diagram over
  `f₁ Z` (`infra_82_mixed_compute_diag`, with the base match `e (f₁ Z) = f₂ (α Z)`).
- REPAIR OF STUB DECOMPOSITION (not of the paper): returns an eligible subclass `T` of `R`
  instead of a threshold `θ` (the Lemma 7.2 closure refinement, 2816 "at sufficiently closed
  eligible levels", is a refinement, as in `infra_82_mixed_preserve_lift_list`), and threads
  `[CategoricalInUnboundedlyMany K]` and `hTA : P.TiedAlongGeneral` (Definition 8.1, as in `lemma_8_2`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_82_mixed_preserve_compute -/
section
/-!
# Hole tip `infra_82_mixed_preserve_compute`

English (Lemma 8.2 proof): "Those lists compute the transported types."

The Galois identification is a separate tip. REPAIR OF STUB DECOMPOSITION (not of the paper):
returns an eligible subclass of `R` instead of a threshold, as `infra_82_mixed_preserve_compute_type`. A point of the image list that already
lies on the base inclusion is matched by that identification, because the two amalgam
maps commute with the inclusions and are injective.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem mapOcc_injective {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} (g : SystemArrow K S X Y)
    {a b : Occurrence K S X} (h : g.mapOcc a = g.mapOcc b) : a = b := by
  obtain ⟨v, x⟩ := a
  obtain ⟨w, y⟩ := b
  have hvw : v = w := congrArg Sigma.fst h
  subst hvw
  have hxy := eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (Sigma.mk v) ((g.onVertex v).injective hxy)


end
end AEC
end

/-! ### From infra_82_mixed_preserve_above -/
section
/-!
# Hole tip `infra_82_mixed_preserve_above`

Mixed-level orbit preservation above one threshold inside an eligible subclass.
The four sentences of the English proof are `infra_82_mixed_preserve_lift`,
`infra_82_mixed_preserve_match`, `infra_82_mixed_preserve_compute`, and
`infra_82_mixed_preserve_test`. The test holds on a subclass; the other three
contribute a threshold, and the tail of the test subclass above that threshold
carries all four.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_preserve_above {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ σ : M₁.bIdx ≃ M₂.bIdx,
          (PairOrbitEq M₁ M₂ σ t₁ t₂ →
            PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
              (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i))) := by
  have infra_82_mixed_preserve_compute_type {K : AbstractElementaryClass.{u}}
      {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K]
      (W : WorkingScheme K S) (P : StationaryPrescription K S W)
      (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
      (hTA : P.TiedAlongGeneral)
      (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
      ∃ T, ∃ _hT : EligibleSubclass R T,
        ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
            (f₂ : MarkedArrow K S W P M₂ N₂),
          M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ →
          M₁.μ < N₁.μ →
          ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
            (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
            ∀ (σ : M₁.bIdx ≃ M₂.bIdx) (α : MarkedArrow K S W P M₁ M₂),
              α.markMap = σ → (∀ i, α.onY.mapOcc (t₁ i) = t₂ i) →
              AEC.General.IsTiedFreeMixed f₁.onX
                (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
                (asTuple N₁.incl N₁.incl_arrow
                  (seqJoint N₁.b (fun i => f₁.onY.mapOcc (t₁ i))))
                (Equiv.sumCongr f₁.markMap (Equiv.refl ι)) →
              AEC.General.IsTiedFreeMixed f₂.onX
                (asTuple M₂.incl M₂.incl_arrow (seqJoint M₂.b t₂))
                (asTuple N₂.incl N₂.incl_arrow
                  (seqJoint N₂.b (fun i => f₂.onY.mapOcc (t₂ i))))
                (Equiv.sumCongr f₂.markMap (Equiv.refl ι)) →
              ∀ {γ : Type u}
                (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
                IsIsolatingFragment
                  (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
                  (Equiv.refl (M₁.bIdx ⊕ ι)) Z →
                ∀ (e : SystemArrow K S (W.asSystem N₁.hμ N₁.X) (W.asSystem N₂.hμ N₂.X))
                  (he : W.permitted (X := N₁.X) (Y := N₂.X) e),
                  (∀ v, Function.Bijective (e.onVertex v)) →
                  (∀ j, e.mapOcc (f₁.onX.mapOcc (Z j)) =
                    f₂.onX.mapOcc (α.onX.mapOcc (Z j))) →
                  SameGaloisType
                    (asTuple N₁.incl N₁.incl_arrow
                      (Sum.elim (fun i => f₁.onY.mapOcc (t₁ i)) N₁.b))
                    (markedJointOver N₁ N₂ e he
                      (f₁.markMap.symm.trans (σ.trans f₂.markMap))
                      (fun i => f₂.onY.mapOcc (t₂ i)))
                    (Equiv.refl (ι ⊕ N₁.bIdx)) (Equiv.refl (ι ⊕ N₁.bIdx)) := by
    have infra_82_mixed_compute_marg {K : AbstractElementaryClass.{u}}
        {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K]
        (W : WorkingScheme K S) (P : StationaryPrescription K S W)
        (hpack : IsWorkingPackage W) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
        (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
        ∃ T, ∃ _hT : EligibleSubclass R T,
          ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
              (f₂ : MarkedArrow K S W P M₂ N₂) (α : MarkedArrow K S W P M₁ M₂),
            M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ ≤ N₁.μ →
            ∀ (e : SystemArrow K S (W.asSystem N₁.hμ N₁.X) (W.asSystem N₂.hμ N₂.X))
              (he : W.permitted (X := N₁.X) (Y := N₂.X) e),
              (∀ v, Function.Bijective (e.onVertex v)) →
              SameGaloisType
                (⟨N₁.μ, N₁.hμ, N₁.Y, N₁.incl, N₁.incl_arrow, M₁.bIdx,
                  fun k => N₁.b (f₁.markMap k)⟩ : GaloisTypeRep K S W N₁.hμ N₁.X)
                (⟨N₂.μ, N₂.hμ, N₂.Y, SystemArrow.comp e N₂.incl,
                  W.comp e N₂.incl he N₂.incl_arrow, M₁.bIdx,
                  fun k => N₂.b (f₂.markMap (α.markMap k))⟩ : GaloisTypeRep K S W N₁.hμ N₁.X)
                (Equiv.refl _) (Equiv.refl _) := by
      obtain ⟨T1, hT1, hpos⟩ := infra_82_mark_positional_general W P hpack hTA R hR
      have hR1 : EligibleSubclass W.eligible T1 := EligibleSubclass.trans hT1 hR
      obtain ⟨T2, hT2, hamal⟩ := infra_79s_amalgam_subclass W hpack T1 hR1
      refine ⟨T2, EligibleSubclass.trans hT2 hT1, ?_⟩
      intro M₁ M₂ N₁ N₂ f₁ f₂ α hMT hMeq hNT hNeq hle e he hbij
      have hM1 : M₁.μ ∈ T1 := hT2.1 hMT
      have hN1 : N₁.μ ∈ T1 := hT2.1 hNT
      have hN2 : N₂.μ ∈ T1 := hNeq ▸ hN1
      have hap : General.AmalgamationAt W N₁.hμ := hamal N₁.μ hNT N₁.hμ
      -- (1) the image of `M₁`'s mark in `N₁` is `N₁`'s mark, positionally (Definition 8.1)
      have P1 := infra_82_sgt_uncommon_general (hpos M₁ N₁ f₁ hM1 hN1 hle)
      -- (2) the base isomorphism `e` carries `N₁`'s mark type to `N₂`'s (commutes with isomorphisms)
      have P2 := SameGaloisType.swap_refl
        (infra_82_mark_type_iso_general hpack P hiso N₁ N₂ hNeq hap e he hbij)
      have H12 := infra_82_sgt_uncommon_general
        (infra_82_sgt_trans_amalg_general hpack hap rfl rfl hNeq.symm P1 P2)
      -- (3) the image of `M₁`'s mark in `N₂` along `f₂ ∘ α`, read back along `e`
      have P3 := SameGaloisType.swap_refl (SameGaloisType.symm
        (infra_82_sameGalois_restrict_general e he
          (hpos M₁ N₂ (infra_82_markedComp_general α f₂) hM1 hN2 (hNeq ▸ hle))))
      have H := infra_82_sgt_trans_amalg_general hpack hap rfl hNeq.symm hNeq.symm H12 P3
      have key : ∀ k : M₁.bIdx,
          ((M₁.realEq.trans ((P.arity M₁.hμ M₁.X).trans (P.arity N₂.hμ N₂.X).symm)).trans
              N₂.realEq.symm).symm
            ((N₁.realEq.trans (((P.arity N₁.hμ N₁.X).trans (P.arity N₂.hμ N₂.X).symm).trans
              N₂.realEq.symm))
              (((M₁.realEq.trans ((P.arity M₁.hμ M₁.X).trans (P.arity N₁.hμ N₁.X).symm)).trans
                N₁.realEq.symm) k)) = k := by
        intro k
        simp
      exact infra_82_sgt_collapse_general H (Equiv.refl _) (fun j => key j)
    obtain ⟨TA, hTA', hA⟩ := infra_72s_mixed_isolated W hpack R hR
    have hRA : EligibleSubclass W.eligible TA := EligibleSubclass.trans hTA' hR
    obtain ⟨TB, hTB, hB⟩ := infra_82_mixed_compute_marg W P hpack hiso hTA TA hRA
    refine ⟨TB, EligibleSubclass.trans hTB hTA', ?_⟩
    intro M₁ M₂ N₁ N₂ f₁ f₂ hMT hMeq hNT hNeq hlt ι t₁ t₂ hι σ α hασ hαt
      hFree1 _hFree2 γ Z hZ e he hbij hmatch
    subst hασ
    have hMA : M₁.μ ∈ TA := hTB.1 hMT
    have hNA : N₁.μ ∈ TA := hTB.1 hNT
    have hfin : Finite M₁.bIdx :=
      Finite.of_equiv _ (M₁.realEq.trans (P.arity M₁.hμ M₁.X)).symm
    have hb : #M₁.bIdx < M₁.μ :=
      (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite M₁.μ M₁.hμ)
    have hidx : #(M₁.bIdx ⊕ ι) < M₁.μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (W.eligible_infinite M₁.μ M₁.hμ) hb hι
    have hbγ : #((M₁.bIdx ⊕ ι) ⊕ γ) < M₁.μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (W.eligible_infinite M₁.μ M₁.hμ) hidx hZ.1
    -- the mark lifts tied-freely (Definition 8.1)
    have hMark := infra_82_mark_tied_general P hTA hlt.le M₁.incl M₁.incl_arrow N₁.incl
      N₁.incl_arrow f₁.onX f₁.onX_arrow f₁.onY f₁.onY_arrow f₁.comm M₁.b N₁.b f₁.markMap M₁.realEq
      M₁.realizes N₁.realEq N₁.realizes f₁.preserves_mark
    -- Lemma 7.2, "Moreover": the image joint type is isolated by the pushed fragment
    have hIso := hA M₁.X N₁.X f₁.onX f₁.onX_arrow
      (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
      (asTuple N₁.incl N₁.incl_arrow
        (seqJoint (fun k => N₁.b (f₁.markMap k)) (fun i => f₁.onY.mapOcc (t₁ i))))
      (Equiv.refl _) (Equiv.refl _) Z hlt.le hMA hNA hidx rfl rfl hZ
      (infra_82_joint_ext f₁ t₁) hMark
    -- the competitor, read over `N₁.X` along `e`
    let q' : GaloisTypeRep K S W N₁.hμ N₁.X :=
      ⟨N₂.μ, N₂.hμ, N₂.Y, SystemArrow.comp e N₂.incl, W.comp e N₂.incl he N₂.incl_arrow,
        M₁.bIdx ⊕ ι,
        seqJoint (fun k => N₂.b (f₂.markMap (α.markMap k))) (fun i => f₂.onY.mapOcc (t₂ i))⟩
    have hmarg := hB M₁ M₂ N₁ N₂ f₁ f₂ α hMT hMeq hNT hNeq hlt.le e he hbij
    have hD := infra_82_mixed_compute_diag f₁ f₂ α t₁ t₂ hαt Z hbγ (hMeq ▸ hbγ)
      (hbγ.trans hlt) (hNeq ▸ hbγ.trans hlt)
    have hdiag : W.DiagramEq (X := N₁.Y) (Y := q'.host)
        (alignJoint ((Equiv.refl (M₁.bIdx ⊕ ι)).symm.trans (Equiv.refl _))
          (typeJoint (p := asTuple N₁.incl N₁.incl_arrow
            (seqJoint (fun k => N₁.b (f₁.markMap k)) (fun i => f₁.onY.mapOcc (t₁ i))))
            (General.pushParams f₁.onX Z)))
        (alignJoint (Equiv.refl _) (typeJoint (p := q') (General.pushParams f₁.onX Z))) := by
      have hx : alignJoint ((Equiv.refl (M₁.bIdx ⊕ ι)).symm.trans (Equiv.refl _))
          (typeJoint (p := asTuple N₁.incl N₁.incl_arrow
            (seqJoint (fun k => N₁.b (f₁.markMap k)) (fun i => f₁.onY.mapOcc (t₁ i))))
            (General.pushParams f₁.onX Z)) =
          seqJoint (seqJoint (fun k => N₁.b (f₁.markMap k)) (fun i => f₁.onY.mapOcc (t₁ i)))
            (fun j => N₁.incl.mapOcc (f₁.onX.mapOcc (Z j))) := by
        funext x
        rcases x with (k | i) | j <;> rfl
      have hy : alignJoint (Equiv.refl _) (typeJoint (p := q') (General.pushParams f₁.onX Z)) =
          seqJoint (seqJoint (fun k => N₂.b (f₂.markMap (α.markMap k)))
              (fun i => f₂.onY.mapOcc (t₂ i)))
            (fun j => N₂.incl.mapOcc (f₂.onX.mapOcc (α.onX.mapOcc (Z j)))) := by
        funext x
        rcases x with (k | i) | j
        · rfl
        · rfl
        · exact congrArg N₂.incl.mapOcc (hmatch j)
      rw [← hx, ← hy] at hD
      exact hD
    obtain ⟨ρ, hρ, top, g1, g2, hg1, hg2, hc, hv⟩ :=
      hIso.2 q' (Equiv.refl _) hNeq.symm hmarg hdiag
    refine ⟨ρ, hρ, top, g1, g2, hg1, hg2, hc, fun i => ?_⟩
    rcases i with i | j
    · exact hv (Sum.inr i)
    · have h : g1.mapOcc (N₁.b (f₁.markMap (f₁.markMap.symm j))) =
          g2.mapOcc (N₂.b (f₂.markMap (α.markMap (f₁.markMap.symm j)))) :=
        hv (Sum.inl (f₁.markMap.symm j))
      rw [Equiv.apply_symm_apply] at h
      exact h
  have infra_82_mixed_preserve_compute {K : AbstractElementaryClass.{u}}
      {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K]
      (W : WorkingScheme K S) (P : StationaryPrescription K S W)
      (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
      (hTA : P.TiedAlongGeneral)
      (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
      ∃ T, ∃ _hT : EligibleSubclass R T,
        ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
            (f₂ : MarkedArrow K S W P M₂ N₂),
          M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ →
          M₁.μ < N₁.μ →
          ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
            (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
            ∀ (σ : M₁.bIdx ≃ M₂.bIdx) (α : MarkedArrow K S W P M₁ M₂),
              α.markMap = σ → (∀ i, α.onY.mapOcc (t₁ i) = t₂ i) →
              AEC.General.IsTiedFreeMixed f₁.onX
                (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
                (asTuple N₁.incl N₁.incl_arrow
                  (seqJoint N₁.b (fun i => f₁.onY.mapOcc (t₁ i))))
                (Equiv.sumCongr f₁.markMap (Equiv.refl ι)) →
              AEC.General.IsTiedFreeMixed f₂.onX
                (asTuple M₂.incl M₂.incl_arrow (seqJoint M₂.b t₂))
                (asTuple N₂.incl N₂.incl_arrow
                  (seqJoint N₂.b (fun i => f₂.onY.mapOcc (t₂ i))))
                (Equiv.sumCongr f₂.markMap (Equiv.refl ι)) →
              ∀ {γ : Type u}
                (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
                IsIsolatingFragment
                  (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
                  (Equiv.refl (M₁.bIdx ⊕ ι)) Z →
                ∀ (e : SystemArrow K S (W.asSystem N₁.hμ N₁.X) (W.asSystem N₂.hμ N₂.X))
                  (he : W.permitted (X := N₁.X) (Y := N₂.X) e),
                  (∀ v, Function.Bijective (e.onVertex v)) →
                  (∀ j, e.mapOcc (f₁.onX.mapOcc (Z j)) =
                    f₂.onX.mapOcc (α.onX.mapOcc (Z j))) →
                  SameGaloisType
                    (asTuple N₁.incl N₁.incl_arrow
                      (Sum.elim (fun i => f₁.onY.mapOcc (t₁ i)) N₁.b))
                    (markedJointOver N₁ N₂ e he
                      (f₁.markMap.symm.trans (σ.trans f₂.markMap))
                      (fun i => f₂.onY.mapOcc (t₂ i)))
                    (Equiv.refl (ι ⊕ N₁.bIdx)) (Equiv.refl (ι ⊕ N₁.bIdx)) ∧
                  ∀ i (x : Occurrence K S (W.asSystem N₁.hμ N₁.X)),
                    f₁.onY.mapOcc (t₁ i) = N₁.incl.mapOcc x →
                      f₂.onY.mapOcc (t₂ i) = N₂.incl.mapOcc (e.mapOcc x) := by
    obtain ⟨T, hT, htype⟩ :=
      infra_82_mixed_preserve_compute_type W P hpack harr hiso hTA R hR
    refine ⟨T, hT, ?_⟩
    intro M₁ M₂ N₁ N₂ f₁ f₂ hMR hMeq hNR hNeq hlt ι t₁ t₂ hι σ α hασ hαt
      hFree1 hFree2 γ Z hZ e he hbij hmatch
    let τ : N₁.bIdx ≃ N₂.bIdx := f₁.markMap.symm.trans (σ.trans f₂.markMap)
    let left := asTuple N₁.incl N₁.incl_arrow
      (Sum.elim (fun i => f₁.onY.mapOcc (t₁ i)) N₁.b)
    let right := markedJointOver N₁ N₂ e he τ (fun i => f₂.onY.mapOcc (t₂ i))
    have hsgt : SameGaloisType left right (Equiv.refl (ι ⊕ N₁.bIdx)) (Equiv.refl _) :=
      htype M₁ M₂ N₁ N₂ f₁ f₂ hMR hMeq hNR hNeq hlt t₁ t₂ hι σ α hασ hαt
        hFree1 hFree2 Z hZ e he hbij hmatch
    refine ⟨hsgt, ?_⟩
    intro i x hx
    obtain ⟨ρ, hρ, top, g1, g2, -, -, hc, hv⟩ := hsgt
    have hident := hv (Sum.inl i)
    change g1.mapOcc (left.val (Sum.inl i)) = g2.mapOcc (right.val (Sum.inl i)) at hident
    have hL : left.val (Sum.inl i) = f₁.onY.mapOcc (t₁ i) := rfl
    have hR : right.val (Sum.inl i) = f₂.onY.mapOcc (t₂ i) := rfl
    rw [hL, hR, hx] at hident
    have hpush := DFunLike.congr_fun (hc x.1) x.2
    change (g1.onVertex x.1) ((N₁.incl.onVertex x.1) x.2) =
      (g2.onVertex x.1) ((N₂.incl.onVertex x.1) ((e.onVertex x.1) x.2)) at hpush
    have hcomm : g1.mapOcc (N₁.incl.mapOcc x) = g2.mapOcc (N₂.incl.mapOcc (e.mapOcc x)) :=
      congrArg (fun z : ((W.asSystem hρ top).obj x.1).carrier =>
        (⟨x.1, z⟩ : Occurrence K S (W.asSystem hρ top))) hpush
    exact mapOcc_injective g2 (hident.symm.trans hcomm)
  obtain ⟨TL, hEL, hL⟩ := infra_82_mixed_preserve_lift W P hpack harr hiso hTA R hR
  have hRL : EligibleSubclass W.eligible TL := EligibleSubclass.trans hEL hR
  obtain ⟨TC, hEC, hC⟩ := infra_82_mixed_preserve_compute W P hpack harr hiso hTA TL hRL
  have hRC : EligibleSubclass W.eligible TC := EligibleSubclass.trans hEC hRL
  obtain ⟨θM, hM⟩ := infra_82_mixed_preserve_match W P hpack harr hiso TL hRL
  obtain ⟨T, hE, hTest⟩ :=
    infra_82_mixed_preserve_test W P hpack harr hiso hcompIso hElig TC hRC
  let θ : Cardinal.{u} := θM
  have hTail : EligibleSubclass R (eligibleTail T θ) :=
    EligibleSubclass.tail (EligibleSubclass.trans hE (EligibleSubclass.trans hEC hEL)) θ
  refine ⟨eligibleTail T θ, hTail, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hMμ hMeq hNμ hNeq hlt ι t₁ t₂ hι σ horb
  have hMC : M₁.μ ∈ TC := hE.1 hMμ.1
  have hNC : N₁.μ ∈ TC := hE.1 hNμ.1
  have hMR : M₁.μ ∈ TL := hEC.1 hMC
  have hNR : N₁.μ ∈ TL := hEC.1 hNC
  have hθM : θ ≤ M₁.μ := hMμ.2
  have hθN : θ ≤ N₁.μ := hNμ.2
  have hθMm : θM ≤ M₁.μ := hθM
  obtain ⟨α, hασ, -, -, hαt⟩ := horb
  obtain ⟨γ, Z, hZ⟩ :=
    IsIsolatingFragment.of_relativelyIsolated (M₁.dominated ι t₁ hι)
  obtain ⟨hFree1, hFree2⟩ :=
    hL M₁ M₂ N₁ N₂ f₁ f₂ hMR hMeq hNR hNeq hlt t₁ t₂ hι σ α hασ hαt
  obtain ⟨e, he, hbij, hmatch⟩ :=
    hM M₁ M₂ N₁ N₂ f₁ f₂ hMR hθMm hMeq hNR (hθMm.trans (le_of_lt hlt)) hNeq hlt
      t₁ t₂ hι σ α hασ hαt Z hZ
  obtain ⟨hType, hbase⟩ :=
    hC M₁ M₂ N₁ N₂ f₁ f₂ hMC hMeq hNC hNeq hlt
      t₁ t₂ hι σ α hασ hαt hFree1 hFree2 Z hZ e he hbij hmatch
  have hιN : #ι < N₁.μ := hι.trans hlt
  have hNT : N₁.μ ∈ T := hNμ.1
  exact hTest N₁ N₂ hNT hNeq e he hbij
    (f₁.markMap.symm.trans (σ.trans f₂.markMap))
    (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i)) hιN hbase hType

end
end AEC
end

/-! ### From infra_82_mixed_reflect_types -/
section
/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:112-120
- step: To check that the small isomorphism transports the types, test a parameter tuple of the size required by the uniform testing bound.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Lemma 8.2 proof, reflection (aec.tex 3333): "To check that the small isomorphism transports the
types, test a parameter tuple of the size required by the uniform testing bound. Match that test
upstairs over both approximation lists. Each list computes the free extension of its small type
there, and the large pair isomorphism identifies the answers. Transport back to the small bases. The
answers agree on all tests up to the bound, and Theorem 6.6 identifies the whole types. Apply the
small pair isomorphism test."
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): the stub took an arbitrary base isomorphism
`e` and only the orbit hypothesis, so its conclusion was the whole reflection claim and `e` could not
be used. "The small isomorphism" of the English is the one built in the previous paragraph (3331
"Small-level homogeneity extends this match to an isomorphism of the small bases"): it carries the
first small approximation list `Z` (an isolating fragment of the joint `(b₁, t₁)`, Definition 7.4
all-domination) to its realized copy `Wcopy` in the second small base, realized jointly with the
second small approximation list `Z₂` of `(b₂, t₂)` (3331 "realize a copy of this list over the
second small approximation list"). Those are now hypotheses, with the large pair isomorphism `β` of
the orbit hypothesis given by its components (`PairOrbitEq`), exactly as the caller
`infra_82_mixed_reflect_above` has them. The levels are those of an eligible subclass `T` of `R`;
`[CategoricalInUnboundedlyMany K]` and the Definition 8.1 hypothesis `hTA` (3303) are threaded as in
`infra_82_mixed_preserve_lift_list`.
REPAIR OF STUB DECOMPOSITION (Dec 8, second): "Apply the small pair isomorphism test" is
`infra_82_mixed_preserve_test` (via `infra_82_pointed_eligible`), which needs `hcompIso : IsOrdinaryScheme W`
and `hElig : EligibleSubclass W.eligible W.eligible`. Both are standing assumptions of Section 8 and
already hypotheses of `lemma_8_2` / `Lemma82Steps` / `infra_82_remaining`: aec.tex 3301 "Throughout this
Section, C is a working scheme whose arrows are precisely the componentwise strong embeddings preserving
its specified maps and distinguished data. In particular, there is no additional condition on
intersections or on bases" (no extra isomorphism condition, i.e. `IsOrdinaryScheme`, Definition 5.2) and
3301 "An unbounded output class is asserted under the eligible-subclass hypothesis of Convention 5.3"
(`hElig`). Proof: the small-level type match is `infra_82_reflect_small_type`; the base entries follow
from it (as at the end of `infra_82_mixed_preserve_compute`); then the small pair isomorphism test. -/
theorem infra_82_mixed_reflect_types {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ (σ : M₁.bIdx ≃ M₂.bIdx) (β : MarkedArrow K S W P N₁ N₂),
            β.markMap = f₁.markMap.symm.trans (σ.trans f₂.markMap) →
            (∀ v, Function.Bijective (β.onX.onVertex v)) →
            (∀ v, Function.Bijective (β.onY.onVertex v)) →
            (∀ i, β.onY.mapOcc (f₁.onY.mapOcc (t₁ i)) = f₂.onY.mapOcc (t₂ i)) →
          ∀ {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
            IsIsolatingFragment
              (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
              (Equiv.refl (M₁.bIdx ⊕ ι)) Z →
          ∀ {γ₂ : Type u} (Z₂ : γ₂ → Occurrence K S (W.asSystem M₂.hμ M₂.X)),
            IsIsolatingFragment
              (asTuple M₂.incl M₂.incl_arrow (seqJoint M₂.b t₂))
              (Equiv.refl (M₂.bIdx ⊕ ι)) Z₂ →
          ∀ (Wcopy : γ → Occurrence K S (W.asSystem M₂.hμ M₂.X)),
            W.DiagramEq (X := M₂.X) (Y := N₂.X) (Sum.elim Z₂ Wcopy)
              (Sum.elim (fun j => f₂.onX.mapOcc (Z₂ j))
                (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j)))) →
          ∀ (e : SystemArrow K S (W.asSystem M₁.hμ M₁.X) (W.asSystem M₂.hμ M₂.X)),
            W.permitted (X := M₁.X) (Y := M₂.X) e →
            (∀ v, Function.Bijective (e.onVertex v)) →
            (∀ j, e.mapOcc (Z j) = Wcopy j) →
            PairOrbitEq M₁ M₂ σ t₁ t₂ := by
  obtain ⟨T1, hT1, hSm⟩ := infra_82_reflect_small_type W P _hpack _hiso hTA R hR
  have hT1W : EligibleSubclass W.eligible T1 := EligibleSubclass.trans hT1 hR
  obtain ⟨T, hT, hTest⟩ :=
    infra_82_mixed_preserve_test W P _hpack _harr _hiso hcompIso hElig T1 hT1W
  refine ⟨T, EligibleSubclass.trans hT hT1, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hM hMeq hN hNeq hlt ι t₁ t₂ hι σ β hβσ _hX _hY hβt γ Z hZ γ₂ Z₂ hZ₂
    Wcopy hCopy e he hbij hmatch
  -- the small-level type match
  have hsgt := hSm M₁ M₂ N₁ N₂ f₁ f₂ (hT.1 hM) hMeq (hT.1 hN) hNeq hlt t₁ t₂ hι σ β hβσ hβt
    Z hZ Z₂ hZ₂ Wcopy hCopy e he hbij hmatch
  -- `e` takes the indicated base entries to their counterparts
  have hbase : ∀ i (x : Occurrence K S (W.asSystem M₁.hμ M₁.X)),
      t₁ i = M₁.incl.mapOcc x → t₂ i = M₂.incl.mapOcc (e.mapOcc x) := by
    intro i x hx
    obtain ⟨ρ, hρ, top, g1, g2, -, -, hc, hv⟩ := hsgt
    have hident := hv (Sum.inl i)
    change g1.mapOcc (t₁ i) = g2.mapOcc (t₂ i) at hident
    rw [hx] at hident
    have hpush := DFunLike.congr_fun (hc x.1) x.2
    change (g1.onVertex x.1) ((M₁.incl.onVertex x.1) x.2) =
      (g2.onVertex x.1) ((M₂.incl.onVertex x.1) ((e.onVertex x.1) x.2)) at hpush
    have hcomm : g1.mapOcc (M₁.incl.mapOcc x) = g2.mapOcc (M₂.incl.mapOcc (e.mapOcc x)) :=
      congrArg (fun z : ((W.asSystem hρ top).obj x.1).carrier =>
        (⟨x.1, z⟩ : Occurrence K S (W.asSystem hρ top))) hpush
    exact mapOcc_injective g2 (hident.symm.trans hcomm)
  -- apply the small pair isomorphism test
  exact hTest M₁ M₂ hM hMeq e he hbij σ t₁ t₂ hι hbase hsgt

end
end AEC
end

/-! ### From infra_82_mixed_preserve_general -/
section
/-!
# Hole tip `infra_82_mixed_preserve_general`

Mixed-level orbit preservation on the eligible subclass above its threshold.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_preserve_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ σ : M₁.bIdx ≃ M₂.bIdx,
          (PairOrbitEq M₁ M₂ σ t₁ t₂ →
            PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
              (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i))) :=
  infra_82_mixed_preserve_above W P hpack harr hiso hTA hcompIso hElig R hR

end
end AEC
end

/-! ### From infra_82_mixed_reflect_above -/
section
/-!
For reflection, let a large pair isomorphism match the two images. It transports the first small approximation list into the second large base. Inside the second small base, realize a copy of this list over the second small approximation list and the required base entries. This is a bounded realization problem: the diagram of the second list is unchanged under its mixed embedding, and mixed saturation in the underlying scheme realizes the joint diagram. Small-level homogeneity extends this match to an isomorphism of the small bases.

To check that the small isomorphism transports the types, test a parameter tuple of the size required by the uniform testing bound. Match that test upstairs over both approximation lists. Each list computes the free extension of its small type there, and the large pair isomorphism identifies the answers. Transport back to the small bases. The answers agree on all tests up to the bound, and Theorem 6.6 identifies the whole types. Apply the small pair isomorphism test. All lists used have bounds in the input arities; closure puts them below the small level.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Assembly of the reflection paragraph of Lemma 8.2 (aec.tex 3331, 3333).
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): returns an eligible subclass of `R` (the
types step `infra_82_mixed_reflect_types` now does), with `[CategoricalInUnboundedlyMany K]` and `hTA`; the
types step receives the matched lists and the small isomorphism built here.
REPAIR OF STUB DECOMPOSITION (Dec 8, second; not of the paper): the copy is realized over the second
small approximation list `Z₂` (3331 "realize a copy of this list over the second small approximation
list"), taken from all-domination of the second pair, and `hcompIso`, `hElig` (standing assumptions of
Section 8, aec.tex 3301; see `infra_82_mixed_reflect_types`) are threaded to the small pair
isomorphism test. -/
theorem infra_82_mixed_reflect_above {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ σ : M₁.bIdx ≃ M₂.bIdx,
          (PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
              (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i)) →
            PairOrbitEq M₁ M₂ σ t₁ t₂) := by
  obtain ⟨θTr, hTr⟩ := infra_82_mixed_reflect_transport W P _hpack _harr _hiso R hR
  obtain ⟨θRe, hRe⟩ := infra_82_mixed_reflect_realize W P _hpack _harr _hiso R hR
  obtain ⟨θHo, hHo⟩ := infra_82_mixed_reflect_homo W P _hpack _harr _hiso R hR
  obtain ⟨Tty, hTty, hTy⟩ := infra_82_mixed_reflect_types W P _hpack _harr _hiso hTA hcompIso hElig R hR
  refine ⟨eligibleTail Tty (max θTr (max θRe θHo)), EligibleSubclass.tail hTty _, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hM hMeq hN hNeq hlt ι t₁ t₂ hι σ horb
  have hMR : M₁.μ ∈ R := hTty.1 hM.1
  have hNR : N₁.μ ∈ R := hTty.1 hN.1
  have hθ := hM.2
  have hθN := hN.2
  have hθTr : θTr ≤ M₁.μ := le_trans (le_max_left _ _) hθ
  have hθRe : θRe ≤ M₁.μ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hθ
  have hθHo : θHo ≤ M₁.μ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hθ
  have hθTrN : θTr ≤ N₁.μ := le_trans (le_max_left _ _) hθN
  have hθReN : θRe ≤ N₁.μ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hθN
  obtain ⟨β, hβσ, hX, hY, hβt⟩ := horb
  obtain ⟨γ, Z, hZ⟩ :=
    IsIsolatingFragment.of_relativelyIsolated (M₁.dominated ι t₁ hι)
  have hMove := hTr M₁ M₂ N₁ N₂ f₁ f₂ hMR hθTr hMeq hNR hθTrN hNeq hlt t₁ hι β Z hZ
  have hγ : #γ < M₁.μ := hZ.1
  -- the second small approximation list (all-domination of the second pair, Definition 8.1)
  obtain ⟨γ₂, Z₂, hZ₂⟩ :=
    IsIsolatingFragment.of_relativelyIsolated (M₂.dominated ι t₂ (hMeq ▸ hι))
  have hγ₂ : #γ₂ < M₁.μ := by rw [hMeq]; exact hZ₂.1
  obtain ⟨Wcopy, hJoint⟩ :=
    hRe M₁ M₂ N₁ N₂ f₁ f₂ hMR hθRe hMeq hNR hθReN hNeq hlt t₁ t₂ hι β Z hγ hMove Z₂ hγ₂
  have hCopy := (W.diagram_restrict _ _ _ _ _ _ hJoint).2
  have hγN : #γ < N₁.μ := hγ.trans hlt
  have hPres := W.diagram_preserved M₁.X N₁.X f₁.onX f₁.onX_arrow Z hγ hγN
  have hBack := W.diagram_symm M₂.X N₂.X Wcopy
    (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) hCopy
  have hMid := W.diagram_trans M₁.X N₁.X N₂.X Z
    (fun j => f₁.onX.mapOcc (Z j))
    (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) hPres hMove
  have hDiag := W.diagram_trans M₁.X N₂.X M₂.X Z
    (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) Wcopy hMid hBack
  obtain ⟨e, he, hbij, hmatch⟩ := hHo M₁ M₂ hMR hθHo hMeq Z Wcopy hγ hDiag
  exact hTy M₁ M₂ N₁ N₂ f₁ f₂ hM.1 hMeq hN.1 hNeq hlt t₁ t₂ hι σ β hβσ hX hY hβt Z hZ
    Z₂ hZ₂ Wcopy hJoint e he hbij hmatch

end
end AEC
end

/-! ### From infra_82_mixed_reflect_general -/
section
/-!
# Hole tip `infra_82_mixed_reflect_general`

Mixed-level orbit reflection on the eligible subclass above its threshold.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Mixed-level orbit reflection (Lemma 8.2, aec.tex 3323 "comparisons of bounded pair tuples are
preserved and reflected"). REPAIR OF STUB DECOMPOSITION (Dec 8): takes the Section 8 standing
assumptions `hcompIso`, `hElig` (aec.tex 3301), needed by the small pair isomorphism test. -/
theorem infra_82_mixed_reflect_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ σ : M₁.bIdx ≃ M₂.bIdx,
          (PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
              (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i)) →
            PairOrbitEq M₁ M₂ σ t₁ t₂) := by
  obtain ⟨T, hT, h⟩ := infra_82_mixed_reflect_above W P _hpack _harr _hiso hTA hcompIso hElig R hR
  exact ⟨T, hT, h⟩

end
end AEC
end
