module

public import AEC.Section8.Lemma82StepsSupport
public import AEC.Section7.Infra_72
public import AEC.Section7.GeneralTheorem79Scheme
public import AEC.Section7.AllDominated
public import AEC.Section7.Infra_79s_s0_a
public import AEC.Section7.Infra_79s_s0_b
public import AEC.Section8.TiedAlongGeneral
public import AEC.Section8.MarkedPair
public import AEC.Section7.GeneralIsolation
public import AEC.Section8.Lemma82PointedGeneralSupport
public import AEC.Section7.Infra_72s
public import AEC.Section6.Infra_610s_b_b

@[expose] public section
/-! ### From infra_82_amalgam_eligible -/
section
/-!
- result: Theorem 8.6 (The marked-increment working package)
- source: source/openai-tex/build/sections/08-marked-increments.tex:842-855
- step: The output class retains the eligible-subclass hypothesis.
- excerpt: On an unbounded further class of sufficiently closed eligible levels, $ C^{b} $ is again a working scheme, with componentwise arrows, fixed template $ F^{b}, $ and mixed arrows between these levels. The output class retains the eligible-subclass hypothesis.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_amalgam_eligible {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, ∃ hE : EligibleSubclass W.eligible T, T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T), General.AmalgamationAt W (hE.1 hμ) := by
  classical
  -- Convention 5.3: the testing-closed tail above the labels is again an eligible subclass.
  obtain ⟨D⟩ := infra_72_testing_tail W hpack T5 hT5
  have hE : EligibleSubclass W.eligible D.T :=
    ⟨fun μ hμ => hT5.1 (D.subclass.1 hμ), D.subclass.2.1, D.subclass.2.2⟩
  refine ⟨D.T, hE, D.subclass.1, fun μ hμT => ?_⟩
  -- Theorem 6.6: "At sufficiently closed levels, C has amalgamation."
  have hμ : μ ∈ W.eligible := hE.1 hμT
  have hSμ := D.mem hμT
  have hμC : μ ∈ D.C.tail := hSμ.1
  have hμ0 : ℵ₀ < μ := hSμ.2.1
  have hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → D.g σ < μ := hSμ.2.2
  have hμinf := W.eligible_infinite μ hμ
  have := S.vertexFinite
  have hlab (v : S.Vertex) : #(D.fs.Lab v) < μ :=
    (le_ciSup (f := fun v => #(D.fs.Lab v)) (Set.finite_range _).bddAbove v).trans_lt
      (D.lab hμT)
  have hR := retWell_card hμinf
  haveI : Fact (IsPadded (RetWell μ)) := ⟨ret_padded _⟩
  haveI : Nonempty (RetWell μ) :=
    mk_ne_zero_iff.mp (by rw [hR]; exact (aleph0_pos.trans_le hμinf).ne')
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  intro A B D' f g hf hg
  let P := (D.N.atLevel hμ).pres (RetWell μ) hR
  -- "Consequently all objects at any one eligible level are isomorphic."
  obtain ⟨φ, hφ, -⟩ := (W.diagram_iso P A _ _ h0).1 (W.diagram_empty P A)
  have hp := W.structural_iso P A φ hφ
  obtain ⟨Z, i, j, hi, hj, hcomm⟩ := General.general_66_amalgamation hpack D.C hμC hμ0 hlab
    D.N (D.bound hμ) hclosed hR (φ.comp f) (φ.comp g) (W.comp _ _ hp hf) (W.comp _ _ hp hg)
  refine ⟨Z, i, j, hi, hj, SystemArrow.ext (fun v => ?_)⟩
  ext x
  obtain ⟨y, rfl⟩ := (W.isStructIso_bijective P A φ hφ v).surjective x
  exact hcomm v y

end
end AEC
end

/-! ### From infra_82_finite_realization -/
section
/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:73-78
- step: Existence is Theorem 7.9 applied to the finite prescription.
- excerpt: Proof. Existence is Theorem 7.9 applied to the finite prescription. The pointed existence and uniqueness assertions follow from Proposition 7.5: its back-and-forth form retains prescribed bounded tuples with the same type together with the mark. Necessity of the displayed type condition follows from invariance.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Existence is the finite clause of Theorem 7.9 (`general_theorem_7_9_scheme`) for the
working scheme `W`, on the eligible subclass `R`. `CategoricalInUnboundedlyMany K` is the paper's standing
hypothesis (aec.tex 489: "it suffices to fix one AEC K categorical in unboundedly many cardinals"),
already carried by `lemma_8_2`. -/
theorem infra_82_finite_realization {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ μ (hμ : μ ∈ T)
        (X : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ))
        (p : GaloisTypeRep K S W ((EligibleSubclass.trans hE hR).1 hμ) X), p.ν = μ → Finite p.idx →
        ∃ (Y : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ))
          (f : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
          (hf : W.permitted (X := X) (Y := Y) f)
          (b : p.idx → Occurrence K S (W.asSystem _ Y)),
          AllDominated f hf p.idx b ∧
          SameGaloisType p (asTuple f hf b) (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨Cl⟩ := general_levelClosure W _hpack R hR
  obtain ⟨T, hE, h⟩ := general_theorem_7_9_scheme W _hpack R hR Cl
  exact ⟨T, hE, fun μ hμ X p hpν hfin => (h μ hμ X p).1 hpν hfin⟩

end
end AEC
end

/-! ### From infra_82_joint_ext -/
section
/-!
A marked arrow carries the joint of the mark with a list to the joint of the image mark
with the image list. Reading the image joint back along the base arrow recovers the
original joint.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_joint_ext {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M N : MarkedPair K S W P} (f : MarkedArrow K S W P M N)
    {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y)) :
    SameGaloisType
      (asTuple M.incl M.incl_arrow (seqJoint M.b t))
      ((asTuple N.incl N.incl_arrow
          (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i)))).restrict
        f.onX f.onX_arrow)
      (Equiv.refl _) (Equiv.refl _) := by
  refine ⟨N.μ, N.hμ, N.Y, f.onY, SystemArrow.refl (W.asSystem N.hμ N.Y), f.onY_arrow,
    W.structural_iso N.Y N.Y _ (W.isStructIso_refl N.Y), fun v => ?_, fun i => ?_⟩
  · have h := congrArg (fun g => SystemArrow.onVertex g v) f.comm
    change (f.onY.onVertex v).comp (M.incl.onVertex v) =
      (Language.Embedding.refl K.τ _).comp
        (((SystemArrow.comp f.onX N.incl).onVertex v))
    rw [Language.Embedding.refl_comp]
    exact h
  · cases i with
    | inl k =>
      have h := f.preserves_mark k
      simp only [Equiv.refl_symm, Equiv.refl_apply, asTuple, seqJoint,
        GaloisTypeRep.restrict, SystemArrow.refl, Language.Embedding.refl_apply] at h ⊢
      exact h
    | inr j =>
      change (f.onY.mapOcc (t j)) =
        (SystemArrow.refl (W.asSystem N.hμ N.Y)).mapOcc (f.onY.mapOcc (t j))
      rfl

end
end AEC
end

/-! ### From infra_82_mark_tied_general -/
section
/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:24-26
- step: "The prescribed type of the mark in the second base is the free extension of its type in
  the first base." (same level, 3327) and "Their joint types with the marks lift freely by the
  mixed-level form of Lemma 7.2." (common larger level, 3329; mark marginal)
- excerpt: Definition 8.1 (aec.tex 3303): "for every arrow X → X', including an arrow between
  eligible levels, p_{X'} is the free extension of p_X, after identifying the base by that arrow."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The mark is carried to a tied free extension (any levels `ν ≤ μ`).** If `b` in `HA ⊇ A`
realizes `p_A`, `bN` in `HB ⊇ B` realizes `p_B`, and a commuting pair of arrows carries `b` to
`bN` read through `σ` ("taking the mark to the mark", Definition 8.1), then the type of the carried
mark over `B` is a tied free extension of the type of `b` over `A`. English, aec.tex 3327: "The
prescribed type of the mark in the second base is the free extension of its type in the first
base", from Definition 8.1 (3303) "for every arrow X → X', including an arrow between eligible
levels, p_{X'} is the free extension of p_X" (tied reading `TiedAlongGeneral`). -/
theorem infra_82_mark_tied_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (P : StationaryPrescription K S W) (hTA : P.TiedAlongGeneral)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible} (hνμ : ν ≤ μ)
    {A HA : W.Object ν hν} {B HB : W.Object μ hμ}
    (inclA : SystemArrow K S (W.asSystem hν A) (W.asSystem hν HA))
    (hinclA : W.permitted (X := A) (Y := HA) inclA)
    (inclB : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ HB))
    (hinclB : W.permitted (X := B) (Y := HB) inclB)
    (fX : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hfX : W.permitted (X := A) (Y := B) fX)
    (fY : SystemArrow K S (W.asSystem hν HA) (W.asSystem hμ HB))
    (hfY : W.permitted (X := HA) (Y := HB) fY)
    (hcomm : SystemArrow.comp inclA fY = SystemArrow.comp fX inclB)
    {idx idxN : Type u} (b : idx → Occurrence K S (W.asSystem hν HA))
    (bN : idxN → Occurrence K S (W.asSystem hμ HB)) (σ : idx ≃ idxN)
    (eA : idx ≃ (P.assign hν A).idx)
    (hA : SameGaloisType (asTuple inclA hinclA b) (P.assign hν A) eA (Equiv.refl _))
    (eB : idxN ≃ (P.assign hμ B).idx)
    (hB : SameGaloisType (asTuple inclB hinclB bN) (P.assign hμ B) eB (Equiv.refl _))
    (hcarry : ∀ i, fY.mapOcc (b i) = bN (σ i)) :
    General.IsTiedFreeMixed fX (asTuple inclA hinclA b)
      (asTuple inclB hinclB (fun k => bN (σ k))) (Equiv.refl idx) := by
  classical
  obtain ⟨hT1, hT2⟩ := hTA A B fX hfX
  have hinf : ℵ₀ ≤ ν := W.eligible_infinite ν hν
  have hfin : Finite idx := Finite.of_equiv _ (eA.trans (P.arity hν A)).symm
  have hidx : #idx < ν := (Cardinal.lt_aleph0_of_finite idx).trans_le hinf
  have hfinA : Finite (P.assign hν A).idx := Finite.of_equiv _ (P.arity hν A).symm
  have hidxA : #(P.assign hν A).idx < ν := (Cardinal.lt_aleph0_of_finite _).trans_le hinf
  -- `tp(bN∘σ / B) = p_B`, matched through `(eB.symm.trans σ.symm)`
  have hS : SameGaloisType (P.assign hμ B) (asTuple inclB hinclB (fun k => bN (σ k))) (eB.symm.trans σ.symm) (Equiv.refl _) := by
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hval⟩ := hB
    refine ⟨ρ, hρ, top, f2, f1, hf2, hf1, fun v => (hc v).symm, fun j => ?_⟩
    have h := hval (eB (σ j))
    erw [Equiv.symm_apply_apply] at h
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply]
    exact h.symm
  -- move the upper tuple from `p_B` to the carried mark
  have hpBν : ν ≤ (P.assign hμ B).ν := by rw [P.assign_level hμ B]; exact hνμ
  have H1 := infra_79s_tiedFreeMixed_right_congr fX (q := (P.assign hν A)) (qB := P.assign hμ B) (qB' := asTuple inclB hinclB (fun k => bN (σ k)))
    ((P.arity hν A).trans (P.arity hμ B).symm) (eB.symm.trans σ.symm) hT2 hS hidxA hpBν hνμ
  -- restriction of `hS` to `A`
  have hSr : SameGaloisType ((P.assign hμ B).restrict fX hfX) ((asTuple inclB hinclB (fun k => bN (σ k))).restrict fX hfX) (eB.symm.trans σ.symm) (Equiv.refl _) := by
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hval⟩ := hS
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hval⟩
    ext x
    exact DFunLike.congr_fun (hc v) (fX.onVertex v x)
  -- the mark of `HA`, read over `A`, is the carried mark restricted along `fX`
  have hext : SameGaloisType (asTuple inclA hinclA b) ((asTuple inclB hinclB (fun k => bN (σ k))).restrict fX hfX) (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨μ, hμ, HB, fY, SystemArrow.refl _, hfY,
      W.structural_iso _ _ _ (W.isStructIso_refl _), fun v => ?_, fun i => ?_⟩
    · have h := congrArg (fun g => SystemArrow.onVertex g v) hcomm
      change (fY.onVertex v).comp (inclA.onVertex v) =
        (Language.Embedding.refl K.τ _).comp ((inclB.onVertex v).comp (fX.onVertex v))
      rw [Language.Embedding.refl_comp]
      exact h
    · have h := hcarry i
      change (⟨(b i).1, fY.onVertex (b i).1 (b i).2⟩ : Occurrence K S (W.asSystem hμ HB)) =
        ⟨(bN (σ i)).1, (Language.Embedding.refl K.τ _) (bN (σ i)).2⟩
      exact h
  -- `tp(b/A)` agrees with `p_A` read through `((P.arity hν A).trans (P.arity hμ B).symm).trans (eB.symm.trans σ.symm)`, on bounded queries (diagram level)
  have hD : ∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hν A)), #β < ν →
      W.DiagramEq (X := (asTuple inclA hinclA b).host) (Y := (P.assign hν A).host)
        (typeJoint (p := asTuple inclA hinclA b) Z) (fun s => typeJoint (p := (P.assign hν A)) Z
          (Sum.map (((P.arity hν A).trans (P.arity hμ B).symm).trans (eB.symm.trans σ.symm)).symm id s)) := by
    intro β Z hβ
    have hs : #(idx ⊕ β) < ν := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hinf hidx hβ
    have hsB : #((P.assign hμ B).idx ⊕ β) < ν := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_congr (eB.symm.trans σ.symm)]
      exact Cardinal.add_lt_of_lt hinf hidx hβ
    have hpA : ν ≤ (P.assign hν A).ν := le_of_eq (P.assign_level hν A).symm
    have D1 := infra_79s_diagramEq_of_sameGalois hext Z hs (hs.trans_le hνμ)
    have D2 := W.diagram_symm _ _ _ _ (infra_79s_diagramEq_of_sameGalois hSr Z
      (hs.trans_le hpBν) (hs.trans_le hνμ))
    have D3 := W.diagram_symm _ _ _ _ (infra_79s_diagramEq_of_sameGalois hT1 Z
      (hsB.trans_le hpA) (hsB.trans_le hpBν))
    have D3' := infra_79s_dEq_transport D3 (Equiv.sumCongr (eB.symm.trans σ.symm).symm (Equiv.refl β))
      (xs' := alignJoint (eB.symm.trans σ.symm) (typeJoint (p := (P.assign hμ B).restrict fX hfX) Z))
      (ys' := alignJoint (((P.arity hν A).trans (P.arity hμ B).symm).trans (eB.symm.trans σ.symm)) (typeJoint (p := (P.assign hν A)) Z))
      (by rintro (k | x) <;> rfl)
      (by
        rintro (k | x)
        · change (P.assign hν A).val ((((P.arity hν A).trans (P.arity hμ B).symm).trans (eB.symm.trans σ.symm)).symm k) = (P.assign hν A).val (((P.arity hν A).trans (P.arity hμ B).symm).symm ((eB.symm.trans σ.symm).symm k)); rfl
        · rfl)
    have D := W.diagram_trans _ _ _ _ _ _ (W.diagram_trans _ _ _ _ _ _ D1 D2) D3'
    exact infra_79s_dEq_transport D (Equiv.refl _) (by rintro (k | x) <;> rfl)
      (by rintro (k | x) <;> rfl)
  have H2 := infra_79s_tiedFreeMixed_left_congr fX (q := (P.assign hν A)) (q' := (asTuple inclA hinclA b)) (qB := (asTuple inclB hinclB (fun k => bN (σ k))))
    (((P.arity hν A).trans (P.arity hμ B).symm).trans (eB.symm.trans σ.symm)) (((P.arity hν A).trans (P.arity hμ B).symm).trans (eB.symm.trans σ.symm)).symm H1 hD
  exact (Equiv.symm_trans_self
    (((P.arity hν A).trans (P.arity hμ B).symm).trans (eB.symm.trans σ.symm))) ▸ H2

end
end AEC
end

/-! ### From infra_82_mark_type_iso_general -/
section
/-!
- result: Lemma 8.2 (The pair isomorphism test), reflection step, mark marginal
- source: source/openai-tex/build/sections/08-marked-increments.tex:22-24
- step: Definition 8.1 "The assignment commutes with isomorphisms"
- excerpt: "A stationary finite prescription for C assigns to every object X a type p_X of a finite
  tuple, with specified component sorts. The assignment commutes with isomorphisms, ..."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Reindex both matchings of a Galois equality by one further equivalence. -/
theorem infra_82_sgt_reindex_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {t1 t2 : GaloisTypeRep K S W hμ A} {ι κ : Type u} {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι}
    (h : SameGaloisType t1 t2 e1 e2) (Y : ι ≃ κ) :
    SameGaloisType t1 t2 (e1.trans Y) (e2.trans Y) := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  exact ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun i => hv (Y.symm i)⟩

/-- Move the second matching of a Galois equality onto the first. -/
theorem infra_82_sgt_uncommon_iso_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {q q' : GaloisTypeRep K S W hμ A} {ι : Type u} {e : q.idx ≃ ι} {e' : q'.idx ≃ ι}
    (h : SameGaloisType q q' e e') :
    SameGaloisType q q' (e.trans e'.symm) (Equiv.refl q'.idx) := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun k => ?_⟩
  have h := hv (e' k)
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- **Structural isomorphisms of bases carry the mark's type (any scheme).** General-`W` port of
`infra_82_mark_type_iso_single`: if the prescription commutes with isomorphisms (Definition 8.1,
3303 "The assignment commutes with isomorphisms"), a structural isomorphism `e : N₁.X ≅ N₂.X` of
the bases of two marked pairs at one level carries `tp(b₁/N₁.X)` to `tp(b₂/N₂.X)`, the marks matched
by list position through the realizations and `arity`. Interpretation (Dec 8, not a repair): the
Galois-type compositions are made at a level with amalgamation (`hap`; Theorem 6.6, 2643 "At
sufficiently closed levels, C has amalgamation"), as in `infra_82_mark_type_auto`. -/
theorem infra_82_mark_type_iso_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hpack : IsWorkingPackage W) (P : StationaryPrescription K S W)
    (hiso : P.CommutesWithIso) (N₁ N₂ : MarkedPair K S W P) (hN : N₁.μ = N₂.μ)
    (hap : General.AmalgamationAt W N₁.hμ)
    (e : SystemArrow K S (W.asSystem N₁.hμ N₁.X) (W.asSystem N₂.hμ N₂.X))
    (he : W.permitted (X := N₁.X) (Y := N₂.X) e)
    (hbij : ∀ v, Function.Bijective (e.onVertex v)) :
    SameGaloisType (asTuple N₁.incl N₁.incl_arrow N₁.b)
      ((asTuple N₂.incl N₂.incl_arrow N₂.b).restrict e he)
      (N₁.realEq.trans (((P.arity N₁.hμ N₁.X).trans (P.arity N₂.hμ N₂.X).symm).trans
        N₂.realEq.symm)) (Equiv.refl _) := by
  obtain ⟨μ₁, hμ₁, X₁, Y₁, i₁, hi₁, bI₁, b₁, er₁, r₁, d₁⟩ := N₁
  obtain ⟨μ₂, hμ₂, X₂, Y₂, i₂, hi₂, bI₂, b₂, er₂, r₂, d₂⟩ := N₂
  change μ₁ = μ₂ at hN
  subst hN
  -- "The assignment commutes with isomorphisms" (3303)
  have hk := hiso X₁ X₂ e he hbij
  have hR₂e := infra_82_sameGalois_restrict_general e he r₂
  -- Galois transitivity at the amalgamation level (Theorem 6.6)
  have A := General.isolation_trans (p := P.assign hμ₁ X₁)
    (q := (P.assign hμ₂ X₂).restrict e he) (r := (asTuple i₂ hi₂ b₂).restrict e he) hpack hap
    (by exact P.assign_level hμ₁ X₁) (by exact P.assign_level hμ₂ X₂) rfl hk (SameGaloisType.symm hR₂e)
  have A' := infra_82_sgt_uncommon_iso_general A
  have R1' := infra_82_sgt_reindex_general r₁
    (((P.arity hμ₁ X₁).trans (P.arity hμ₁ X₂).symm).trans er₂.symm)
  exact General.isolation_trans (p := asTuple i₁ hi₁ b₁) (q := P.assign hμ₁ X₁)
    (r := (asTuple i₂ hi₂ b₂).restrict e he) hpack hap rfl (by exact P.assign_level hμ₁ X₁) rfl R1' A'


end
end AEC
end

/-! ### From infra_82_mixed_compute_diag -/
section
/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:97-99
- step: "Matched small approximation lists can be matched in the two large bases ... Those lists
  compute the transported types": the joint lists `(b₁, f₁ t₁, f₁ Z)` of `N₁.Y` and
  `(b₂, f₂ t₂, f₂ (α Z))` of `N₂.Y` have the same diagram (both are images of one list of `M₁.Y`
  under arrows).
- note: any-scheme port of `infra_82_orbit_diagram_cross_single` (ComparisonSingle /
  PairOrbitSingle); same-level form `infra_82_orbit_diagram` (proved).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_compute_diag {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M₁ M₂ N₁ N₂ : MarkedPair K S W P}
    (f₁ : MarkedArrow K S W P M₁ N₁) (f₂ : MarkedArrow K S W P M₂ N₂)
    (α : MarkedArrow K S W P M₁ M₂)
    {ι γ : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
    (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y))
    (hα : ∀ i, α.onY.mapOcc (t₁ i) = t₂ i)
    (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X))
    (hb₁ : #((M₁.bIdx ⊕ ι) ⊕ γ) < M₁.μ) (hb₂ : #((M₁.bIdx ⊕ ι) ⊕ γ) < M₂.μ)
    (hbN₁ : #((M₁.bIdx ⊕ ι) ⊕ γ) < N₁.μ) (hbN₂ : #((M₁.bIdx ⊕ ι) ⊕ γ) < N₂.μ) :
    W.DiagramEq (X := N₁.Y) (Y := N₂.Y)
      (seqJoint (seqJoint (fun k => N₁.b (f₁.markMap k)) (fun i => f₁.onY.mapOcc (t₁ i)))
        (fun j => N₁.incl.mapOcc (f₁.onX.mapOcc (Z j))))
      (seqJoint (seqJoint (fun k => N₂.b (f₂.markMap (α.markMap k)))
          (fun i => f₂.onY.mapOcc (t₂ i)))
        (fun j => N₂.incl.mapOcc (f₂.onX.mapOcc (α.onX.mapOcc (Z j))))) := by
  have hcomm : ∀ {A B : MarkedPair K S W P} (g : MarkedArrow K S W P A B)
      (x : Occurrence K S (W.asSystem A.hμ A.X)),
      g.onY.mapOcc (A.incl.mapOcc x) = B.incl.mapOcc (g.onX.mapOcc x) := fun g x =>
    congrArg (Sigma.mk x.1) (congrArg (fun h => SystemArrow.onVertex h x.1 x.2) g.comm)
  let L : (M₁.bIdx ⊕ ι) ⊕ γ → Occurrence K S (W.asSystem M₁.hμ M₁.Y) :=
    seqJoint (seqJoint M₁.b t₁) (fun j => M₁.incl.mapOcc (Z j))
  let L' : (M₁.bIdx ⊕ ι) ⊕ γ → Occurrence K S (W.asSystem M₂.hμ M₂.Y) :=
    seqJoint (seqJoint (fun k => M₂.b (α.markMap k)) t₂)
      (fun j => M₂.incl.mapOcc (α.onX.mapOcc (Z j)))
  have d1 := W.diagram_preserved M₁.Y N₁.Y f₁.onY f₁.onY_arrow L hb₁ hbN₁
  have d2 := W.diagram_preserved M₁.Y M₂.Y α.onY α.onY_arrow L hb₁ hb₂
  have d3 := W.diagram_preserved M₂.Y N₂.Y f₂.onY f₂.onY_arrow L' hb₂ hbN₂
  have e1 : (fun x => (⟨(L x).1, f₁.onY.onVertex (L x).1 (L x).2⟩ :
      Occurrence K S (W.asSystem N₁.hμ N₁.Y))) =
      seqJoint (seqJoint (fun k => N₁.b (f₁.markMap k)) (fun i => f₁.onY.mapOcc (t₁ i)))
        (fun j => N₁.incl.mapOcc (f₁.onX.mapOcc (Z j))) := by
    funext x
    rcases x with (k | i) | j
    · exact f₁.preserves_mark k
    · rfl
    · exact hcomm f₁ (Z j)
  have e2 : (fun x => (⟨(L x).1, α.onY.onVertex (L x).1 (L x).2⟩ :
      Occurrence K S (W.asSystem M₂.hμ M₂.Y))) = L' := by
    funext x
    rcases x with (k | i) | j
    · exact α.preserves_mark k
    · exact hα i
    · exact hcomm α (Z j)
  have e3 : (fun x => (⟨(L' x).1, f₂.onY.onVertex (L' x).1 (L' x).2⟩ :
      Occurrence K S (W.asSystem N₂.hμ N₂.Y))) =
      seqJoint (seqJoint (fun k => N₂.b (f₂.markMap (α.markMap k)))
          (fun i => f₂.onY.mapOcc (t₂ i)))
        (fun j => N₂.incl.mapOcc (f₂.onX.mapOcc (α.onX.mapOcc (Z j)))) := by
    funext x
    rcases x with (k | i) | j
    · exact f₂.preserves_mark _
    · rfl
    · exact hcomm f₂ _
  rw [e1] at d1
  rw [e2] at d2
  rw [e3] at d3
  exact W.diagram_trans _ _ _ _ _ _
    (W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ d1) d2) d3

end
end AEC
end

/-! ### From infra_82_mixed_preserve_lift_empty -/
section
/-!
Tied freeness of an empty mark joint with an empty list, along a mixed-level marked arrow.
There is no tuple entry, so a sequence-move of the parameters is the diagram of their pushes
along the two inclusions.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_82_mixed_preserve_match -/
section
/-!
# Hole tip `infra_82_mixed_preserve_match`

English (Lemma 8.2 proof): "Matched small approximation lists can be matched in
the two large bases by underlying homogeneity."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_preserve_match {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ R → θ ≤ M₁.μ → M₁.μ = M₂.μ → N₁.μ ∈ R → θ ≤ N₁.μ → N₁.μ = N₂.μ →
        M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ (σ : M₁.bIdx ≃ M₂.bIdx) (α : MarkedArrow K S W P M₁ M₂),
            α.markMap = σ → (∀ i, α.onY.mapOcc (t₁ i) = t₂ i) →
            ∀ {γ : Type u}
              (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
              IsIsolatingFragment
                (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
                (Equiv.refl (M₁.bIdx ⊕ ι)) Z →
              ∃ e : SystemArrow K S (W.asSystem N₁.hμ N₁.X) (W.asSystem N₂.hμ N₂.X),
                W.permitted (X := N₁.X) (Y := N₂.X) e ∧
                (∀ v, Function.Bijective (e.onVertex v)) ∧
                ∀ j, e.mapOcc (f₁.onX.mapOcc (Z j)) =
                  f₂.onX.mapOcc (α.onX.mapOcc (Z j)) := by
  classical
  refine ⟨0, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ _hMR _hθ hMeq _hNR _hθN hNeq hlt ι t₁ _t₂ _hι σ α hασ _hαt γ Z hZ
  have hγ : #γ < M₁.μ := hZ.1
  have hγM₂ : #γ < M₂.μ := hMeq ▸ hγ
  have hγN : #γ < N₁.μ := hγ.trans hlt
  have hγN₂ : #γ < N₂.μ := hNeq ▸ hγN
  have d1 := W.diagram_preserved M₁.X N₁.X f₁.onX f₁.onX_arrow Z hγ hγN
  have d2 := W.diagram_preserved M₁.X M₂.X α.onX α.onX_arrow Z hγ hγM₂
  have d3 := W.diagram_preserved M₂.X N₂.X f₂.onX f₂.onX_arrow
    (fun j => α.onX.mapOcc (Z j)) hγM₂ hγN₂
  have d12 := W.diagram_trans N₁.X M₁.X M₂.X _ _ _
    (W.diagram_symm M₁.X N₁.X _ _ d1) d2
  have d := W.diagram_trans N₁.X M₂.X N₂.X _ _ _
    d12 d3
  -- The two large bases have the same cardinal. Proof irrelevance identifies the
  -- eligibility proofs, so same-level homogeneity applies.
  obtain ⟨μ1, hμ1, X1, Y1, incl1, hincl1, bIdx1, bb1, rEq1, hreal1, hdom1⟩ := N₁
  obtain ⟨μ2, hμ2, X2, Y2, incl2, hincl2, bIdx2, bb2, rEq2, hreal2, hdom2⟩ := N₂
  have hμμ : μ1 = μ2 := hNeq
  subst hμμ
  have hp : hμ1 = hμ2 := proof_irrel _ _
  subst hp
  have hcard : #γ < μ1 := hγN
  obtain ⟨e, heIso, hmap⟩ :=
    (W.diagram_iso X1 X2 (fun j => f₁.onX.mapOcc (Z j))
      (fun j => f₂.onX.mapOcc (α.onX.mapOcc (Z j))) hcard).mp d
  refine ⟨e, W.structural_iso X1 X2 e heIso, W.isStructIso_bijective X1 X2 e heIso, ?_⟩
  intro j
  simpa [SystemArrow.mapOcc] using (hmap j).symm

end
end AEC
end

/-! ### From infra_82_mixed_preserve_test -/
section
/-!
# Hole tip `infra_82_mixed_preserve_test`

English (Lemma 8.2 proof): "The pair isomorphism test applies at the large level."

The test is the right-to-left half of the pointed pair-isomorphism criterion. Proposition 7.5(2)
supplies it on an eligible subclass, not on every level past a threshold.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_preserve_test {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ (N₁ N₂ : MarkedPair K S W P),
        N₁.μ ∈ T → N₁.μ = N₂.μ →
        ∀ (e : SystemArrow K S (W.asSystem N₁.hμ N₁.X) (W.asSystem N₂.hμ N₂.X))
          (he : W.permitted (X := N₁.X) (Y := N₂.X) e),
          (∀ v, Function.Bijective (e.onVertex v)) →
          ∀ (σ : N₁.bIdx ≃ N₂.bIdx) {ι : Type u}
            (s₁ : ι → Occurrence K S (W.asSystem N₁.hμ N₁.Y))
            (s₂ : ι → Occurrence K S (W.asSystem N₂.hμ N₂.Y)),
            #ι < N₁.μ →
            (∀ i (x : Occurrence K S (W.asSystem N₁.hμ N₁.X)),
              s₁ i = N₁.incl.mapOcc x → s₂ i = N₂.incl.mapOcc (e.mapOcc x)) →
            SameGaloisType
              (asTuple N₁.incl N₁.incl_arrow (Sum.elim s₁ N₁.b))
              (markedJointOver N₁ N₂ e he σ s₂)
              (Equiv.refl (ι ⊕ N₁.bIdx)) (Equiv.refl (ι ⊕ N₁.bIdx)) →
            PairOrbitEq N₁ N₂ σ s₁ s₂ := by
  obtain ⟨T, hE, hpoint⟩ :=
    infra_82_pointed_eligible W P hpack harr hiso hcompIso hElig
  have hcap : EligibleSubclass W.eligible (T ∩ R) := EligibleSubclass.inter hE hR
  refine ⟨T ∩ R, ⟨fun _ h => h.2, hcap.2.1, hcap.2.2⟩, ?_⟩
  intro N₁ N₂ hμ hlev e he hbij σ ι s₁ s₂ hι hbase hsgt
  have hμ₂ : N₂.μ ∈ T := hlev ▸ hμ.1
  obtain ⟨arr, hX, hσ, hY, hmap⟩ :=
    (hpoint N₁ N₂ e hμ.1 hμ₂ hbij he σ s₁ s₂ hι).2 ⟨hbase, hsgt⟩
  exact ⟨arr, hσ, fun v => by rw [hX]; exact hbij v, hY, hmap⟩

end
end AEC
end

/-! ### From infra_82_mixed_reflect_homo -/
section
/-!
Small-level homogeneity extends this match to an isomorphism of the small bases.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_reflect_homo {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M₁ M₂ : MarkedPair K S W P),
        M₁.μ ∈ R → θ ≤ M₁.μ → M₁.μ = M₂.μ →
        ∀ {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X))
          (Wcopy : γ → Occurrence K S (W.asSystem M₂.hμ M₂.X)),
          #γ < M₁.μ →
          W.DiagramEq (X := M₁.X) (Y := M₂.X) Z Wcopy →
          ∃ e : SystemArrow K S (W.asSystem M₁.hμ M₁.X) (W.asSystem M₂.hμ M₂.X),
            W.permitted (X := M₁.X) (Y := M₂.X) e ∧
            (∀ v, Function.Bijective (e.onVertex v)) ∧
            ∀ j, e.mapOcc (Z j) = Wcopy j := by
  refine ⟨0, ?_⟩
  intro M₁ M₂ _hMR _hθ hMeq γ Z Wcopy hγ hD
  -- The two small bases have the same cardinal. Proof irrelevance identifies the
  -- eligibility proofs, so same-level homogeneity applies to the matched lists.
  obtain ⟨μ1, hμ1, X1, Y1, incl1, hincl1, bIdx1, bb1, rEq1, hreal1, hdom1⟩ := M₁
  obtain ⟨μ2, hμ2, X2, Y2, incl2, hincl2, bIdx2, bb2, rEq2, hreal2, hdom2⟩ := M₂
  have hμμ : μ1 = μ2 := hMeq
  subst hμμ
  have hp : hμ1 = hμ2 := proof_irrel _ _
  subst hp
  obtain ⟨e, heIso, hmap⟩ := (W.diagram_iso X1 X2 Z Wcopy hγ).mp hD
  refine ⟨e, W.structural_iso X1 X2 e heIso, W.isStructIso_bijective X1 X2 e heIso, ?_⟩
  intro j
  simpa [SystemArrow.mapOcc] using (hmap j).symm

end
end AEC
end

/-! ### From infra_82_mixed_reflect_realize -/
section
/-!
Inside the second small base, realize a copy of this list over the second small approximation list and the required base entries. This is a bounded realization problem: the diagram of the second list is unchanged under its mixed embedding, and mixed saturation in the underlying scheme realizes the joint diagram.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Lemma 8.2 proof, reflection (aec.tex 3331): "Inside the second small base, realize a copy of
this list over the second small approximation list and the required base entries. This is a bounded
realization problem: the diagram of the second list is unchanged under its mixed embedding, and mixed
saturation in the underlying scheme realizes the joint diagram."
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): the stub realized the copy `Wcopy` of the
transported list `β f₁ Z` alone, so nothing tied it to the second pair's tuple and the types step
could not be proved. The copy is now realized *over the second small approximation list* `Z₂`, as
the English says: the joint list `(Z₂, Wcopy)` of `M₂.X` has the diagram of `(f₂ Z₂, β f₁ Z)` in
`N₂.X`. Proof: `f₂` preserves the diagram of `Z₂` ("unchanged under its mixed embedding"),
saturation (Definition 5.2(3), `IsSaturated`) realizes the joint diagram in an extension, and
same-level homogeneity pulls it back into `M₂.X` (the argument of
`General.general_615_saturated_in_object`, "Consequently all objects at any one eligible level are
isomorphic"). -/
theorem infra_82_mixed_reflect_realize {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ R → θ ≤ M₁.μ → M₁.μ = M₂.μ → N₁.μ ∈ R → θ ≤ N₁.μ → N₁.μ = N₂.μ →
        M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ (β : MarkedArrow K S W P N₁ N₂) {γ : Type u}
            (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
            #γ < M₁.μ →
            W.DiagramEq (X := N₁.X) (Y := N₂.X)
              (fun j => f₁.onX.mapOcc (Z j))
              (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) →
          ∀ {γ₂ : Type u} (Z₂ : γ₂ → Occurrence K S (W.asSystem M₂.hμ M₂.X)),
            #γ₂ < M₁.μ →
            ∃ Wcopy : γ → Occurrence K S (W.asSystem M₂.hμ M₂.X),
              W.DiagramEq (X := M₂.X) (Y := N₂.X) (Sum.elim Z₂ Wcopy)
                (Sum.elim (fun j => f₂.onX.mapOcc (Z₂ j))
                  (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j)))) := by
  classical
  refine ⟨0, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ _hMR _hθ hMeq _hNR _hθN hNeq hlt ι _t₁ _t₂ _hι β γ Z hγ _hD γ₂ Z₂ hγ₂
  have hinf : ℵ₀ ≤ M₂.μ := W.eligible_infinite _ M₂.hμ
  have hγM : #γ < M₂.μ := hMeq ▸ hγ
  have hγ₂M : #γ₂ < M₂.μ := hMeq ▸ hγ₂
  have hlt2 : M₂.μ < N₂.μ := hMeq ▸ hNeq ▸ hlt
  have hsum : #(γ₂ ⊕ γ) < M₂.μ := by
    simp only [Cardinal.mk_sum, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hγ₂M hγM
  -- the diagram of the second list is unchanged under its mixed embedding
  have hpres := W.diagram_preserved M₂.X N₂.X f₂.onX f₂.onX_arrow Z₂ hγ₂M (hγ₂M.trans hlt2)
  -- saturation realizes the joint diagram in an extension
  obtain ⟨Y, g, zs, hg, hzs1, hzs2⟩ := hpack.2.2.1.saturated M₂.X N₂.X Z₂
    (fun j => f₂.onX.mapOcc (Z₂ j))
    (Sum.elim (fun j => f₂.onX.mapOcc (Z₂ j)) (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))))
    hγ₂M hγM (fun _ => rfl) hpres
  -- same-level homogeneity pulls the realization back into `M₂.X`
  have hd1 := W.diagram_preserved M₂.X Y g hg Z₂ hγ₂M hγ₂M
  obtain ⟨θ, hθ, hθx⟩ := (W.diagram_iso M₂.X Y Z₂ _ hγ₂M).1 hd1
  have hbij := W.isStructIso_bijective M₂.X Y θ hθ
  choose x hx using fun j : γ₂ ⊕ γ => (hbij (zs j).1).2 (zs j).2
  let zs' : γ₂ ⊕ γ → Occurrence K S (W.asSystem M₂.hμ M₂.X) := fun j => ⟨(zs j).1, x j⟩
  have hleft : ∀ i, zs' (Sum.inl i) = Z₂ i := by
    intro i
    have key : ∀ (a : Occurrence K S (W.asSystem M₂.hμ Y))
        (y : ((W.asSystem M₂.hμ M₂.X).obj a.1).carrier) (b : Occurrence K S (W.asSystem M₂.hμ M₂.X)),
        a = ⟨b.1, θ.onVertex b.1 b.2⟩ → θ.onVertex a.1 y = a.2 →
          (⟨a.1, y⟩ : Occurrence K S (W.asSystem M₂.hμ M₂.X)) = b := by
      rintro ⟨v, a2⟩ y ⟨v', b2⟩ h hy
      simp only [Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have h' := eq_of_heq h
      subst h'
      exact congrArg (Sigma.mk v) ((hbij v).1 hy)
    exact key (zs (Sum.inl i)) (x (Sum.inl i)) (Z₂ i) ((hzs1 i).trans (hθx i)) (hx _)
  have h6 : W.DiagramEq (X := M₂.X) (Y := Y) zs' zs :=
    (W.diagram_iso M₂.X Y zs' zs hsum).2 ⟨θ, hθ, fun j => Sigma.ext rfl (heq_of_eq (hx j).symm)⟩
  have hfin := W.diagram_trans _ _ _ _ _ _ h6 hzs2
  refine ⟨fun j => zs' (Sum.inr j), infra_72s_dEq_congr hfin ?_ (fun _ => rfl)⟩
  rintro (j | j)
  · exact hleft j
  · rfl

end
end AEC
end

/-! ### From infra_82_mixed_reflect_transport -/
section
/-!
It transports the first small approximation list into the second large base.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_mixed_reflect_transport {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ R → θ ≤ M₁.μ → M₁.μ = M₂.μ → N₁.μ ∈ R → θ ≤ N₁.μ → N₁.μ = N₂.μ →
        M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y)), #ι < M₁.μ →
          ∀ (β : MarkedArrow K S W P N₁ N₂),
            ∀ {γ : Type u} (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
              IsIsolatingFragment
                (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
                (Equiv.refl (M₁.bIdx ⊕ ι)) Z →
              W.DiagramEq (X := N₁.X) (Y := N₂.X)
                (fun j => f₁.onX.mapOcc (Z j))
                (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) := by
  refine ⟨0, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ _hMR _hθ _hMeq _hNR _hθN hNeq hlt ι _t₁ _hι β γ Z hZ
  have hγ : #γ < M₁.μ := hZ.1
  have hγN : #γ < N₁.μ := hγ.trans hlt
  have hγN₂ : #γ < N₂.μ := hNeq ▸ hγN
  have hD := W.diagram_preserved N₁.X N₂.X β.onX β.onX_arrow
    (fun j => f₁.onX.mapOcc (Z j)) hγN hγN₂
  simpa [SystemArrow.mapOcc] using hD

end
end AEC
end

/-! ### From infra_82_orbit_same_level_joint_empty -/
section
/-!
Tied freeness of the mark joint with an empty list. The extra index is empty, so the joint is
the mark reindexed along `bIdx ⊕ ι ≃ bIdx`, and tied freeness transports with the diagrams.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Drop an empty summand from the front of a joint index. -/
def jointEmptyAssoc {bIdx ι β : Type u} [IsEmpty ι] : (bIdx ⊕ ι) ⊕ β ≃ bIdx ⊕ β where
  toFun
    | Sum.inl (Sum.inl k) => Sum.inl k
    | Sum.inl (Sum.inr i) => IsEmpty.elim ‹IsEmpty ι› i
    | Sum.inr j => Sum.inr j
  invFun
    | Sum.inl k => Sum.inl (Sum.inl k)
    | Sum.inr j => Sum.inr j
  left_inv := by
    intro t
    cases t with
    | inl x =>
      cases x with
      | inl _ => rfl
      | inr i => exact IsEmpty.elim ‹IsEmpty ι› i
    | inr _ => rfl
  right_inv := by
    intro t
    cases t with
    | inl _ => rfl
    | inr _ => rfl


end
end AEC
end

/-! ### From infra_82_orbit_same_level_mark_empty -/
section
/-!
Tied freeness of an empty mark. There is no tuple entry to move, so a sequence-move of the
parameters is already the diagram of their pushes along the two inclusions.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_82_iso_extend_general -/
section
/-!
# Hole tip `infra_82_iso_extend_general`

Single open tip: this module ends with the hole theorem.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.2 proof): "An isomorphism of the two bases matching these lists
exists by bounded diagram homogeneity in C. ... The first part of the Lemma gives
an isomorphism of the pairs taking the old tuple to its image." Base iso extends
to a pair iso. Port of `infra_82_iso_single` / `infra_82_pair_extend`.

Specializes the pointed test at the empty extra tuple (`PEmpty`), after matching marks
along the free-extension identification from `P.along`. Prop 7.5(2) enters through
`infra_82_pointed_general`. -/
theorem infra_82_iso_extend_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ hT : Tail W.eligible T,
      ∀ (M N : MarkedPair K S W P)
        (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
        M.μ ∈ T → N.μ ∈ T →
        (∀ v, Function.Bijective (e.onVertex v)) →
        W.permitted (X := M.X) (Y := N.X) e →
        ∃ arr : MarkedArrow K S W P M N, arr.onX = e ∧
          ∀ v, Function.Bijective (arr.onY.onVertex v) := by
  classical
  -- Nest amalgamation under the Prop 7.5 eligible subclass, then specialize the
  -- pointed test at the empty extra tuple.
  obtain ⟨Tpt, hTptElig, h75leaf⟩ := infra_75_iso_arbitrary W hpack (hcompIso.overBase harr) hElig
  obtain ⟨Tam, hTam, hsub, hAm⟩ := retAmalgamationTail W hpack Tpt hTptElig
  -- Rebuild the pointed test on `Tam ⊆ Tpt` via the leaf (same as `pointed_general`).
  refine ⟨Tam, hTam, fun M N e hM hN hbij he => ?_⟩
  have hMpt : M.μ ∈ Tpt := hsub hM
  have hNpt : N.μ ∈ Tpt := hsub hN
  have hap : General.AmalgamationAt W M.hμ := by
    have := (hAm M.μ hM).1
    convert this
  have hι : #(PEmpty.{u + 1}) < M.μ := by
    rw [Cardinal.mk_eq_zero]
    exact Cardinal.aleph0_pos.trans_le (W.eligible_infinite M.μ M.hμ)
  let tEmpty : PEmpty.{u + 1} → Occurrence K S (W.asSystem M.hμ M.Y) := fun i => i.elim
  let tEmpty' : PEmpty.{u + 1} → Occurrence K S (W.asSystem N.hμ N.Y) := fun i => i.elim
  have hbase : ∀ i (x : Occurrence K S (W.asSystem M.hμ M.X)),
      tEmpty i = M.incl.mapOcc x → tEmpty' i = N.incl.mapOcc (e.mapOcc x) :=
    fun i => i.elim
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v0⟩ := hv
    have hlev : M.μ = N.μ := by
      have h1 : #((W.asSystem M.hμ M.X).obj v0).carrier = M.μ := W.vertex_card M.hμ M.X v0
      have h2 : #((W.asSystem N.hμ N.X).obj v0).carrier = N.μ := W.vertex_card N.hμ N.X v0
      rw [← h1, ← h2]
      exact Cardinal.mk_congr (Equiv.ofBijective _ (hbij v0))
    obtain ⟨σ, hMark⟩ := infra_82_mark_galois_along hpack e he hlev hap
    have hGal := infra_82_sgt_pempty_of_marks e he σ hMark
    -- Pointed sufficiency via the nested Prop 7.5 leaf.
    have hPoint :=
      infra_82_pointed_sufficiency_general harr M N e hbij he σ tEmpty tEmpty' hι
        ⟨hbase, hGal⟩
        (fun {X Y Y₂} incl hincl incl₂ hincl₂ {bIdx} b b₂ hb hAll hAll₂ hGal' =>
          (h75leaf M.μ hMpt (X := X) (Y := Y) incl hincl b hb hAll).1
            Y₂ incl₂ hincl₂ b₂ hAll₂ hGal')
    obtain ⟨arr, hX, -, hY, -⟩ := hPoint
    exact ⟨arr, hX, hY⟩
  · obtain ⟨e0, -, -⟩ := P.along e he
    let σ : M.bIdx ≃ N.bIdx := M.realEq.trans (e0.trans N.realEq.symm)
    have hGal : SameGaloisType
        (asTuple M.incl M.incl_arrow (Sum.elim tEmpty M.b))
        (markedJointOver M N e he σ tEmpty') (Equiv.refl _) (Equiv.refl _) := by
      let φ : SystemArrow K S (W.asSystem M.hμ M.Y) (W.asSystem N.hμ N.Y) :=
        ⟨fun v => (hv ⟨v⟩).elim, fun v => (hv ⟨v⟩).elim, fun {i} _ _ => (hv ⟨i⟩).elim⟩
      refine ⟨N.μ, N.hμ, N.Y, φ, SystemArrow.refl _,
        (harr (X := M.Y) (Y := N.Y) φ).mpr ⟨fun v => (hv ⟨v⟩).elim, DD.preserves_of_isEmpty hv φ⟩,
        W.structural_iso _ _ _ (W.isStructIso_refl _), fun v => (hv ⟨v⟩).elim,
        fun i => (hv ⟨((asTuple M.incl M.incl_arrow (Sum.elim tEmpty M.b)).val
          ((Equiv.refl _).symm i)).1⟩).elim⟩
    have hPoint :=
      infra_82_pointed_sufficiency_general harr M N e hbij he σ tEmpty tEmpty' hι
        ⟨hbase, hGal⟩
        (fun {X Y Y₂} incl hincl incl₂ hincl₂ {bIdx} b b₂ hb hAll hAll₂ hGal' =>
          (h75leaf M.μ hMpt (X := X) (Y := Y) incl hincl b hb hAll).1
            Y₂ incl₂ hincl₂ b₂ hAll₂ hGal')
    obtain ⟨arr, hX, -, hY, -⟩ := hPoint
    exact ⟨arr, hX, hY⟩

/-- Base isomorphism extends to a pair isomorphism on an eligible subclass of `R`. -/
theorem infra_82_iso_extend_eligible {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso)
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ (M N : MarkedPair K S W P)
        (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
        M.μ ∈ T → N.μ ∈ T →
        (∀ v, Function.Bijective (e.onVertex v)) →
        W.permitted (X := M.X) (Y := N.X) e →
        ∃ arr : MarkedArrow K S W P M N, arr.onX = e ∧
          ∀ v, Function.Bijective (arr.onY.onVertex v) := by
  classical
  obtain ⟨Tpt, hTpt, _h75⟩ := infra_75_iso_arbitrary W hpack (hcompIso.overBase harr) hElig
  have hInt : EligibleSubclass W.eligible (Tpt ∩ R) := EligibleSubclass.inter hTpt hR
  obtain ⟨Tam, hTam, hsub, hAm⟩ := infra_82_amalgam_eligible W hpack (Tpt ∩ R) hInt
  have hER : EligibleSubclass R Tam :=
    ⟨fun μ hμ => (hsub hμ).2, hTam.2.1, hTam.2.2⟩
  refine ⟨Tam, hER, fun M N e hM hN hbij he => ?_⟩
  have hMpt : M.μ ∈ Tpt := (hsub hM).1
  have hap : General.AmalgamationAt W M.hμ := by
    have := hAm M.μ hM
    convert this
  have hι : #(PEmpty.{u + 1}) < M.μ := by
    rw [Cardinal.mk_eq_zero]
    exact Cardinal.aleph0_pos.trans_le (W.eligible_infinite M.μ M.hμ)
  let tEmpty : PEmpty.{u + 1} → Occurrence K S (W.asSystem M.hμ M.Y) := fun i => i.elim
  let tEmpty' : PEmpty.{u + 1} → Occurrence K S (W.asSystem N.hμ N.Y) := fun i => i.elim
  have hbase : ∀ i (x : Occurrence K S (W.asSystem M.hμ M.X)),
      tEmpty i = M.incl.mapOcc x → tEmpty' i = N.incl.mapOcc (e.mapOcc x) :=
    fun i => i.elim
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v0⟩ := hv
    have hlev : M.μ = N.μ := by
      have h1 : #((W.asSystem M.hμ M.X).obj v0).carrier = M.μ := W.vertex_card M.hμ M.X v0
      have h2 : #((W.asSystem N.hμ N.X).obj v0).carrier = N.μ := W.vertex_card N.hμ N.X v0
      rw [← h1, ← h2]
      exact Cardinal.mk_congr (Equiv.ofBijective _ (hbij v0))
    obtain ⟨σ, hMark⟩ := infra_82_mark_galois_along hpack e he hlev hap
    have hGal := infra_82_sgt_pempty_of_marks e he σ hMark
    have hPoint :=
      infra_82_pointed_sufficiency_general harr M N e hbij he σ tEmpty tEmpty' hι
        ⟨hbase, hGal⟩
        (fun {X Y Y₂} incl hincl incl₂ hincl₂ {bIdx} b b₂ hb hAll hAll₂ hGal' =>
          (_h75 M.μ hMpt (X := X) (Y := Y) incl hincl b hb hAll).1
            Y₂ incl₂ hincl₂ b₂ hAll₂ hGal')
    obtain ⟨arr, hX, -, hY, -⟩ := hPoint
    exact ⟨arr, hX, hY⟩
  · obtain ⟨e0, -, -⟩ := P.along e he
    let σ : M.bIdx ≃ N.bIdx := M.realEq.trans (e0.trans N.realEq.symm)
    have hGal : SameGaloisType
        (asTuple M.incl M.incl_arrow (Sum.elim tEmpty M.b))
        (markedJointOver M N e he σ tEmpty') (Equiv.refl _) (Equiv.refl _) := by
      let φ : SystemArrow K S (W.asSystem M.hμ M.Y) (W.asSystem N.hμ N.Y) :=
        ⟨fun v => (hv ⟨v⟩).elim, fun v => (hv ⟨v⟩).elim, fun {i} _ _ => (hv ⟨i⟩).elim⟩
      refine ⟨N.μ, N.hμ, N.Y, φ, SystemArrow.refl _,
        (harr (X := M.Y) (Y := N.Y) φ).mpr ⟨fun v => (hv ⟨v⟩).elim, DD.preserves_of_isEmpty hv φ⟩,
        W.structural_iso _ _ _ (W.isStructIso_refl _), fun v => (hv ⟨v⟩).elim,
        fun i => (hv ⟨((asTuple M.incl M.incl_arrow (Sum.elim tEmpty M.b)).val
          ((Equiv.refl _).symm i)).1⟩).elim⟩
    have hPoint :=
      infra_82_pointed_sufficiency_general harr M N e hbij he σ tEmpty tEmpty' hι
        ⟨hbase, hGal⟩
        (fun {X Y Y₂} incl hincl incl₂ hincl₂ {bIdx} b b₂ hb hAll hAll₂ hGal' =>
          (_h75 M.μ hMpt (X := X) (Y := Y) incl hincl b hb hAll).1
            Y₂ incl₂ hincl₂ b₂ hAll₂ hGal')
    obtain ⟨arr, hX, -, hY, -⟩ := hPoint
    exact ⟨arr, hX, hY⟩

end
end AEC
end

/-! ### From infra_82_exists_general -/
section
/-!
# Lemma 8.2, existence

Existence is the finite clause of Theorem 7.9, fed to the proved reduction
`infra_82_exists_general_of_finite_realization`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_82_exists_eligible {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ hE : EligibleSubclass R T,
      ∀ μ (hμ : μ ∈ T) (X : W.Object μ ((EligibleSubclass.trans hE hR).1 hμ)),
        ∃ M : MarkedPair K S W P, M.μ = μ ∧
          ∃ e : SystemArrow K S (W.asSystem _ X) (W.asSystem _ M.X),
            W.permitted (X := X) (Y := M.X) e ∧ ∀ v, Function.Bijective (e.onVertex v) := by
  obtain ⟨T, hE, hfinite⟩ := infra_82_finite_realization W P hpack harr hiso R hR
  have hTW : EligibleSubclass W.eligible T := EligibleSubclass.trans hE hR
  have hT : Tail W.eligible T := ⟨hTW.1, hTW.2.1⟩
  refine ⟨T, hE, fun μ hμ X => ?_⟩
  let hel := Tail.mem hT hμ
  have hfin : Finite (P.assign hel X).idx := Finite.of_equiv _ (P.arity hel X).symm
  obtain ⟨Y, f, hf, b, hAll, htype⟩ := hfinite μ hμ X (P.assign hel X) (P.assign_level hel X) hfin
  let e := SystemArrow.refl (W.asSystem hel X)
  have he : W.permitted X X e := W.structural_iso X X e (W.isStructIso_refl X)
  exact ⟨⟨μ, hel, X, Y, f, hf, _, b, Equiv.refl _, htype.symm, hAll⟩,
    rfl, e, he, fun _ => Function.bijective_id⟩


end
end AEC
end

/-! ### From infra_82_mixed_mark_pos -/
section
/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:94-100
- step: Their joint types with the marks lift freely by the mixed-level form of Lemma 7.2.
- excerpt: The argument also proves preservation when two small pairs with a bounded match are mapped to a common larger level. Their joint types with the marks lift freely by the mixed-level form of Lemma 7.2. Matched small approximation lists can be matched in the two large bases by underlying homogeneity. Those lists compute the transported types, and the pair isomorphism test applies at the large level.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Lemma 8.2 proof, aec.tex 3329: "Their joint types with the marks lift freely by the mixed-level
form of Lemma 7.2" — the mark marginal. Interpretation (Dec 8, not a repair): the prescription is a
Definition 8.1 prescription in the tied reading `TiedAlongGeneral` (3303 "for every arrow X → X',
including an arrow between eligible levels, p_{X'} is the free extension of p_X"). Proof:
`infra_82_mark_tied_general` at levels `M.μ < N.μ` (no threshold needed, `θ = 0`). -/
theorem infra_82_mixed_mark_pos {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ R → θ ≤ M.μ → N.μ ∈ R → M.μ < N.μ → Nonempty M.bIdx →
        AEC.General.IsTiedFreeMixed f.onX
          (asTuple M.incl M.incl_arrow M.b)
          (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k)))
          (Equiv.refl M.bIdx) := by
  refine ⟨0, fun M N f _ _ _ hlt _ => ?_⟩
  exact infra_82_mark_tied_general P hTA hlt.le M.incl M.incl_arrow N.incl N.incl_arrow f.onX
    f.onX_arrow f.onY f.onY_arrow f.comm M.b N.b f.markMap M.realEq M.realizes N.realEq N.realizes
    f.preserves_mark

end
end AEC
end

/-! ### From infra_82_mixed_preserve_lift_list -/
section
/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:94-100
- step: Their joint types with the marks lift freely by the mixed-level form of Lemma 7.2.
- excerpt: Their joint types with the marks lift freely by the mixed-level form of Lemma 7.2. Matched small approximation lists can be matched in the two large bases by underlying homogeneity. Those lists compute the transported types, and the pair isomorphism test applies at the large level.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Lemma 8.2 proof, aec.tex 3329: "Their joint types with the marks lift freely by the mixed-level
form of Lemma 7.2." REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): the stub had the
threshold shape (`∃ θ`, levels in the given `R` above `θ`), which cannot absorb the further closure
refinement that Lemma 7.2 needs ("at sufficiently closed eligible levels", 2816); it now returns an
eligible subclass `T` of `R` (as `infra_82_orbit_same_level_joint_pos`, the same-level analogue),
and takes `[CategoricalInUnboundedlyMany K]` and the Definition 8.1 hypothesis `hTA` (3303) for the mark
marginal. Assembly: Lemma 7.2 mixed (`infra_72s_tied_of_isolated_mixed`) applied to the joint
`(b, t)` (isolated relative to `b` by all-domination, Definition 7.4) with the marginal from
`infra_82_mark_tied_general`, then reindexed to `N.b` by the mark matching. -/
theorem infra_82_mixed_preserve_lift_list {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ →
        M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          Nonempty ι →
          ∀ (σ : M₁.bIdx ≃ M₂.bIdx) (α : MarkedArrow K S W P M₁ M₂),
            α.markMap = σ → (∀ i, α.onY.mapOcc (t₁ i) = t₂ i) →
            AEC.General.IsTiedFreeMixed f₁.onX
              (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
              (asTuple N₁.incl N₁.incl_arrow
                (seqJoint N₁.b (fun i => f₁.onY.mapOcc (t₁ i))))
              (Equiv.sumCongr f₁.markMap (Equiv.refl ι)) ∧
            AEC.General.IsTiedFreeMixed f₂.onX
              (asTuple M₂.incl M₂.incl_arrow (seqJoint M₂.b t₂))
              (asTuple N₂.incl N₂.incl_arrow
                (seqJoint N₂.b (fun i => f₂.onY.mapOcc (t₂ i))))
              (Equiv.sumCongr f₂.markMap (Equiv.refl ι)) := by
  obtain ⟨T, hT, h72⟩ := infra_72s_tied_of_isolated_mixed W hpack R hR
  refine ⟨T, hT, ?_⟩
  have side : ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
      M.μ ∈ T → N.μ ∈ T → M.μ < N.μ →
      ∀ {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
        AEC.General.IsTiedFreeMixed f.onX
          (asTuple M.incl M.incl_arrow (seqJoint M.b t))
          (asTuple N.incl N.incl_arrow
            (seqJoint N.b (fun i => f.onY.mapOcc (t i))))
          (Equiv.sumCongr f.markMap (Equiv.refl ι)) := by
    intro M N f hMT hNT hlt ι t hι
    have hfin : Finite M.bIdx :=
      Finite.of_equiv _ (M.realEq.trans (P.arity M.hμ M.X)).symm
    have hb : #M.bIdx < M.μ :=
      (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite M.μ M.hμ)
    have hidx : #(M.bIdx ⊕ ι) < M.μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (W.eligible_infinite M.μ M.hμ) hb hι
    have hMark := infra_82_mark_tied_general P hTA hlt.le M.incl M.incl_arrow N.incl
      N.incl_arrow f.onX f.onX_arrow f.onY f.onY_arrow f.comm M.b N.b f.markMap M.realEq
      M.realizes N.realEq N.realizes f.preserves_mark
    have H := h72 M.X N.X f.onX f.onX_arrow
      (asTuple M.incl M.incl_arrow (seqJoint M.b t))
      (asTuple N.incl N.incl_arrow
        (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i))))
      (Equiv.refl _) (Equiv.refl _) hlt.le hMT hNT hidx rfl rfl (M.dominated ι t hι)
      (infra_82_joint_ext f t) hMark
    have hrefl : W.permitted (X := N.Y) (Y := N.Y) (SystemArrow.refl _) :=
      W.structural_iso _ _ _ (W.isStructIso_refl _)
    have hS : SameGaloisType
        (asTuple N.incl N.incl_arrow
          (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i))))
        (asTuple N.incl N.incl_arrow (seqJoint N.b (fun i => f.onY.mapOcc (t i))))
        (Equiv.sumCongr f.markMap (Equiv.refl ι)) (Equiv.refl _) := by
      refine ⟨N.μ, N.hμ, N.Y, SystemArrow.refl _, SystemArrow.refl _, hrefl, hrefl,
        fun v => rfl, fun j => ?_⟩
      rcases j with k | i
      · have h : N.b (f.markMap (f.markMap.symm k)) = N.b k := by rw [Equiv.apply_symm_apply]
        exact congrArg (fun o : Occurrence K S (W.asSystem N.hμ N.Y) =>
          (⟨o.1, (SystemArrow.refl (W.asSystem N.hμ N.Y)).onVertex o.1 o.2⟩ :
            Occurrence K S (W.asSystem N.hμ N.Y))) h
      · rfl
    have H' := infra_79s_tiedFreeMixed_right_congr f.onX
      (q := asTuple M.incl M.incl_arrow (seqJoint M.b t))
      (qB := asTuple N.incl N.incl_arrow
        (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i))))
      (qB' := asTuple N.incl N.incl_arrow (seqJoint N.b (fun i => f.onY.mapOcc (t i))))
      (Equiv.refl _) (Equiv.sumCongr f.markMap (Equiv.refl ι)) H hS hidx hlt.le hlt.le
    exact (Equiv.refl_trans (Equiv.sumCongr f.markMap (Equiv.refl ι))) ▸ H'
  intro M₁ M₂ N₁ N₂ f₁ f₂ hMT hMeq hNT hNeq hlt ι t₁ t₂ hι _hne σ α _hασ _hαt
  have hM2 : M₂.μ ∈ T := hMeq ▸ hMT
  have hN2 : N₂.μ ∈ T := hNeq ▸ hNT
  have hlt2 : M₂.μ < N₂.μ := hMeq ▸ hNeq ▸ hlt
  exact ⟨side M₁ N₁ f₁ hMT hNT hlt t₁ hι, side M₂ N₂ f₂ hM2 hN2 hlt2 t₂ (hMeq ▸ hι)⟩

end
end AEC
end

/-! ### From infra_82_mark_positional_general -/
section
/-!
- result: Lemma 8.2 (The pair isomorphism test), reflection step, mark marginal
- source: source/openai-tex/build/sections/08-marked-increments.tex:24-26
- step: "Moreover, comparisons of bounded pair tuples are preserved and reflected when two pairs at
  one common small level are mapped to two pairs at a common larger eligible level." (3323)
- excerpt: Definition 8.1 (3303) "for every arrow X → X', including an arrow between eligible
  levels, p_{X'} is the free extension of p_X, after identifying the base by that arrow";
  Theorem 6.10 (2710) "There is a specified actual type p_B over B, called its free lift,
  extending p."
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The mark map of a marked arrow is positional up to type (any scheme, `M.μ ≤ N.μ`).**
General-`W` port of `infra_82_mark_positional_mixed`. The image of the source mark read through
`f.markMap` and the target mark read through the positional matching
`M.realEq ∘ arity_M ∘ arity_N⁻¹ ∘ N.realEq⁻¹` have one type over `N.X`: both are tied free lifts of
`tp(b/M.X)` along `f.onX` (the first by `infra_82_mark_tied_general`, the second by Definition 8.1
"p_{X'} is the free extension of p_X", 3303, `TiedAlongGeneral`), and the free lift is "a specified
actual type" (Theorem 6.10, 2710), `infra_610s_unique`.
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): the levels are those of an eligible
subclass `T` of `R` on which `infra_610s_unique` holds ("at a sufficiently closed level", 2710). -/
theorem infra_82_mark_positional_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ T → N.μ ∈ T → M.μ ≤ N.μ →
        SameGaloisType (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k)))
          (asTuple N.incl N.incl_arrow N.b) (Equiv.refl M.bIdx)
          ((M.realEq.trans ((P.arity M.hμ M.X).trans (P.arity N.hμ N.X).symm)).trans
            N.realEq.symm).symm := by
  classical
  obtain ⟨T, hT, U⟩ := infra_610s_unique W hpack R hR
  refine ⟨T, hT, fun M N f hMT hNT hle => ?_⟩
  have hinf : ℵ₀ ≤ M.μ := W.eligible_infinite M.μ M.hμ
  have hfinB : Finite M.bIdx := Finite.of_equiv _ (M.realEq.trans (P.arity M.hμ M.X)).symm
  have hfinA : Finite (P.assign M.hμ M.X).idx := Finite.of_equiv _ (P.arity M.hμ M.X).symm
  have hidxB : #M.bIdx < M.μ := (Cardinal.lt_aleph0_of_finite _).trans_le hinf
  have hidxA : #(P.assign M.hμ M.X).idx < M.μ := (Cardinal.lt_aleph0_of_finite _).trans_le hinf
  -- the carried mark is a tied free lift of `tp(b/M.X)` (`infra_82_mark_tied_general`)
  have L1 := infra_82_mark_tied_general P hTA hle M.incl M.incl_arrow N.incl N.incl_arrow f.onX
    f.onX_arrow f.onY f.onY_arrow f.comm M.b N.b f.markMap M.realEq M.realizes N.realEq N.realizes
    f.preserves_mark
  -- Definition 8.1: `p_{N.X}` is the tied free lift of `p_{M.X}`, moved to the two marks
  obtain ⟨-, hT2⟩ := hTA M.X N.X f.onX f.onX_arrow
  have hS := infra_82_sgt_uncommon_iso_general (SameGaloisType.symm N.realizes)
  have hR' := infra_79s_tiedFreeMixed_right_congr f.onX
    (qB' := asTuple N.incl N.incl_arrow N.b) _ _ hT2 hS hidxA
    (by rw [P.assign_level]; exact hle) (by exact hle)
  have hD : ∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem M.hμ M.X)), #β < M.μ →
      W.DiagramEq (X := (asTuple M.incl M.incl_arrow M.b).host) (Y := (P.assign M.hμ M.X).host)
        (typeJoint (p := asTuple M.incl M.incl_arrow M.b) Z)
        (fun s => typeJoint (p := P.assign M.hμ M.X) Z (Sum.map M.realEq id s)) := by
    intro β Z hβ
    have hs : #((P.assign M.hμ M.X).idx ⊕ β) < M.μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hinf hidxA hβ
    have D := infra_79s_diagramEq_of_sameGalois M.realizes Z hs
      (by rw [P.assign_level]; exact hs)
    refine infra_79s_dEq_transport D (Equiv.sumCongr M.realEq (Equiv.refl β)) ?_ ?_
    · rintro (k | x)
      · exact congrArg (fun x => typeJoint (p := asTuple M.incl M.incl_arrow M.b) Z (Sum.inl x))
          (M.realEq.symm_apply_apply k).symm
      · rfl
    · rintro (k | x) <;> rfl
  have L2 := infra_79s_tiedFreeMixed_left_congr f.onX
    (q' := asTuple M.incl M.incl_arrow M.b) (qB := asTuple N.incl N.incl_arrow N.b) _ M.realEq hR' hD
  have H := U M.μ N.μ hMT hNT M.hμ N.hμ hle f.onX f.onX_arrow
    (asTuple M.incl M.incl_arrow M.b) _ _ _ _ rfl hidxB rfl rfl L1 L2
  exact H

end
end AEC
end

/-! ### From infra_82_reflect_large_swap -/
section
/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:112-120
- step: Each list computes the free extension of its small type there.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Lemma 8.2 proof, reflection (aec.tex 3333): "Match that test upstairs over both approximation
lists. Each list computes the free extension of its small type there". The image joint
`(b, f t)` over the large base `N.X` is the free extension of `tp(b, t/M.X)` (Lemma 7.2, mixed form,
3329 "Their joint types with the marks lift freely by the mixed-level form of Lemma 7.2"), so the
pushed small approximation list `f Z₂` computes it (Lemma 7.2 "Moreover", 2827-2830 "Moreover this
type is isolated relative to u, using the same isolating fragment as q. The second assertion also
holds when A is at a smaller eligible level than B"). Consequently two bounded lists `L`, `L'` of
`N.X` with one diagram over `f Z₂` have one diagram together with the image joint: underlying
homogeneity (Definition 5.2(3)) gives an automorphism of `N.X` fixing `f Z₂` and taking `L` to `L'`;
it preserves the prescribed type of the mark (Definition 8.1, 3303 "The assignment commutes with
isomorphisms") and the diagram over `f Z₂`, hence the whole joint type.
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): new stub isolating the "each list computes"
sentence of 3333 for the second approximation list; the classes are the closure refinements of
Lemma 7.2 (2816 "at sufficiently closed eligible levels") and Theorem 6.6 amalgamation (2643). -/
theorem infra_82_reflect_large_swap {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W) (hpack : IsWorkingPackage W)
    (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ T → N.μ ∈ T → M.μ < N.μ →
        ∀ {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
        ∀ {γ₂ : Type u} (Z₂ : γ₂ → Occurrence K S (W.asSystem M.hμ M.X)),
          IsIsolatingFragment (asTuple M.incl M.incl_arrow (seqJoint M.b t))
            (Equiv.refl (M.bIdx ⊕ ι)) Z₂ →
        ∀ {γ : Type u} (L L' : γ → Occurrence K S (W.asSystem N.hμ N.X)), #γ < M.μ →
          W.DiagramEq (X := N.X) (Y := N.X)
            (Sum.elim (fun j => f.onX.mapOcc (Z₂ j)) L)
            (Sum.elim (fun j => f.onX.mapOcc (Z₂ j)) L') →
          W.DiagramEq (X := N.Y) (Y := N.Y)
            (typeJoint (p := asTuple N.incl N.incl_arrow
              (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i)))) L)
            (typeJoint (p := asTuple N.incl N.incl_arrow
              (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i)))) L') := by
  classical
  obtain ⟨T1, hT1, hIso⟩ := infra_72s_mixed_isolated W hpack R hR
  have hT1W : EligibleSubclass W.eligible T1 := EligibleSubclass.trans hT1 hR
  obtain ⟨T, hT, Ham⟩ := infra_79s_amalgam_subclass W hpack T1 hT1W
  refine ⟨T, EligibleSubclass.trans hT hT1, ?_⟩
  intro M N f hMT hNT hlt ι t hι γ₂ Z₂ hZ₂ γ L L' hγ hD
  have hM1 : M.μ ∈ T1 := hT.1 hMT
  have hN1 : N.μ ∈ T1 := hT.1 hNT
  have hinfM : ℵ₀ ≤ M.μ := W.eligible_infinite M.μ M.hμ
  have hinfN : ℵ₀ ≤ N.μ := W.eligible_infinite N.μ N.hμ
  have hfin : Finite M.bIdx := Finite.of_equiv _ (M.realEq.trans (P.arity M.hμ M.X)).symm
  have hb : #M.bIdx < M.μ := (Cardinal.lt_aleph0_of_finite _).trans_le hinfM
  have hidx : #(M.bIdx ⊕ ι) < M.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinfM hb hι
  have hγ₂ : #γ₂ < M.μ := hZ₂.1
  have hsumN : #(γ₂ ⊕ γ) < N.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinfN (hγ₂.trans hlt) (hγ.trans hlt)
  have hjoint : #((M.bIdx ⊕ ι) ⊕ γ) < N.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinfN (hidx.trans hlt) (hγ.trans hlt)
  -- the image joint type is computed by the pushed list (Lemma 7.2 "Moreover", mixed levels)
  have hMark := infra_82_mark_tied_general P hTA hlt.le M.incl M.incl_arrow N.incl
    N.incl_arrow f.onX f.onX_arrow f.onY f.onY_arrow f.comm M.b N.b f.markMap M.realEq
    M.realizes N.realEq N.realizes f.preserves_mark
  let Q := asTuple N.incl N.incl_arrow
    (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i)))
  have H := hIso M.X N.X f.onX f.onX_arrow
    (asTuple M.incl M.incl_arrow (seqJoint M.b t)) Q
    (Equiv.refl _) (Equiv.refl _) Z₂ hlt.le hM1 hN1 hidx rfl rfl hZ₂
    (infra_82_joint_ext f t) hMark
  -- underlying homogeneity: an automorphism of `N.X` fixing `f Z₂` and taking `L` to `L'`
  obtain ⟨θ, hθ, hθmap⟩ := (W.diagram_iso N.X N.X _ _ hsumN).mp hD
  have hθp : W.permitted (X := N.X) (Y := N.X) θ := W.structural_iso N.X N.X θ hθ
  have hθb := W.isStructIso_bijective N.X N.X θ hθ
  have hfix : ∀ j, θ.mapOcc (f.onX.mapOcc (Z₂ j)) = f.onX.mapOcc (Z₂ j) := fun j =>
    (hθmap (Sum.inl j)).symm
  have hmove : ∀ j, θ.mapOcc (L j) = L' j := fun j => (hθmap (Sum.inr j)).symm
  -- the automorphism preserves the prescribed type of the mark (Definition 8.1)
  have I := infra_82_mark_type_iso_general hpack P hiso N N rfl (Ham N.μ hNT N.hμ) θ hθp hθb
  have hE1 : (N.realEq.trans (((P.arity N.hμ N.X).trans (P.arity N.hμ N.X).symm).trans
      N.realEq.symm)) = Equiv.refl _ := by
    ext k; simp
  rw [hE1] at I
  have hmarg : SameGaloisType (Q.marginal ((Equiv.refl _).symm.trans (Equiv.refl _)))
      ((Q.restrict θ hθp).marginal ((Equiv.refl _).symm.trans (Equiv.refl _)))
      (Equiv.refl _) (Equiv.refl _) := by
    obtain ⟨ρ, hρ, top, g1, g2, h1, h2, hc, hv⟩ := I
    exact ⟨ρ, hρ, top, g1, g2, h1, h2, hc, fun k => hv (f.markMap k)⟩
  -- and the diagram over `f Z₂`
  have hdiag : W.DiagramEq (X := Q.host) (Y := (Q.restrict θ hθp).host)
      (alignJoint ((Equiv.refl _).symm.trans (Equiv.refl _))
        (typeJoint (p := Q) (General.pushParams f.onX Z₂)))
      (alignJoint ((Equiv.refl _).symm.trans (Equiv.refl _))
        (typeJoint (p := Q.restrict θ hθp) (General.pushParams f.onX Z₂))) := by
    refine infra_72s_dEq_congr (W.diagram_refl N.Y _) (fun _ => rfl) ?_
    rintro (k | j)
    · rfl
    · exact (congrArg (fun o => N.incl.mapOcc o) (hfix j)).symm
  have Hs := H.2 (Q.restrict θ hθp) ((Equiv.refl _).symm.trans (Equiv.refl _)) rfl hmarg hdiag
  have D := infra_79s_diagramEq_of_sameGalois Hs L hjoint hjoint
  refine infra_72s_dEq_congr D ?_ ?_
  · rintro (k | j) <;> rfl
  · rintro (k | j)
    · rfl
    · exact congrArg (fun o => N.incl.mapOcc o) (hmove j)

end
end AEC
end

/-! ### From infra_82_mixed_preserve_lift_mark -/
section
/-!
An empty extra list does not change the mark. Tied freeness of the mark along a
mixed-level arrow is tied freeness of its joint with that empty list: the joint is the
mark reindexed along `bIdx ⊕ ι ≃ bIdx`, and the mark matching is `markMap`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_82_mixed_mark -/
section
/-!
Tied freeness of a mark along a mixed-level marked arrow.
An empty mark is the diagram of the parameters. A nonempty mark is a separate tip.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_82_mixed_preserve_lift_rest -/
section
/-!
Tied freeness of a joint that has either a nonempty mark or a nonempty extra list,
along mixed-level marked arrows. An empty list is the mark. A nonempty list is a
separate tip.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): returns an eligible subclass `T` of `R`
instead of a threshold, so that Lemma 7.2's closure refinement (mixed form, via
`infra_82_mixed_preserve_lift_list`) can be absorbed; see HOLES-NOTES. -/
theorem infra_82_mixed_preserve_lift_rest {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ →
        M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          (Nonempty ι ∨ Nonempty M₁.bIdx) →
          ∀ (σ : M₁.bIdx ≃ M₂.bIdx) (α : MarkedArrow K S W P M₁ M₂),
            α.markMap = σ → (∀ i, α.onY.mapOcc (t₁ i) = t₂ i) →
            AEC.General.IsTiedFreeMixed f₁.onX
              (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
              (asTuple N₁.incl N₁.incl_arrow
                (seqJoint N₁.b (fun i => f₁.onY.mapOcc (t₁ i))))
              (Equiv.sumCongr f₁.markMap (Equiv.refl ι)) ∧
            AEC.General.IsTiedFreeMixed f₂.onX
              (asTuple M₂.incl M₂.incl_arrow (seqJoint M₂.b t₂))
              (asTuple N₂.incl N₂.incl_arrow
                (seqJoint N₂.b (fun i => f₂.onY.mapOcc (t₂ i))))
              (Equiv.sumCongr f₂.markMap (Equiv.refl ι)) := by
  have infra_82_orbit_same_level_joint_empty {K : AbstractElementaryClass.{u}}
      {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
      (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso)
      (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R) :
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ R →
        AEC.General.IsTiedFreeMixed f.onX
          (asTuple M.incl M.incl_arrow M.b)
          (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k)))
          (Equiv.refl M.bIdx) →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          IsEmpty ι →
          AEC.General.IsTiedFreeMixed f.onX
            (asTuple M.incl M.incl_arrow (seqJoint M.b t₁))
            (asTuple N.incl N.incl_arrow
              (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i))))
            (Equiv.refl (M.bIdx ⊕ ι)) := by
    classical
    intro M N f _hMR hMark ι t₁ _hι hE
    haveI : IsEmpty ι := hE
    let q := asTuple M.incl M.incl_arrow M.b
    let qB := asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k))
    let qj := asTuple M.incl M.incl_arrow (seqJoint M.b t₁)
    let qjB := asTuple N.incl N.incl_arrow
      (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t₁ i)))
    intro seq β Z Z0 hlong hβτ hβ hmove
    let φ : (M.bIdx ⊕ ι) ⊕ β ≃ M.bIdx ⊕ β := jointEmptyAssoc
    let familyMark : seq.κIndex → M.bIdx → Occurrence K S (W.asSystem M.hμ M.X) :=
      fun i k => seq.family i (Sum.inl k)
    have hcard : #(seq.κIndex × M.bIdx) < M.μ := by
      rw [← Cardinal.mk_congr (Equiv.prodCongr (Equiv.refl seq.κIndex) (Equiv.sumEmpty M.bIdx ι))]
      exact seq.concat_bounded
    have hTJ : ∀ (U : β → Occurrence K S (W.asSystem M.hμ M.X)) (t),
        typeJoint (p := qj) U t = typeJoint (p := q) U (φ t) := by
      intro U t
      cases t with
      | inl x =>
        cases x with
        | inl _ => rfl
        | inr i => exact IsEmpty.elim hE i
      | inr _ => rfl
    have hSJeq : ∀ (v : (M.bIdx ⊕ ι) → Occurrence K S (W.asSystem M.hμ M.X))
        (U : β → Occurrence K S (W.asSystem M.hμ M.X)) (t),
        seqJoint v U t = seqJoint (fun k => v (Sum.inl k)) U (φ t) := by
      intro v U t
      cases t with
      | inl x =>
        cases x with
        | inl _ => rfl
        | inr i => exact IsEmpty.elim hE i
      | inr _ => rfl
    let seqM : ApproximationSequence q :=
      { τ := seq.τ
        κIndex := seq.κIndex
        family := familyMark
        concat_bounded := hcard
        few_exceptions := by
          intro γ U hγ
          let φγ : (M.bIdx ⊕ ι) ⊕ γ ≃ M.bIdx ⊕ γ := jointEmptyAssoc
          have hbad : ∀ i,
              (¬ W.DiagramEq (X := q.host) (Y := M.X)
                (typeJoint (p := q) U) (seqJoint (familyMark i) U)) ↔
              (¬ W.DiagramEq (X := qj.host) (Y := M.X)
                (typeJoint (p := qj) U) (seqJoint (seq.family i) U)) := by
            intro i
            have hL : typeJoint (p := qj) U = fun t => typeJoint (p := q) U (φγ t) := by
              funext t
              cases t with
              | inl x =>
                cases x with
                | inl _ => rfl
                | inr j => exact IsEmpty.elim hE j
              | inr _ => rfl
            have hR : seqJoint (seq.family i) U =
                fun t => seqJoint (familyMark i) U (φγ t) := by
              funext t
              cases t with
              | inl x =>
                cases x with
                | inl _ => rfl
                | inr j => exact IsEmpty.elim hE j
              | inr _ => rfl
            have hre := W.diagram_reindex q.host M.X φγ.symm
              (typeJoint (p := q) U) (seqJoint (familyMark i) U)
            simp only [Equiv.symm_symm] at hre
            rw [← hL, ← hR] at hre
            exact not_congr hre
          have hset := congrArg (fun r : seq.κIndex → Prop => {i // r i})
            (funext fun i => propext (hbad i))
          exact hset.symm ▸ seq.few_exceptions U hγ }
    have hmoveM : AEC.General.infra_78_isMoveMixed f.onX seqM Z Z0 := by
      intro i
      have hL : seqJoint (seq.family i) Z0 = fun t => seqJoint (familyMark i) Z0 (φ t) :=
        funext fun t => hSJeq (seq.family i) Z0 t
      have hR : seqJoint
          (fun j => ⟨(seq.family i j).1, f.onX.onVertex (seq.family i j).1 (seq.family i j).2⟩) Z =
          fun t => seqJoint
            (fun k => ⟨(familyMark i k).1, f.onX.onVertex (familyMark i k).1 (familyMark i k).2⟩)
            Z (φ t) := by
        funext t
        cases t with
        | inl x =>
          cases x with
          | inl _ => rfl
          | inr j => exact IsEmpty.elim hE j
        | inr _ => rfl
      have hD := W.diagram_reindex M.X N.X φ.symm
        (seqJoint (familyMark i) Z0)
        (seqJoint (fun k =>
          ⟨(familyMark i k).1, f.onX.onVertex (familyMark i k).1 (familyMark i k).2⟩) Z)
      simp only [Equiv.symm_symm] at hD
      rw [← hL, ← hR] at hD
      exact hD.mpr (hmove i)
    have hM := hMark seqM Z Z0 hlong hβτ hβ hmoveM
    have hLJ : typeJoint (p := qj) Z0 = fun t => typeJoint (p := q) Z0 (φ t) :=
      funext fun t => hTJ Z0 t
    have hRJ : AEC.infra_612_anchored (Equiv.refl (M.bIdx ⊕ ι)) qjB.incl qjB.val Z =
        fun t => AEC.infra_612_anchored (Equiv.refl M.bIdx) qB.incl qB.val Z (φ t) := by
      funext t
      cases t with
      | inl x =>
        cases x with
        | inl _ => rfl
        | inr j => exact IsEmpty.elim hE j
      | inr _ => rfl
    have hD := W.diagram_reindex q.host qB.host φ.symm
      (typeJoint (p := q) Z0)
      (AEC.infra_612_anchored (Equiv.refl M.bIdx) qB.incl qB.val Z)
    simp only [Equiv.symm_symm] at hD
    rw [← hLJ, ← hRJ] at hD
    exact hD.mp hM
  have infra_82_orbit_same_level_mark_empty {K : AbstractElementaryClass.{u}}
      {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
      (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso)
      (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R) :
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ R → M.μ ≤ N.μ → IsEmpty M.bIdx →
        AEC.General.IsTiedFreeMixed f.onX
          (asTuple M.incl M.incl_arrow M.b)
          (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k)))
          (Equiv.refl M.bIdx) := by
    classical
    intro M N f _hMR hle hE
    have hE' : IsEmpty M.bIdx := hE
    intro seq ι Z Z0 hlong hιτ hιν hmove
    have hne : Nonempty seq.κIndex := by
      refine Cardinal.mk_ne_zero_iff.mp ?_
      exact ne_of_gt (lt_of_le_of_lt zero_le hlong)
    obtain ⟨i0⟩ := hne
    have hcard : #(M.bIdx ⊕ ι) < M.μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
        Cardinal.mk_eq_zero_iff.mpr ⟨fun a => hE'.elim a⟩, zero_add]
      exact hιν
    have hcardN : #(M.bIdx ⊕ ι) < N.μ := lt_of_lt_of_le hcard hle
    let L0 : M.bIdx ⊕ ι → Occurrence K S (W.asSystem M.hμ M.X) :=
      seqJoint (seq.family i0) Z0
    let R0 : M.bIdx ⊕ ι → Occurrence K S (W.asSystem N.hμ N.X) :=
      seqJoint (fun j =>
        ⟨(seq.family i0 j).1, f.onX.onVertex (seq.family i0 j).1 (seq.family i0 j).2⟩) Z
    let q := asTuple M.incl M.incl_arrow M.b
    let qB := asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k))
    have himgL : (fun s => (⟨(L0 s).1, M.incl.onVertex (L0 s).1 (L0 s).2⟩ :
        Occurrence K S (W.asSystem M.hμ M.Y))) = typeJoint (p := q) Z0 := by
      funext s
      cases s with
      | inl i => exact IsEmpty.elim hE' i
      | inr j => rfl
    have himgR : (fun s => (⟨(R0 s).1, N.incl.onVertex (R0 s).1 (R0 s).2⟩ :
        Occurrence K S (W.asSystem N.hμ N.Y))) =
        AEC.infra_612_anchored (Equiv.refl M.bIdx) N.incl qB.val Z := by
      funext s
      cases s with
      | inl i => exact IsEmpty.elim hE' i
      | inr j => rfl
    have d1 := W.diagram_preserved M.X M.Y M.incl M.incl_arrow L0 hcard hcard
    have d3 := W.diagram_preserved N.X N.Y N.incl N.incl_arrow R0 hcardN hcardN
    have d2 := hmove i0
    have d12 := W.diagram_trans M.Y M.X N.X _ L0 R0 (W.diagram_symm M.X M.Y L0 _ d1) d2
    have d123 := W.diagram_trans M.Y N.X N.Y _ R0 _ d12 d3
    rw [himgL, himgR] at d123
    exact d123
  have infra_82_mixed_preserve_lift_mark {K : AbstractElementaryClass.{u}}
      {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
      (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)
      (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ R →
        AEC.General.IsTiedFreeMixed f.onX
          (asTuple M.incl M.incl_arrow M.b)
          (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k)))
          (Equiv.refl M.bIdx) →
        ∀ {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y)),
          #ι < M.μ → IsEmpty ι →
          AEC.General.IsTiedFreeMixed f.onX
            (asTuple M.incl M.incl_arrow (seqJoint M.b t))
            (asTuple N.incl N.incl_arrow
              (seqJoint N.b (fun i => f.onY.mapOcc (t i))))
            (Equiv.sumCongr f.markMap (Equiv.refl ι)) := by
    intro M N f hMR hMark ι t hι hE
    have hJ := infra_82_orbit_same_level_joint_empty W P hpack harr hiso R hR
      M N f hMR hMark t hι hE
    intro seq β Z Z0 hlong hβτ hβ hmove
    have h := hJ seq Z Z0 hlong hβτ hβ hmove
    have hAnch :
        AEC.infra_612_anchored (Equiv.refl (M.bIdx ⊕ ι))
          (asTuple N.incl N.incl_arrow
            (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i)))).incl
          (asTuple N.incl N.incl_arrow
            (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i)))).val Z =
        AEC.infra_612_anchored (Equiv.sumCongr f.markMap (Equiv.refl ι))
          (asTuple N.incl N.incl_arrow
            (seqJoint N.b (fun i => f.onY.mapOcc (t i)))).incl
          (asTuple N.incl N.incl_arrow
            (seqJoint N.b (fun i => f.onY.mapOcc (t i)))).val Z := by
      funext s
      cases s with
      | inl x =>
        cases x with
        | inl k => rfl
        | inr i => exact IsEmpty.elim hE i
      | inr _ => rfl
    exact hAnch ▸ h
  have infra_82_mixed_mark {K : AbstractElementaryClass.{u}}
      {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
      (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
      (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
      ∃ θ : Cardinal.{u},
        ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
          M.μ ∈ R → θ ≤ M.μ → N.μ ∈ R → M.μ < N.μ →
          AEC.General.IsTiedFreeMixed f.onX
            (asTuple M.incl M.incl_arrow M.b)
            (asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap k)))
            (Equiv.refl M.bIdx) := by
    obtain ⟨θ, hpos⟩ :=
      infra_82_mixed_mark_pos W P hpack harr hiso hTA R hR
    refine ⟨θ, ?_⟩
    intro M N f hMR _hθ hNR hlt
    by_cases hE : IsEmpty M.bIdx
    · exact infra_82_orbit_same_level_mark_empty W P hpack harr hiso R hR M N f hMR
        (le_of_lt hlt) hE
    · exact hpos M N f hMR _hθ hNR hlt (not_isEmpty_iff.mp hE)
  obtain ⟨θMark, hMark⟩ := infra_82_mixed_mark W P hpack harr hiso hTA R hR
  obtain ⟨TL, hEL, hList⟩ :=
    infra_82_mixed_preserve_lift_list W P hpack harr hiso hTA R hR
  refine ⟨eligibleTail TL θMark, EligibleSubclass.tail hEL θMark, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hMT hMeq hNT hNeq hlt ι t₁ t₂ hι hpos σ α hασ hαt
  have hMR : M₁.μ ∈ R := hEL.1 hMT.1
  have hNR : N₁.μ ∈ R := hEL.1 hNT.1
  have hθ : θMark ≤ M₁.μ := hMT.2
  by_cases hιE : IsEmpty ι
  · have hB : Nonempty M₁.bIdx := by
      cases hpos with
      | inl hιN => exact hιN.elim fun a => hιE.elim a
      | inr hB => exact hB
    have hFree1 := hMark M₁ N₁ f₁ hMR hθ hNR hlt
    have hM2 : M₂.μ ∈ R := hMeq ▸ hMR
    have hN2 : N₂.μ ∈ R := hNeq ▸ hNR
    have hlt2 : M₂.μ < N₂.μ := hMeq ▸ hNeq ▸ hlt
    have hθ2 : θMark ≤ M₂.μ := hMeq ▸ hθ
    have hFree2 := hMark M₂ N₂ f₂ hM2 hθ2 hN2 hlt2
    exact ⟨
      infra_82_mixed_preserve_lift_mark W P hpack harr hiso R hR M₁ N₁ f₁ hMR hFree1
        t₁ hι hιE,
      infra_82_mixed_preserve_lift_mark W P hpack harr hiso R hR M₂ N₂ f₂ hM2 hFree2
        t₂ (hMeq ▸ hι) ⟨fun a => hιE.elim a⟩⟩
  · exact hList M₁ M₂ N₁ N₂ f₁ f₂ hMT.1 hMeq hNT.1 hNeq hlt t₁ t₂ hι (not_isEmpty_iff.mp hιE)
      σ α hασ hαt

end
end AEC
end

/-! ### From infra_82_mixed_preserve_lift -/
section
/-!
# Hole tip `infra_82_mixed_preserve_lift`

English (Lemma 8.2 proof): "Their joint types with the marks lift freely by the
mixed-level form of Lemma 7.2."

An empty mark joint with an empty list is the diagram of the parameters. Any
nonempty mark or nonempty list is a separate tip.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): returns an eligible subclass `T` of `R`
instead of a threshold, so that Lemma 7.2's closure refinement (mixed form, via
`infra_82_mixed_preserve_lift_list`) can be absorbed; see HOLES-NOTES. -/
theorem infra_82_mixed_preserve_lift {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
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
              (Equiv.sumCongr f₁.markMap (Equiv.refl ι)) ∧
            AEC.General.IsTiedFreeMixed f₂.onX
              (asTuple M₂.incl M₂.incl_arrow (seqJoint M₂.b t₂))
              (asTuple N₂.incl N₂.incl_arrow
                (seqJoint N₂.b (fun i => f₂.onY.mapOcc (t₂ i))))
              (Equiv.sumCongr f₂.markMap (Equiv.refl ι)) := by
  have infra_82_mixed_preserve_lift_empty {K : AbstractElementaryClass.{u}}
      {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
      (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD) (_hiso : P.CommutesWithIso)
      (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R) :
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ R → N.μ ∈ R → M.μ ≤ N.μ →
        ∀ {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y)),
          IsEmpty M.bIdx → IsEmpty ι →
          AEC.General.IsTiedFreeMixed f.onX
            (asTuple M.incl M.incl_arrow (seqJoint M.b t))
            (asTuple N.incl N.incl_arrow
              (seqJoint N.b (fun i => f.onY.mapOcc (t i))))
            (Equiv.sumCongr f.markMap (Equiv.refl ι)) := by
    classical
    intro M N f _hMR _hNR hle ι t hB hι
    haveI : IsEmpty (M.bIdx ⊕ ι) := ⟨fun s =>
      match s with
      | Sum.inl a => hB.elim a
      | Sum.inr a => hι.elim a⟩
    intro seq β Z Z0 hlong _hβτ hβ hmove
    have hne : Nonempty seq.κIndex := by
      refine Cardinal.mk_ne_zero_iff.mp ?_
      exact ne_of_gt (lt_of_le_of_lt zero_le hlong)
    obtain ⟨i0⟩ := hne
    have hcard : #((M.bIdx ⊕ ι) ⊕ β) < M.μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
        Cardinal.mk_eq_zero_iff.mpr ⟨fun a => IsEmpty.elim ‹_› a⟩, zero_add]
      exact hβ
    have hcardN : #((M.bIdx ⊕ ι) ⊕ β) < N.μ := lt_of_lt_of_le hcard hle
    let q := asTuple M.incl M.incl_arrow (seqJoint M.b t)
    let qB := asTuple N.incl N.incl_arrow (seqJoint N.b (fun i => f.onY.mapOcc (t i)))
    let L0 : (M.bIdx ⊕ ι) ⊕ β → Occurrence K S (W.asSystem M.hμ M.X) :=
      seqJoint (seq.family i0) Z0
    let R0 : (M.bIdx ⊕ ι) ⊕ β → Occurrence K S (W.asSystem N.hμ N.X) :=
      seqJoint (fun j =>
        ⟨(seq.family i0 j).1, f.onX.onVertex (seq.family i0 j).1 (seq.family i0 j).2⟩) Z
    have himgL : (fun s => (⟨(L0 s).1, M.incl.onVertex (L0 s).1 (L0 s).2⟩ :
        Occurrence K S (W.asSystem M.hμ M.Y))) = typeJoint (p := q) Z0 := by
      funext s
      cases s with
      | inl i => exact IsEmpty.elim ‹IsEmpty (M.bIdx ⊕ ι)› i
      | inr _ => rfl
    have himgR : (fun s => (⟨(R0 s).1, N.incl.onVertex (R0 s).1 (R0 s).2⟩ :
        Occurrence K S (W.asSystem N.hμ N.Y))) =
        AEC.infra_612_anchored (Equiv.sumCongr f.markMap (Equiv.refl ι))
          N.incl qB.val Z := by
      funext s
      cases s with
      | inl i => exact IsEmpty.elim ‹IsEmpty (M.bIdx ⊕ ι)› i
      | inr _ => rfl
    have d1 := W.diagram_preserved M.X M.Y M.incl M.incl_arrow L0 hcard hcard
    have d3 := W.diagram_preserved N.X N.Y N.incl N.incl_arrow R0 hcardN hcardN
    have d2 := hmove i0
    have d12 := W.diagram_trans M.Y M.X N.X _ L0 R0 (W.diagram_symm M.X M.Y L0 _ d1) d2
    have d123 := W.diagram_trans M.Y N.X N.Y _ R0 _ d12 d3
    rw [himgL, himgR] at d123
    exact d123
  obtain ⟨T, hE, hrest⟩ :=
    infra_82_mixed_preserve_lift_rest W P hpack harr hiso hTA R hR
  refine ⟨T, hE, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hMT hMeq hNT hNeq hlt ι t₁ t₂ hι σ α hασ hαt
  have hMR : M₁.μ ∈ R := hE.1 hMT
  have hNR : N₁.μ ∈ R := hE.1 hNT
  by_cases hιE : IsEmpty ι
  · by_cases hB : IsEmpty M₁.bIdx
    · have hle : M₁.μ ≤ N₁.μ := le_of_lt hlt
      have hM2 : M₂.μ ≤ N₂.μ := hMeq ▸ hNeq ▸ hle
      have hB2 : IsEmpty M₂.bIdx := ⟨fun a => hB.elim (σ.symm a)⟩
      exact ⟨
        infra_82_mixed_preserve_lift_empty W P hpack harr hiso R hR
          M₁ N₁ f₁ hMR hNR hle t₁ hB hιE,
        infra_82_mixed_preserve_lift_empty W P hpack harr hiso R hR
          M₂ N₂ f₂ (hMeq ▸ hMR) (hNeq ▸ hNR) hM2 t₂ hB2 (hιE)⟩
    · exact hrest M₁ M₂ N₁ N₂ f₁ f₂ hMT hMeq hNT hNeq hlt t₁ t₂ hι
        (Or.inr (not_isEmpty_iff.mp hB)) σ α hασ hαt
  · exact hrest M₁ M₂ N₁ N₂ f₁ f₂ hMT hMeq hNT hNeq hlt t₁ t₂ hι
      (Or.inl (not_isEmpty_iff.mp hιE)) σ α hασ hαt

end
end AEC
end
