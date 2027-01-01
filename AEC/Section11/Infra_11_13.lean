module

public import AEC.Section11.Claim1113
public import AEC.Section10.Results
public import AEC.Section11.Lemma115Union
public import AEC.Section7.AllDominated
public import AEC.Section5.NamedWorkingScheme
public import AEC.Section7.Infra_79s_s0_a
public import AEC.Section11.JointFreshness
public import AEC.Section7.GeneralTheorem79Scheme
public import AEC.Section11.Infra_11_11_b

@[expose] public section
/-! ### From infra_11_13_dom_onto -/
section
/-!
- result: Claim 11.13 (Primeness over bounded complementary pieces), first clause
- step: the embedded all-dominated object is all of `U`.
- excerpt: aec.tex 4546 "Its image V contains in each vertex the old P-set and all the
  complementary coordinates with labels below that vertex. Relative closedness and the span
  identity imply P(V_t) = P(U_t) for every t. The no-proper-pair conclusion then gives V_t = U_t
  for every vertex. Thus V = U".
- reading: the threshold is Corollary 10.10's (4316 "All model sizes exceed the threshold of
  Corollary 10.10. Thus a strong inclusion of pointed models with equal P-sets is equality").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem castCarrier_self_dom {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L} {a : Finset (Fin n)} (h : a = a) (x : (Y.vertex a).carrier) :
    castCarrier h x = x := rfl

theorem castCarrier_trans_dom {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L} {r s t : Finset (Fin n)} (e1 : r = s) (e2 : s = t)
    (w : (Y.vertex r).carrier) :
    castCarrier e2 (castCarrier e1 w) = castCarrier (e1.trans e2) w := by
  subst e1; subst e2; rfl

theorem castCarrier_map_dom {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {X Y : GeometricSystem K n L}
    (φ : ∀ t, Language.Embedding K.τ (X.vertex t).carrier (Y.vertex t).carrier)
    {a b : Finset (Fin n)} (h : a = b) (z : (X.vertex a).carrier) :
    castCarrier h (φ a z) = φ b (castCarrier h z) := by
  subst h; rfl


end
end AEC
end

/-! ### From infra_11_13_dom_transport -/
section
/-!
- result: Claim 11.13 (Primeness over bounded complementary pieces), first clause
- step: all-domination passes along an onto arrow over `X` matching the tuples.
- excerpt: aec.tex 4546 "Thus V = U, proving the domination assertion."
- reading: Definition 7.4 is a condition on the types `tp(b, c/X)` of bounded tuples; an arrow
  `Z → U` over `X`, onto at every vertex and carrying `c` to `b`, is an isomorphism of hosts
  (its inverse is permitted by coherence), so every bounded tuple of `U` is the image of one of
  `Z` with the same type and the same isolating parameters.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A permitted arrow of hosts over the base, carrying the coordinates of `t0` to those of `t1`,
lets `t0` inherit every Galois-type identification of `t1`. -/
theorem infra_11_13_sgt_host_pre {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ}
    {t0 t1 t2 : TupleOver K S W hμ X} {idx : Type u} {e0 : t0.idx ≃ idx} {e1 : t1.idx ≃ idx}
    {e2 : t2.idx ≃ idx}
    (h : SystemArrow K S (W.asSystem t0.hν t0.host) (W.asSystem t1.hν t1.host))
    (hh : W.permitted (X := t0.host) (Y := t1.host) h)
    (hinc : ∀ v, (h.onVertex v).comp (t0.incl.onVertex v) = t1.incl.onVertex v)
    (hval : ∀ i, h.mapOcc (t0.val (e0.symm i)) = t1.val (e1.symm i))
    (H : SameGaloisType t1 t2 e1 e2) : SameGaloisType t0 t2 e0 e2 := by
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩ := H
  refine ⟨ρ, hρ, top, SystemArrow.comp h f1, f2, W.comp h f1 hh hf1, hf2, fun v => ?_,
    fun i => ?_⟩
  · rw [← hc v, ← hinc v]
    rfl
  · have := hv i
    rw [← hval i] at this
    exact this


end
end AEC
end

/-! ### From infra_11_13_enum_fresh -/
section
/-!
- result: Claim 11.13 (Primeness over bounded complementary pieces)
- step: a list enumerating the complementary pieces of `X → U` is jointly fresh over `X`.
- excerpt: aec.tex 4546 "The list b is product-independent by Claim 11.11"; 4458 "is jointly fresh
  over X if it is a sublist of the complementary pieces".
-/


namespace AEC
section

universe u v

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_13_enum_fresh {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (f : GeometricArrow K X Y)
    {ι : Type v} (label : ι → Finset (Fin n)) (active : ∀ i, label i ∈ L)
    (val : ∀ i, (Y.vertex (label i)).carrier)
    (h : EnumeratesComplements f label active val) :
    JointlyFreshIndexed f label active val := by
  obtain ⟨⟨extra, h1, h2, h3, -⟩, hinj⟩ := h
  exact ⟨⟨extra, h1, h2, h3⟩, hinj⟩

end
end AEC
end

/-! ### From infra_11_13_dom_hull_embed -/
section
/-!
- result: Claim 11.13 (Primeness over bounded complementary pieces), first clause
- step: an all-dominated object over `X + b` embeds into `U` over these data.
- excerpt: aec.tex 4546 "The list b is product-independent by Claim 11.11. Take an all-dominated
  object over X + b and embed it into U over these data."
- reading: Claim 11.11's bounded clause gives the all-dominated hull of the jointly fresh list
  `b`; the embedding is Theorem 7.9's primeness ("An all-dominated realization embeds over X, b
  into any actual ambient containing a realization of that type") at its levels.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_11_13_embed -/
section
/-!
- result: Claim 11.13 (Primeness over bounded complementary pieces), second clause
- step: `U` embeds over `X` into any extension realizing a prescribed matching of `b`.
- excerpt: aec.tex 4548 "A prescribed matching of b into another extension gives the same whole
  type over X, by Claim 11.11. Primeness of the all-dominated object therefore gives the desired
  arrow fixing X and realizing that matching."
- reading: the whole type is Claim 11.11's bounded clause (both lists jointly fresh with the same
  labels); primeness is Theorem 7.9's embedding of an all-dominated realization, applied to `U`,
  all-dominated by the first clause.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_11_13_dominated -/
section
/-!
- result: Claim 11.13 (Primeness over bounded complementary pieces), first clause
- step: `U` is all-dominated over `X + b`.
- excerpt: aec.tex 4546 "The list b is product-independent by Claim 11.11. Take an all-dominated
  object over X + b and embed it into U over these data. Its image V contains in each vertex the
  old P-set and all the complementary coordinates with labels below that vertex. Relative
  closedness and the span identity imply P(V_t) = P(U_t) for every t. The no-proper-pair
  conclusion then gives V_t = U_t for every vertex. Thus V = U, proving the domination assertion."
- assembly: `infra_11_13_dom_hull_embed` (hull and embedding), `infra_11_13_dom_onto` (V = U),
  `infra_11_13_dom_transport` (all-domination carried to `U`).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_11_13_remaining -/
section
/-!
# Claim 11.13

Both clauses on one eligible subclass of the scheme's levels: Claim 11.11's levels, refined by
Theorem 7.9's (the claims of Theorem 11.9's proof are proved in order on the refined levels,
aec.tex 4482 "Refine the levels using Proposition 11.7 ... The rest of the proof is given in four
claims").
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_13_assemble`. -/
theorem infra_11_13_remaining (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass W.eligible T ∧ ∃ hT : Tail W.eligible T,
      ComplementsAllDominated K S W Gd T hT ∧ ComplementsEmbed K S W Gd T hT := by
  have infra_11_13_dom_onto (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
      (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
      {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
      (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) :
      ∃ θ : Cardinal.{u}, ∀ μ (hμ : μ ∈ W.eligible), θ ≤ μ →
        ∀ (X U Z : W.Object μ hμ)
          (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
          (hsf : W.permitted (X := X) (Y := U) sf)
          (f : GeometricArrow K (Gd.G X) (Gd.G U)),
          f.IsPointed (Gd.P X) (Gd.P U) → SchemeFacesAgree f sf (Gd.F X) (Gd.F U) →
          ∀ {ι : Type u} (label : ι → Finset (Fin n)) (active : ∀ i, label i ∈ L)
            (b : ∀ i, ((Gd.G U).vertex (label i)).carrier),
            EnumeratesComplements f label active b →
            ∀ (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Z))
              (c : ι → Occurrence K S (W.asSystem _ Z))
              (emb : SystemArrow K S (W.asSystem _ Z) (W.asSystem _ U)),
              W.permitted (X := Z) (Y := U) emb → SystemArrow.comp incl emb = sf →
              (∀ i, emb.mapOcc (c i) =
                (Gd.F U).toOccurrence (⟨label i, active i, b i⟩ : Coordinate (Gd.G U))) →
              ∀ v, Function.Surjective (emb.onVertex v) := by
    -- aec.tex 4546: "Its image V contains in each vertex the old P-set and all the complementary
    -- coordinates with labels below that vertex. Relative closedness and the span identity imply
    -- P(V_t) = P(U_t) for every t. The no-proper-pair conclusion then gives V_t = U_t for every
    -- vertex." Relative closedness is Theorem 10.5(2) (`infra_10_5_rel_closed`, 4031); the
    -- no-proper-pair conclusion is Corollary 10.10 (4316 "a strong inclusion of pointed models with
    -- equal P-sets is equality").
    obtain ⟨lam, hlam0, hbij, -, -⟩ := corollary_10_10 K D hD hD0 hls0
    refine ⟨lam, fun μ hμ hθ X U Z sf hsf f hfP hfa ι label active b hb incl c emb hemb hcomp hc =>
      ?_⟩
    classical
    obtain ⟨e, hea⟩ := (Gd.permitted_iff μ μ hμ hμ Z U emb).1 hemb
    have hl0μ : D.lam0 ≤ μ := hlam0.le.trans hθ
    have hUL : (Gd.G U).LargeVertices D := (Gd.uniform μ hμ U).largeVertices hl0μ
    have hZL : (Gd.G Z).LargeVertices D := (Gd.uniform μ hμ Z).largeVertices hl0μ
    have hZcard : ∀ t, lam ≤ Model.card ((Gd.G Z).vertex t) := by
      intro t
      have hZu := Gd.uniform μ hμ Z
      have h0 : ∅ ∈ L := (Gd.G Z).admissible.empty_mem
      have hp : #((Gd.G Z).piece ∅ h0) = μ := ((Gd.G Z).piece_card ∅ h0).trans (hZu.2 ∅ h0)
      have hle : #((Gd.G Z).piece ∅ h0) ≤ #((Gd.G Z).vertex t).carrier :=
        (Cardinal.mk_subtype_le _).trans
          (Cardinal.mk_le_of_injective ((Gd.G Z).le (Finset.empty_subset t)).injective)
      calc lam ≤ μ := hθ
        _ = #((Gd.G Z).piece ∅ h0) := hp.symm
        _ ≤ #((Gd.G Z).vertex t).carrier := hle
    -- the image contains the pieces of `U`
    have hA : ∀ s (y : ((W.asSystem hμ U).obj ((Gd.F U).vertex.symm s)).carrier),
        y ∈ Set.range (emb.onVertex _) →
        castCarrier ((Gd.F U).vertex.apply_symm_apply s) ((Gd.F U).carrier _ y) ∈
          Set.range (e.onVertex s) := by
      rintro s _ ⟨x, rfl⟩
      obtain ⟨h, hx⟩ := hea ((Gd.F U).vertex.symm s)
      rw [hx, castCarrier_trans_dom, castCarrier_map_dom e.onVertex]
      exact ⟨_, rfl⟩
    have hf_range : ∀ s (x : ((Gd.G X).vertex s).carrier),
        f.onVertex s x ∈ Set.range (e.onVertex s) := by
      intro s x
      obtain ⟨hX, hxf⟩ := hfa ((Gd.F U).vertex.symm s)
      have hv : (Gd.F U).vertex ((Gd.F U).vertex.symm s) = s := (Gd.F U).vertex.apply_symm_apply s
      have h1 := hA s (sf.onVertex _ ((Gd.F X).carrier _ |>.symm (castCarrier (hX.trans hv).symm x)))
        ⟨incl.onVertex _ _, by rw [← hcomp]; rfl⟩
      rw [hxf] at h1
      simp only [Equiv.apply_symm_apply] at h1
      rw [castCarrier_trans_dom, castCarrier_map_dom f.onVertex, castCarrier_trans_dom,
        castCarrier_self_dom] at h1
      exact h1
    have hb_range : ∀ i, b i ∈ Set.range (e.onVertex (label i)) := by
      intro i
      have hci := hc i
      generalize c i = oc at hci
      obtain ⟨v', z⟩ := oc
      simp only [SystemArrow.mapOcc, SchemeFace.toOccurrence] at hci
      obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1 hci
      have h1 := hA (label i) _ ⟨z, eq_of_heq hh⟩
      simp only [Equiv.apply_symm_apply] at h1
      rw [castCarrier_trans_dom, castCarrier_self_dom] at h1
      exact h1
    have hpiece_range : ∀ s (hs : s ∈ L) w, w ∈ (Gd.G U).piece s hs →
        w ∈ Set.range (e.onVertex s) := by
      obtain ⟨extra, -, hun, -, hex⟩ := hb.1
      intro s hs w hw
      rw [← hun s hs] at hw
      rcases hw with ⟨x, -, rfl⟩ | hw
      · exact hf_range s x
      · obtain ⟨i, h, rfl⟩ := hex s hs w hw
        subst h
        exact hb_range i
    -- points correspond along `e`
    have hpts : ∀ t x, x ∈ (Gd.G Z).inP t ↔ e.onVertex t x ∈ (Gd.G U).inP t := by
      intro t x
      rw [← (Gd.P Z).mat_E hD hls0 hZL t, ← (Gd.P U).mat_E hD hls0 hUL t,
        e.toEmb.mat_comap hD hls0 hZL hUL t, Matroid.comap_ground_eq]
      rfl
    have hlower : ∀ t, (Gd.G U).lower t ⊆ e.onVertex t '' (Gd.G Z).inP t := by
      rintro t _ ⟨s, hs, hst, w, hw, rfl⟩
      have hy : (Gd.G U).le hst w ∈ (Gd.G U).inP t := by
        rw [← (Gd.P U).mat_E hD hls0 hUL t]
        exact (Gd.P U).piece_le_mem_E hD hls0 hUL (Gd.P U).piece_witnessing hs hst hw
      obtain ⟨z, rfl⟩ := hpiece_range s hs w hw
      have hcz := DFunLike.congr_fun (e.comm hst) z
      simp only [Language.Embedding.comp_apply] at hcz
      rw [← hcz] at hy ⊢
      exact ⟨_, (hpts t _).2 hy, rfl⟩
    have hP : ∀ t, (Gd.G U).inP t ⊆ e.onVertex t '' (Gd.G Z).inP t := by
      intro t y hy
      rw [(Gd.G U).span_lower t] at hy
      have he : (Gd.G U).indep t = pointIndep D _ ((Gd.P U).copy t) :=
        funext fun S => propext ((Gd.P U).indep_eq t S)
      rw [he, pointClosureOf_pointIndep D hD _ _ ((Gd.G U).inK t)] at hy
      have hy' : y ∈ pointClosure D ((Gd.G U).vertex t) ((Gd.P U).copy t)
          (e.onVertex t '' {a | InPointSet D ((Gd.G Z).vertex t) ((Gd.P Z).copy t) a}) := by
        refine ⟨hy.1, InClosure.mono ?_ hy.2⟩
        intro w hw
        obtain ⟨z, hz, rfl⟩ := hlower t hw
        rw [(Gd.P Z).inP_eq] at hz
        exact ⟨z, hz, rfl⟩
      obtain ⟨a, ha, rfl⟩ := infra_10_5_rel_closed K D hD ((Gd.G U).vertex t) ((Gd.P U).copy t)
        ((Gd.G U).inK t) ((Gd.P U).copy_strong t) (hUL t) hls0 ((Gd.G Z).vertex t)
        ((Gd.P Z).copy t) (e.onVertex t) ((Gd.G Z).inK t) ((Gd.P Z).copy_strong t)
        (e.onVertex_strong t) (e.pointed t) (hZL t) hy'
      exact ⟨a, by rw [(Gd.P Z).inP_eq]; exact ha, rfl⟩
    have hbijt : ∀ t, Function.Bijective (e.onVertex t) := by
      intro t
      refine hbij ⟨(Gd.G Z).vertex t, (Gd.P Z).copy t, (Gd.P Z).copy_strong t,
          (Gd.P Z).copy_delta t⟩
        ⟨(Gd.G U).vertex t, (Gd.P U).copy t, (Gd.P U).copy_strong t, (Gd.P U).copy_delta t⟩
        (e.onVertex t) (e.onVertex_strong t) (e.pointed t) (hZcard t) fun y => ?_
      constructor
      · intro hy
        have hy' : y ∈ (Gd.G U).inP t := by rw [(Gd.P U).inP_eq]; exact hy
        obtain ⟨x, hx, rfl⟩ := hP t hy'
        rw [(Gd.P Z).inP_eq] at hx
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        have := (hpts t x).1 (by rw [(Gd.P Z).inP_eq]; exact hx)
        rw [(Gd.P U).inP_eq] at this
        exact this
    intro v y
    obtain ⟨h, hx⟩ := hea v
    obtain ⟨z, hz⟩ := (hbijt ((Gd.F U).vertex v)).2 ((Gd.F U).carrier v y)
    refine ⟨((Gd.F Z).carrier v).symm (castCarrier h.symm z), ?_⟩
    apply ((Gd.F U).carrier v).injective
    rw [hx]
    simp only [Equiv.apply_symm_apply]
    rw [castCarrier_map_dom e.onVertex, castCarrier_trans_dom, castCarrier_self_dom, hz]
  have infra_11_13_dom_transport {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
      {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X Z U : W.Object μ hμ}
      (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z))
      (hincl : W.permitted (X := X) (Y := Z) incl)
      (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ U))
      (hsf : W.permitted (X := X) (Y := U) sf)
      (emb : SystemArrow K S (W.asSystem hμ Z) (W.asSystem hμ U))
      (hemb : W.permitted (X := Z) (Y := U) emb) (hcomp : SystemArrow.comp incl emb = sf)
      (hsurj : ∀ v, Function.Surjective (emb.onVertex v)) {ι : Type u} (hι : #ι < μ)
      (c : ι → Occurrence K S (W.asSystem hμ Z)) (b : ι → Occurrence K S (W.asSystem hμ U))
      (hcb : ∀ i, emb.mapOcc (c i) = b i) (hdom : AllDominated incl hincl ι c) :
      AllDominated sf hsf ι b := by
    classical
    intro cIdx c' hc
    let d : cIdx → Occurrence K S (W.asSystem hμ Z) :=
      fun j => ⟨(c' j).1, Function.surjInv (hsurj (c' j).1) (c' j).2⟩
    have hd : ∀ j, emb.mapOcc (d j) = c' j := fun j => by
      show (⟨(c' j).1, emb.onVertex (c' j).1 (Function.surjInv (hsurj (c' j).1) (c' j).2)⟩ :
        Occurrence K S (W.asSystem hμ U)) = c' j
      rw [Function.surjInv_eq (hsurj (c' j).1)]
    have hb : ∀ v, Function.Bijective (emb.onVertex v) :=
      fun v => ⟨(emb.onVertex v).injective, hsurj v⟩
    let ψ := infra_79s_invArrow emb hb
    have hψ : W.permitted (X := U) (Y := Z) ψ := by
      refine W.coherent ψ (SystemArrow.refl _) emb
        (W.structural_iso U U _ (W.isStructIso_refl U)) hemb (fun v => ?_)
      ext y
      exact infra_79s_invArrow_right emb hb v y
    have hsfv : ∀ v x, emb.onVertex v (incl.onVertex v x) = sf.onVertex v x := fun v x => by
      rw [← hcomp]; rfl
    obtain ⟨κ, Zp, hκ, H⟩ := hdom cIdx d hc
    refine ⟨κ, Zp, hκ, fun q' e' hν hmarg hdiag => ?_⟩
    have hα : #((ι ⊕ cIdx) ⊕ κ) < μ := by
      simp only [Cardinal.mk_sum, Cardinal.lift_id]
      have h0 := W.eligible_infinite μ hμ
      exact Cardinal.add_lt_of_lt h0 (Cardinal.add_lt_of_lt h0 hι hc) hκ
    -- the competitor's marginal hypothesis, read over `Z`
    have hm0 : SameGaloisType ((asTuple incl hincl (seqJoint c d)).marginal (Equiv.refl _))
        (q'.marginal e') (Equiv.refl ι) (Equiv.refl ι) :=
      infra_11_13_sgt_host_pre (t1 := (asTuple sf hsf (seqJoint b c')).marginal (Equiv.refl _))
        (e1 := Equiv.refl ι) emb hemb (fun v => by ext x; exact hsfv v x) (fun i => hcb i) hmarg
    -- the competitor's diagram hypothesis, read over `Z`
    have hd0 : W.DiagramEq (X := Z) (Y := q'.host)
        (alignJoint (Equiv.refl _) (typeJoint (p := asTuple incl hincl (seqJoint c d)) Zp))
        (alignJoint e' (typeJoint (p := q') Zp)) := by
      have hp := W.diagram_preserved Z U emb hemb
        (alignJoint (Equiv.refl _) (typeJoint (p := asTuple incl hincl (seqJoint c d)) Zp)) hα hα
      refine W.diagram_trans _ _ _ _ _ _ hp ?_
      convert hdiag using 1
      all_goals try rfl
      apply heq_of_eq
      funext s
      rcases s with (i | j) | j
      · exact hcb i
      · exact hd j
      · show (⟨(Zp j).1, emb.onVertex _ (incl.onVertex _ (Zp j).2)⟩ :
          Occurrence K S (W.asSystem hμ U)) = ⟨(Zp j).1, sf.onVertex _ (Zp j).2⟩
        rw [hsfv]
    have S0 := H q' e' hν hm0 hd0
    refine infra_11_13_sgt_host_pre (t1 := asTuple incl hincl (seqJoint c d)) ψ hψ
      (fun v => ?_) (fun s => ?_) S0
    · ext x
      show ψ.onVertex v (sf.onVertex v x) = incl.onVertex v x
      rw [← hsfv]
      exact infra_79s_invArrow_left emb hb v _
    · rcases s with i | j
      · show ψ.mapOcc (b i) = c i
        rw [← hcb i]
        show (⟨(c i).1, ψ.onVertex _ (emb.onVertex _ (c i).2)⟩ :
          Occurrence K S (W.asSystem hμ Z)) = c i
        rw [infra_79s_invArrow_left]
      · show ψ.mapOcc (c' j) = d j
        rw [← hd j]
        show (⟨(d j).1, ψ.onVertex _ (emb.onVertex _ (d j).2)⟩ :
          Occurrence K S (W.asSystem hμ Z)) = d j
        rw [infra_79s_invArrow_left]
  have infra_11_13_dom_hull_embed (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
      (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
      {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
      (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
      (hhull : BoundedFreshHull K S W Gd T hT) :
      ∃ T', EligibleSubclass T T' ∧
        ∀ μ, μ ∈ T' → ∀ (hμ : μ ∈ W.eligible) (X U : W.Object μ hμ)
          (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
          (hsf : W.permitted (X := X) (Y := U) sf)
          (f : GeometricArrow K (Gd.G X) (Gd.G U)),
          f.IsPointed (Gd.P X) (Gd.P U) → SchemeFacesAgree f sf (Gd.F X) (Gd.F U) →
          ∀ {ι : Type u} (label : ι → Finset (Fin n)) (active : ∀ i, label i ∈ L)
            (b : ∀ i, ((Gd.G U).vertex (label i)).carrier),
            #ι < μ → EnumeratesComplements f label active b →
            ∃ (Z : W.Object μ hμ) (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Z))
              (hincl : W.permitted (X := X) (Y := Z) incl)
              (c : ι → Occurrence K S (W.asSystem _ Z))
              (emb : SystemArrow K S (W.asSystem _ Z) (W.asSystem _ U)),
              AllDominated incl hincl ι c ∧ W.permitted (X := Z) (Y := U) emb ∧
              SystemArrow.comp incl emb = sf ∧
              ∀ i, emb.mapOcc (c i) =
                (Gd.F U).toOccurrence (⟨label i, active i, b i⟩ : Coordinate (Gd.G U)) := by
    obtain ⟨Cl⟩ := general_levelClosure W hpack T hTe
    obtain ⟨T79, hE, h79⟩ := general_theorem_7_9_scheme W hpack T hTe Cl
    refine ⟨T79, hE, ?_⟩
    intro μ hμ hμe X U sf hsf f hfp hfa ι label active b hcard henum
    have hjf0 := infra_11_13_enum_fresh f label active b henum
    obtain ⟨-, Z, incl, hincl, c, hAll, hgal⟩ :=
      hhull μ (hE.1 hμ) X U U sf hsf sf hsf f f label active b b hcard hfp hfp hfa hfa hjf0 hjf0
    obtain ⟨emb, hemb, hcomp, hmap⟩ := (h79 μ hμ X (asTuple incl hincl c)).2.2 rfl hcard Z incl hincl c
      hAll (SameGaloisType.refl _) μ _ U sf hsf _ le_rfl hgal.symm
    exact ⟨Z, incl, hincl, c, emb, hAll, hemb, hcomp, hmap⟩
  have infra_11_13_embed (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
      (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
      {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
      (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
      (hhull : BoundedFreshHull K S W Gd T hT) (hdom : ComplementsAllDominated K S W Gd T hT) :
      ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
        ComplementsEmbed K S W Gd T' hT' := by
    obtain ⟨Cl⟩ := general_levelClosure W hpack T hTe
    obtain ⟨T79, hE, h79⟩ := general_theorem_7_9_scheme W hpack T hTe Cl
    have hE' : EligibleSubclass W.eligible T79 := EligibleSubclass.trans hE hTe
    refine ⟨T79, hE, ⟨hE'.1, hE'.2.1⟩, ?_⟩
    intro μ hμ X U sf hsf f hfp hfa ι label active b hcard henum Y sg hsg g c hgp hga hjf
    have hjf0 := infra_11_13_enum_fresh f label active b henum
    have hgal := (hhull μ (hE.1 hμ) X U Y sf hsf sg hsg f g label active b c hcard hfp hgp hfa hga
      hjf0 hjf).1
    have hAll := hdom μ (hE.1 hμ) X U sf hsf f hfp hfa label active b hcard henum
    obtain ⟨sh, hsh, hcomp, hmap⟩ := (h79 μ hμ X (asTuple sf hsf _)).2.2 rfl hcard U sf hsf _ hAll
      (SameGaloisType.refl _) μ _ Y sg hsg _ le_rfl hgal
    exact ⟨sh, hsh, hcomp, hmap⟩
  have infra_11_13_dominated (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
      (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
      {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
      (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
      (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
      (hhull : BoundedFreshHull K S W Gd T hT) :
      ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
        ComplementsAllDominated K S W Gd T' hT' := by
    obtain ⟨T1, hE1, hhe⟩ := infra_11_13_dom_hull_embed K S W hpack Gd T hTe hT hhull
    obtain ⟨θ, honto⟩ := infra_11_13_dom_onto K S W Gd hD hD0 hls0
    have hE : EligibleSubclass T (eligibleTail T1 θ) := hE1.tail θ
    have hE' : EligibleSubclass W.eligible (eligibleTail T1 θ) := EligibleSubclass.trans hE hTe
    refine ⟨eligibleTail T1 θ, hE, ⟨hE'.1, hE'.2.1⟩, ?_⟩
    intro μ hμ X U sf hsf f hfp hfa ι label active b hcard henum
    have hμe : μ ∈ W.eligible := hE'.1 hμ
    obtain ⟨Z, incl, hincl, c, emb, hAll, hemb, hcomp, hmap⟩ :=
      hhe μ hμ.1 hμe X U sf hsf f hfp hfa label active b hcard henum
    have hsurj := honto μ hμe hμ.2 X U Z sf hsf f hfp hfa label active b henum incl c emb hemb
      hcomp hmap
    exact infra_11_13_dom_transport incl hincl sf hsf emb hemb hcomp hsurj hcard c _ hmap hAll
  obtain ⟨T1, hE1, hT1, -, -, hhull⟩ := infra_11_11_remaining K S W hpack Gd hD hls0 hT5
  obtain ⟨T2, hE2, hT2, hdom⟩ :=
    infra_11_13_dominated K S W hpack Gd hD hD0 hls0 T1 hE1 hT1 hhull
  have hE2' : EligibleSubclass W.eligible T2 := EligibleSubclass.trans hE2 hE1
  obtain ⟨T3, hE3, hT3, hemb⟩ :=
    infra_11_13_embed K S W hpack Gd T2 hE2' hT2 (hhull.mono hE2.1) hdom
  exact ⟨T3, EligibleSubclass.trans hE3 hE2', hT3, hdom.mono hE3.1, hemb⟩

end
end AEC
end
