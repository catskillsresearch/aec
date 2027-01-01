module

public import AEC.Section7.GeneralPackage
public import AEC.Section7.Infra_72
public import AEC.Section7.GeneralRetractionPair
public import AEC.Section6.ApproximationSequence

@[expose] public section
/-! ### From infra_79s_anchor_answers -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: the same approximation answers hold for a second arrow agreeing on the anchors
- excerpt: aec.tex 3026 "The retained anchors and bounded diagram homogeneity identify its marginal with the original p by an isomorphism A' ≃ X. Transport gives the required object over X."
- note: piece of `infra_79s_identify`; general form of infra_78_anchor_answers.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Same approximation answers: a second arrow `j : X → B` agreeing with `ι` on the anchors of an
approximation sequence of `q ↾ ι` gives `q ↾ j` the small-test diagrams of `q ↾ ι`, when `q` is
tied free over `X` along `ι`. -/
theorem infra_79s_anchor_answers {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {X : W.Object ν hν} {B : W.Object μ hμ}
    (ι j : SystemArrow K S (W.asSystem hν X) (W.asSystem hμ B))
    (hι : W.permitted (X := X) (Y := B) ι) (hj : W.permitted (X := X) (Y := B) j)
    (q : GaloisTypeRep K S W hμ B)
    (hT : General.IsTiedFreeMixed ι (q.restrict ι hι) q (Equiv.refl _))
    (seq : ApproximationSequence (q.restrict ι hι))
    (hagree : ∀ i k, (⟨(seq.family i k).1, ι.onVertex (seq.family i k).1 (seq.family i k).2⟩ :
      Occurrence K S (W.asSystem hμ B)) =
      ⟨(seq.family i k).1, j.onVertex (seq.family i k).1 (seq.family i k).2⟩)
    (hidx : #q.idx < ν) (hνμ : ν ≤ μ) (hlen : seq.τ + ℵ₀ < #seq.κIndex) {β : Type u}
    (Z0 : β → Occurrence K S (W.asSystem hν X)) (hβτ : #β ≤ seq.τ) (hβν : #β < ν) :
    W.DiagramEq (X := q.host) (Y := q.host)
      (typeJoint (p := q.restrict ι hι) Z0) (typeJoint (p := q.restrict j hj) Z0) := by
  classical
  have hν0 : ℵ₀ ≤ ν := W.eligible_infinite ν hν
  have hsz : #(q.idx ⊕ β) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hν0 hidx hβν
  let Z' : β → Occurrence K S (W.asSystem hμ B) :=
    fun x => ⟨(Z0 x).1, j.onVertex (Z0 x).1 (Z0 x).2⟩
  have hmove : General.infra_78_isMoveMixed ι seq Z' Z0 := by
    intro i
    have hp := W.diagram_preserved X B j hj (seqJoint (seq.family i) Z0) hsz (hsz.trans_le hνμ)
    convert hp using 1
    funext t
    rcases t with k | x
    · exact hagree i k
    · rfl
  have d := hT seq Z' Z0 hlen hβτ hβν hmove
  have e : infra_612_anchored (Equiv.refl (q.restrict ι hι).idx) q.incl q.val Z' =
      typeJoint (p := q.restrict j hj) Z0 := by
    funext t
    rcases t with k | x <;> rfl
  exact e ▸ d

end
end AEC
end

/-! ### From infra_79s_anchor_iso -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: bounded diagram homogeneity gives an isomorphism carrying anchors
- excerpt: aec.tex 3026 "The retained anchors and bounded diagram homogeneity identify its marginal with the original p by an isomorphism A' ≃ X. Transport gives the required object over X."
- note: piece of `infra_79s_identify`; general form of infra_78_anchor_iso (W.diagram_preserved, W.diagram_iso).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Bounded diagram homogeneity: two bounded lists of level-`ℓ` objects with the same images in
a common object are matched by a structural isomorphism. -/
theorem infra_79s_anchor_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ℓ μ : Cardinal.{u}} {hℓ : ℓ ∈ W.eligible} {hμ : μ ∈ W.eligible}
    (X A : W.Object ℓ hℓ) (C : W.Object μ hμ)
    (gX : SystemArrow K S (W.asSystem hℓ X) (W.asSystem hμ C))
    (gA : SystemArrow K S (W.asSystem hℓ A) (W.asSystem hμ C))
    (hgX : W.permitted (X := X) (Y := C) gX) (hgA : W.permitted (X := A) (Y := C) gA)
    {α : Type u} (xs : α → Occurrence K S (W.asSystem hℓ X))
    (ys : α → Occurrence K S (W.asSystem hℓ A)) (hαℓ : #α < ℓ) (hαμ : #α < μ)
    (himg : ∀ i, (⟨(xs i).1, gX.onVertex (xs i).1 (xs i).2⟩ : Occurrence K S (W.asSystem hμ C)) =
      ⟨(ys i).1, gA.onVertex (ys i).1 (ys i).2⟩) :
    ∃ φ : SystemArrow K S (W.asSystem hℓ X) (W.asSystem hℓ A),
      W.IsStructIso (X := X) (Y := A) φ ∧
      ∀ i, ys i = ⟨(xs i).1, φ.onVertex (xs i).1 (xs i).2⟩ := by
  have h1 := W.diagram_preserved X C gX hgX xs hαℓ hαμ
  have h2 := W.diagram_preserved A C gA hgA ys hαℓ hαμ
  have he : (fun i => (⟨(xs i).1, gX.onVertex (xs i).1 (xs i).2⟩ :
      Occurrence K S (W.asSystem hμ C))) = fun i => ⟨(ys i).1, gA.onVertex (ys i).1 (ys i).2⟩ :=
    funext himg
  rw [he] at h1
  exact (W.diagram_iso X A xs ys hαℓ).1 (W.diagram_trans _ _ _ _ _ _ h1 (W.diagram_symm _ _ _ _ h2))

end
end AEC
end

/-! ### From infra_79s_galois_trans -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: equality of types over X composes through a tuple whose host is at the larger level
- excerpt: aec.tex 3010 "Apply Proposition 7.8 at level λ with θ = ν. We obtain a pair A ≤ U of level λ such that every tuple of length at most ν in U, jointly with b, has isolation relative to b over A." (Proposition 7.8 realizes the lifted type itself.)
- interpretation: the end hosts are at most the level of the middle one (`p.ν ≤ l`, `r2.ν ≤ l`). Interpretation, not a repair: the larger level λ (aec.tex 3010 "Choose a much larger eligible λ > ν") is chosen at least the level of the host of p, so that the Galois identifications are composed at λ, where Theorem 6.6 gives amalgamation (aec.tex 2643 "At sufficiently closed levels, C has amalgamation"; 2802 "All objects and extensions in a displayed type are at one eligible level, unless a change of level is stated").
- note: piece of `infra_79s_transport` and `infra_79s_identify`; only the middle host is required at the larger level (the last host may sit at the base level, as in the identification step).
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Theorem 6.6, amalgamation, on an eligible subclass** (aec.tex 2643 "At sufficiently closed
levels, C has amalgamation"): the testing-closed tail of Convention 5.3 (`infra_72_testing_tail`);
same argument as `infra_82_amalgam_eligible`. -/
theorem infra_79s_amalgam_subclass {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible), General.AmalgamationAt W hμ := by
  classical
  obtain ⟨D⟩ := infra_72_testing_tail W hW T5 hT5
  refine ⟨D.T, D.subclass, fun μ hμT hμ => ?_⟩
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
  obtain ⟨φ, hφ, -⟩ := (W.diagram_iso P A _ _ h0).1 (W.diagram_empty P A)
  have hp := W.structural_iso P A φ hφ
  obtain ⟨Z, i, j, hi, hj, hcomm⟩ := General.general_66_amalgamation hW D.C hμC hμ0 hlab
    D.N (D.bound hμ) hclosed hR (φ.comp f) (φ.comp g) (W.comp _ _ hp hf) (W.comp _ _ hp hg)
  refine ⟨Z, i, j, hi, hj, SystemArrow.ext (fun v => ?_)⟩
  ext x
  obtain ⟨y, rfl⟩ := (W.isStructIso_bijective P A φ hφ v).surjective x
  exact hcomm v y

/-- A factor through an arrow image is a scheme arrow (mixed-level form of
`General.factorImage`). -/
theorem infra_79s_factorImage {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {a μ ρ : Cardinal.{u}} {ha : a ∈ W.eligible}
    {hμ : μ ∈ W.eligible} {hρ : ρ ∈ W.eligible}
    {X : W.Object a ha} {Y : W.Object μ hμ} {H : W.Object ρ hρ}
    (f : SystemArrow K S (W.asSystem ha X) (W.asSystem hρ H))
    (i : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hρ H))
    (hf : W.permitted (X := X) (Y := H) f) (hi : W.permitted (X := Y) (Y := H) i)
    (hr : ∀ x, ∃ y, f.mapOcc x = i.mapOcc y) :
    ∃ j : SystemArrow K S (W.asSystem ha X) (W.asSystem hμ Y),
      W.permitted (X := X) (Y := Y) j ∧ j.comp i = f := by
  have hr' (v) (x : ((W.asSystem ha X).obj v).carrier) :
      ∃ y, i.onVertex v y = f.onVertex v x := by
    obtain ⟨⟨w, y⟩, he⟩ := hr ⟨v, x⟩
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp he
    exact ⟨y, (eq_of_heq he).symm⟩
  let jv v := factorEmbedding (f.onVertex v) (i.onVertex v) (hr' v)
  have hj v x : i.onVertex v (jv v x) = f.onVertex v x := factorEmbedding_apply _ _ _ _
  let j : SystemArrow K S (W.asSystem ha X) (W.asSystem hμ Y) := {
    onVertex := jv
    onVertex_strong := fun v =>
      strong_factorEmbedding _ _ (f.onVertex_strong v) (i.onVertex_strong v) _
    comm := by
      intro a b hab; ext x
      apply (i.onVertex b).injective
      simpa only [Language.Embedding.comp_apply, hj] using
        (DFunLike.congr_fun (f.comm hab) x).trans
          ((congrArg ((W.asSystem hρ H).edge hab) (hj a x).symm).trans
            (DFunLike.congr_fun (i.comm hab) (jv a x)).symm) }
  have hc v : (i.onVertex v).comp (j.onVertex v) = f.onVertex v := factorEmbedding_comp _ _ _
  exact ⟨j, W.coherent j f i hf hi hc, SystemArrow.ext hc⟩

/-- Compress the two legs of a Galois witness into one object at the level `μ` of the larger
host (mixed-level form of the compression in `General.isolation_trans`; Def 5.2(2), mixed
downward closure). -/
theorem infra_79s_compress {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {a μ ρ : Cardinal.{u}}
    {ha : a ∈ W.eligible} {hμ : μ ∈ W.eligible} {hρ : ρ ∈ W.eligible}
    {X : W.Object a ha} {Y : W.Object μ hμ} {H : W.Object ρ hρ}
    (f : SystemArrow K S (W.asSystem ha X) (W.asSystem hρ H))
    (g : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hρ H))
    (hf : W.permitted (X := X) (Y := H) f) (hg : W.permitted (X := Y) (Y := H) g)
    (haμ : a ≤ μ) :
    ∃ (D : W.Object μ hμ) (j : SystemArrow K S (W.asSystem hμ D) (W.asSystem hρ H))
      (f' : SystemArrow K S (W.asSystem ha X) (W.asSystem hμ D))
      (g' : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ D)),
      W.permitted (X := X) (Y := D) f' ∧ W.permitted (X := Y) (Y := D) g' ∧
      f'.comp j = f ∧ g'.comp j = g := by
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v⟩ := hv
    have hle : μ ≤ ρ := by
      have a1 := W.vertex_card hμ Y v
      have b1 := W.vertex_card hρ H v
      exact a1.symm.le.trans
        ((Cardinal.mk_le_of_injective (g.onVertex v).injective).trans b1.le)
    let xs := Sum.elim f.mapOcc g.mapOcc
    have hb : #(Occurrence K S (W.asSystem ha X) ⊕ Occurrence K S (W.asSystem hμ Y)) ≤ μ := by
      rw [mk_sum, lift_id, lift_id]
      exact (add_le_add ((General.cardOcc X).trans haμ) (General.cardOcc Y)).trans
        (add_eq_self (W.eligible_infinite _ hμ)).le
    obtain ⟨D, j, hj, hjr⟩ := hW.2.1.downward hρ hμ H _ xs hle hb
    obtain ⟨f', hf', hfc⟩ := infra_79s_factorImage f j hf hj (fun x => hjr (.inl x))
    obtain ⟨g', hg', hgc⟩ := infra_79s_factorImage g j hg hj (fun x => hjr (.inr x))
    exact ⟨D, j, f', g', hf', hg', hfc, hgc⟩
  · let f' : SystemArrow K S (W.asSystem ha X) (W.asSystem hμ Y) :=
      { onVertex := fun v => (hv ⟨v⟩).elim
        onVertex_strong := fun v => (hv ⟨v⟩).elim
        comm := fun {i} _ _ => (hv ⟨i⟩).elim }
    have hf' : W.permitted (X := X) (Y := Y) f' :=
      W.coherent f' f g hf hg (fun v => (hv ⟨v⟩).elim)
    exact ⟨Y, g, f', SystemArrow.refl _, hf', W.structural_iso _ _ _ (W.isStructIso_refl _),
      SystemArrow.ext (fun v => (hv ⟨v⟩).elim), SystemArrow.ext (fun v => (hv ⟨v⟩).elim)⟩

/-- Transitivity of Galois types through a middle tuple at an amalgamation level `l` that
bounds the levels of the two end hosts. -/
theorem infra_79s_trans_at {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {ν l : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {hl : l ∈ W.eligible} (hap : General.AmalgamationAt W hl)
    {X : W.Object ν hν} {p r1 r2 : GaloisTypeRep K S W hν X} {I : Type u}
    {e0 : p.idx ≃ I} {e1 : r1.idx ≃ I} {e2 : r2.idx ≃ I}
    (hr1 : r1.ν = l) (hp : p.ν ≤ l) (hr2 : r2.ν ≤ l)
    (h1 : SameGaloisType p r1 e0 e1) (h2 : SameGaloisType r1 r2 e1 e2) :
    SameGaloisType p r2 e0 e2 := by
  rcases r1 with ⟨ν1, hν1, R, ri, hri, ridx, rv⟩
  dsimp only at hr1 e1 h1 h2
  subst hr1
  obtain ⟨ρ, hρ, H, i, j, hi, hj, hc, hv⟩ := h1
  obtain ⟨D, k, i', j', hi', hj', hik, hjk⟩ := infra_79s_compress hW i j hi hj hp
  obtain ⟨ρ2, hρ2, H2, m, n, hm, hn, hc2, hv2⟩ := h2
  obtain ⟨E, k2, n', m', hn', hm', hnk, hmk⟩ := infra_79s_compress hW n m hn hm hr2
  obtain ⟨Hf, a1, a2, ha1, ha2, hamal⟩ := hap R D E j' m' hj' hm'
  subst hik hjk hnk hmk
  refine ⟨_, _, Hf, i'.comp a1, n'.comp a2, W.comp _ _ hi' ha1, W.comp _ _ hn' ha2, ?_, ?_⟩
  · intro v
    ext x
    have e1' : (k.onVertex v) (i'.onVertex v (p.incl.onVertex v x)) =
        (k.onVertex v) (j'.onVertex v (ri.onVertex v x)) := DFunLike.congr_fun (hc v) x
    have e2' : (k2.onVertex v) (m'.onVertex v (ri.onVertex v x)) =
        (k2.onVertex v) (n'.onVertex v (r2.incl.onVertex v x)) := DFunLike.congr_fun (hc2 v) x
    have e3 : a1.onVertex v (j'.onVertex v (ri.onVertex v x)) =
        a2.onVertex v (m'.onVertex v (ri.onVertex v x)) :=
      DFunLike.congr_fun (congrArg (fun z => z.onVertex v) hamal) (ri.onVertex v x)
    change a1.onVertex v (i'.onVertex v (p.incl.onVertex v x)) =
      a2.onVertex v (n'.onVertex v (r2.incl.onVertex v x))
    rw [(k.onVertex v).injective e1', e3, (k2.onVertex v).injective e2']
  · intro t
    have v1 : k.mapOcc (i'.mapOcc (p.val (e0.symm t))) = k.mapOcc (j'.mapOcc (rv (e1.symm t))) :=
      hv t
    have v2 : k2.mapOcc (m'.mapOcc (rv (e1.symm t))) =
        k2.mapOcc (n'.mapOcc (r2.val (e2.symm t))) := hv2 t
    have v3 : a1.mapOcc (j'.mapOcc (rv (e1.symm t))) = a2.mapOcc (m'.mapOcc (rv (e1.symm t))) :=
      congrArg (fun z => z.mapOcc (rv (e1.symm t))) hamal
    change a1.mapOcc (i'.mapOcc (p.val (e0.symm t))) = a2.mapOcc (n'.mapOcc (r2.val (e2.symm t)))
    rw [k.mapOcc_injective v1, v3, k2.mapOcc_injective v2]

/-- Transitivity of types over `X` through a middle tuple hosted at a larger level of the tail. -/
theorem infra_79s_galois_trans {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ (X : W.Object ν hν) (p r1 r2 : GaloisTypeRep K S W hν X) {I : Type u}
        (e0 : p.idx ≃ I) (e1 : r1.idx ≃ I) (e2 : r2.idx ≃ I),
        r1.ν = l → p.ν ≤ l → r2.ν ≤ l → #I < ν →
        SameGaloisType p r1 e0 e1 → SameGaloisType r1 r2 e1 e2 → SameGaloisType p r2 e0 e2 := by
  obtain ⟨T, hT, hA⟩ := infra_79s_amalgam_subclass W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro ν l hνT hlT hν hl hνl X p r1 r2 I e0 e1 e2 hr1 hp hr2 hI h1 h2
  exact infra_79s_trans_at hW (hA l hlT hl) hr1 hp hr2 h1 h2

end
end AEC
end

/-! ### From infra_79s_id_section -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: the mark computed in the level-ν section, renamed along the isomorphism
- excerpt: aec.tex 3026 "The retained anchors and bounded diagram homogeneity identify its marginal with the original p by an isomorphism A' ≃ X. Transport gives the required object over X."
- note: piece of `infra_79s_identify`; general form of infra_78_marginal_section.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The mark computed in the level-`ν` section `U'` and renamed along `φ` has the type of the
large mark restricted along `φ ≫ toA`. -/
theorem infra_79s_id_section {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν l : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {hl : l ∈ W.eligible}
    {X A' U' : W.Object ν hν} {B U : W.Object l hl}
    (φ : SystemArrow K S (W.asSystem hν X) (W.asSystem hν A'))
    (hφ : W.IsStructIso (X := X) (Y := A') φ)
    (toA : SystemArrow K S (W.asSystem hν A') (W.asSystem hl B))
    (toU : SystemArrow K S (W.asSystem hν U') (W.asSystem hl U))
    (incl' : SystemArrow K S (W.asSystem hν A') (W.asSystem hν U'))
    (f : SystemArrow K S (W.asSystem hl B) (W.asSystem hl U))
    (hf : W.permitted (X := B) (Y := U) f)
    (htoA : W.permitted (X := A') (Y := B) toA) (htoU : W.permitted (X := U') (Y := U) toU)
    (hincl' : W.permitted (X := A') (Y := U') incl')
    (hsq : ∀ v, (f.onVertex v).comp (toA.onVertex v) = (toU.onVertex v).comp (incl'.onVertex v))
    {I : Type u} (bU : I → Occurrence K S (W.asSystem hl U))
    (b' : I → Occurrence K S (W.asSystem hν U'))
    (hb : ∀ k, bU k = ⟨(b' k).1, toU.onVertex (b' k).1 (b' k).2⟩) :
    SameGaloisType
      (asTuple (SystemArrow.comp φ incl') (W.comp φ incl' (W.structural_iso X A' φ hφ) hincl') b')
      ((asTuple f hf bU).restrict (SystemArrow.comp φ toA)
        (W.comp φ toA (W.structural_iso X A' φ hφ) htoA))
      (Equiv.refl _) (Equiv.refl _) := by
  refine ⟨l, hl, U, toU, SystemArrow.refl _, htoU,
    W.structural_iso U U _ (W.isStructIso_refl U), fun v => ?_, fun k => ?_⟩
  · ext x
    have := DFunLike.congr_fun (hsq v) (φ.onVertex v x)
    simp only [SystemArrow.comp, GaloisTypeRep.restrict, asTuple, SystemArrow.refl,
      Language.Embedding.comp_apply] at this ⊢
    exact this.symm
  · exact (hb k).symm

end
end AEC
end

/-! ### From infra_79s_rename -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:579-580
- step: Transport gives the required object over X.
- note: general-scheme version of the renaming `infra_78_iso_rename_asTuple` (single-model):
  all-domination over `A' + b'` (Definition 7.4, aec.tex 2886: "for every bounded tuple c from Y,
  the type tp(b, c/X) is isolated relative to b") is carried to the base `X` along a structural
  isomorphism `X ≅ A'`.
- excerpt: The retained anchors and bounded diagram homogeneity identify its marginal with the original p by an isomorphism A' ≃ X. Transport gives the required object over X.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The vertexwise inverse of a vertexwise bijective system arrow, as a `τ`-isomorphism at a
vertex. -/
noncomputable def infra_79s_vertexEquiv {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} (φ : SystemArrow K S X Y)
    (hb : ∀ v, Function.Bijective (φ.onVertex v)) (v : S.Vertex) :
    (X.obj v).carrier ≃[K.τ] (Y.obj v).carrier :=
  ⟨Equiv.ofBijective (φ.onVertex v) (hb v), (φ.onVertex v).map_fun', (φ.onVertex v).map_rel'⟩


/-- The inverse system arrow of a vertexwise bijective system arrow. Strongness of the inverse is
coherence (`φ ∘ φ⁻¹ = id`). -/
noncomputable def infra_79s_invArrow {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} (φ : SystemArrow K S X Y)
    (hb : ∀ v, Function.Bijective (φ.onVertex v)) : SystemArrow K S Y X where
  onVertex v := (infra_79s_vertexEquiv φ hb v).symm.toEmbedding
  onVertex_strong v := by
    refine K.coherence _ (Language.Embedding.refl K.τ (Y.obj v).carrier) (φ.onVertex v)
      (K.strong_refl _ (Y.inK v)) (φ.onVertex_strong v) ?_
    ext y
    change infra_79s_vertexEquiv φ hb v ((infra_79s_vertexEquiv φ hb v).symm y) = y
    exact (infra_79s_vertexEquiv φ hb v).apply_symm_apply y
  comm := by
    intro i j h
    ext y
    apply (hb j).injective
    change infra_79s_vertexEquiv φ hb j ((infra_79s_vertexEquiv φ hb j).symm (Y.edge h y)) =
      φ.onVertex j (X.edge h ((infra_79s_vertexEquiv φ hb i).symm y))
    rw [(infra_79s_vertexEquiv φ hb j).apply_symm_apply]
    have hc := DFunLike.congr_fun (φ.comm h) ((infra_79s_vertexEquiv φ hb i).symm y)
    simp only [Language.Embedding.comp_apply] at hc
    rw [hc]
    congr 1
    exact ((infra_79s_vertexEquiv φ hb i).apply_symm_apply y).symm

theorem infra_79s_invArrow_right {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} (φ : SystemArrow K S X Y)
    (hb : ∀ v, Function.Bijective (φ.onVertex v)) (v : S.Vertex) (y : (Y.obj v).carrier) :
    φ.onVertex v ((infra_79s_invArrow φ hb).onVertex v y) = y :=
  (infra_79s_vertexEquiv φ hb v).apply_symm_apply y

theorem infra_79s_invArrow_left {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} (φ : SystemArrow K S X Y)
    (hb : ∀ v, Function.Bijective (φ.onVertex v)) (v : S.Vertex) (x : (X.obj v).carrier) :
    (infra_79s_invArrow φ hb).onVertex v (φ.onVertex v x) = x :=
  (infra_79s_vertexEquiv φ hb v).symm_apply_apply x

/-- Moving the base of the first tuple: `tp(t₁ ↾ φ / X) = tp(t₂/X)` gives
`tp(t₁/A) = tp(t₂ ↾ ψ / A)` when `φ ∘ ψ` is the identity of `A`. -/
theorem infra_79s_sameGalois_unrestrict {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X A : W.Object μ hμ}
    (φ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (hφ : W.permitted (X := X) (Y := A) φ)
    (ψ : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ X))
    (hψ : W.permitted (X := A) (Y := X) ψ)
    (hφψ : ∀ v y, φ.onVertex v (ψ.onVertex v y) = y) {idx : Type u}
    {t1 : GaloisTypeRep K S W hμ A} {t2 : GaloisTypeRep K S W hμ X}
    {e1 : t1.idx ≃ idx} {e2 : t2.idx ≃ idx}
    (h : SameGaloisType (t1.restrict φ hφ) t2 e1 e2) :
    SameGaloisType t1 (t2.restrict ψ hψ) e1 e2 := by
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := h
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hval⟩
  ext y
  have := DFunLike.congr_fun (hcomm v) (ψ.onVertex v y)
  change f1.onVertex v (t1.incl.onVertex v y) =
    f2.onVertex v (t2.incl.onVertex v (ψ.onVertex v y))
  change f1.onVertex v (t1.incl.onVertex v (φ.onVertex v (ψ.onVertex v y))) =
    f2.onVertex v (t2.incl.onVertex v (ψ.onVertex v y)) at this
  rw [hφψ] at this
  exact this

/-- The converse move: `tp(t₁/A) = tp(t₂ ↾ ψ / A)` gives `tp(t₁ ↾ φ / X) = tp(t₂/X)` when
`ψ ∘ φ` is the identity of `X`. -/
theorem infra_79s_sameGalois_restrict_cancel {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X A : W.Object μ hμ}
    (φ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (hφ : W.permitted (X := X) (Y := A) φ)
    (ψ : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ X))
    (hψ : W.permitted (X := A) (Y := X) ψ)
    (hψφ : ∀ v x, ψ.onVertex v (φ.onVertex v x) = x) {idx : Type u}
    {t1 : GaloisTypeRep K S W hμ A} {t2 : GaloisTypeRep K S W hμ X}
    {e1 : t1.idx ≃ idx} {e2 : t2.idx ≃ idx}
    (h : SameGaloisType t1 (t2.restrict ψ hψ) e1 e2) :
    SameGaloisType (t1.restrict φ hφ) t2 e1 e2 := by
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := h
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hval⟩
  ext x
  have := DFunLike.congr_fun (hcomm v) (φ.onVertex v x)
  change f1.onVertex v (t1.incl.onVertex v (φ.onVertex v x)) =
    f2.onVertex v (t2.incl.onVertex v x)
  change f1.onVertex v (t1.incl.onVertex v (φ.onVertex v x)) =
    f2.onVertex v (t2.incl.onVertex v (ψ.onVertex v (φ.onVertex v x))) at this
  rw [hψφ] at this
  exact this

/-- **Theorem 7.9, transport (arbitrary scheme).** All-domination over `A' + b` is preserved
when the base `A'` is renamed along a structural isomorphism `φ : X ≅ A'`. -/
theorem infra_79s_rename {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X A U : W.Object μ hμ}
    (φ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (hφ : W.IsStructIso (X := X) (Y := A) φ)
    (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
    (hincl : W.permitted (X := A) (Y := U) incl)
    {bIdx : Type u} (b : bIdx → Occurrence K S (W.asSystem hμ U))
    (h : AllDominated incl hincl bIdx b) :
    AllDominated (SystemArrow.comp φ incl)
      (W.comp φ incl (W.structural_iso X A φ hφ) hincl) bIdx b := by
  classical
  have hb := W.isStructIso_bijective X A φ hφ
  have hφp : W.permitted (X := X) (Y := A) φ := W.structural_iso X A φ hφ
  let ψ := infra_79s_invArrow φ hb
  have hψ : W.permitted (X := A) (Y := X) ψ := by
    refine W.coherent ψ (SystemArrow.refl _) φ
      (W.structural_iso A A _ (W.isStructIso_refl A)) hφp (fun v => ?_)
    ext y
    exact infra_79s_invArrow_right φ hb v y
  intro cIdx c hc
  obtain ⟨ι, Z, hι, hZ⟩ := h cIdx c hc
  let baseA := asTuple incl hincl (seqJoint b c)
  let Z' : ι → Occurrence K S (W.asSystem hμ X) := fun j => ψ.mapOcc (Z j)
  refine ⟨ι, Z', hι, ?_⟩
  intro q' e' hq'ν hmarg hdiag
  -- Read the competitor over `A` along `ψ`.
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

/-! ### From infra_79s_restrict_type -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: restricting two tuples of the same type over B along X → B gives tuples of the same type over X
- excerpt: aec.tex 3010 "Apply Proposition 7.8 at level λ with θ = ν. We obtain a pair A ≤ U of level λ such that every tuple of length at most ν in U, jointly with b, has isolation relative to b over A." (Proposition 7.8 realizes the lifted type itself.)
- note: piece of `infra_79s_transport`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Two tuples with the same type over `B` restrict to tuples with the same type over `X`. -/
theorem infra_79s_restrict_type {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν l : Cardinal.{u}} {hν : ν ∈ W.eligible} {hl : l ∈ W.eligible}
    {X : W.Object ν hν} {B : W.Object l hl}
    (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
    (hι : W.permitted (X := X) (Y := B) ι)
    {t1 t2 : GaloisTypeRep K S W hl B} {I : Type u} {e1 : t1.idx ≃ I} {e2 : t2.idx ≃ I}
    (h : SameGaloisType t1 t2 e1 e2) :
    SameGaloisType (t1.restrict ι hι) (t2.restrict ι hι) e1 e2 := by
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := h
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hval⟩
  ext x
  simp only [GaloisTypeRep.restrict, SystemArrow.comp]
  exact DFunLike.congr_fun (hcomm v) (ι.onVertex v x)

end
end AEC
end

/-! ### From infra_79s_rp_closure -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: the countable closure construction giving level-ν A' ≤ U' with r_j[U'] ⊆ A'
- excerpt: aec.tex 3015-3020 "Use mixed Löwenheim--Skolem to choose level-ν subobjects A' ≤ U' of A ≤ U which contain I_p, b in their indicated places and satisfy r_j[U'] ⊆ A' (j < ν). (6) Here is the closure construction. Start with level-ν sections containing the desired entries. From the current top of size ν, adjoin to the next base all its images under the ν selected maps; there are at most ν · ν = ν coordinates. Enlarge the next top to contain that base and the old top. Iterate countably many times and take unions. Same-level chain closure and the common upper bound clause into A, U give the pair and (6)."
- note: piece of `infra_79s_retraction_pair`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The closure construction of (6) for a given family of `ν` maps `U → B`. -/
theorem infra_79s_rp_closure {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ (X : W.Object ν hν) (B U : W.Object l hl)
        (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B))
        (hι : W.permitted (X := X) (Y := B) ι)
        (f : SystemArrow K S (W.asSystem hl B) (W.asSystem hl U))
        (hf : W.permitted (X := B) (Y := U) f)
        {uIdx : Type u} (bU : uIdx → Occurrence K S (W.asSystem hl U)), #uIdx < ν →
      ∀ (ιs : Type u) (r : ιs → SystemArrow K S (W.asSystem hl U) (W.asSystem hl B)),
        (∀ i, W.permitted (X := U) (Y := B) (r i)) → #ιs = ν →
      ∃ (A' U' : W.Object ν hν)
        (toA : SystemArrow K S (W.asSystem hν A') (W.asSystem hl B))
        (toU : SystemArrow K S (W.asSystem hν U') (W.asSystem hl U))
        (incl' : SystemArrow K S (W.asSystem hν A') (W.asSystem hν U'))
        (b' : uIdx → Occurrence K S (W.asSystem hν U')),
        W.permitted (X := A') (Y := B) toA ∧ W.permitted (X := U') (Y := U) toU ∧
        W.permitted (X := A') (Y := U') incl' ∧
        (∀ v, (f.onVertex v).comp (toA.onVertex v) = (toU.onVertex v).comp (incl'.onVertex v)) ∧
        (∀ k, bU k = ⟨(b' k).1, toU.onVertex (b' k).1 (b' k).2⟩) ∧
        (∀ v x, ∃ y, toA.onVertex v y = ι.onVertex v x) ∧
        (∀ v i (x : ((W.asSystem hν U').obj v).carrier),
          ∃ y, toA.onVertex v y = (r i).onVertex v (toU.onVertex v x)) := by
  classical
  refine ⟨T5, ⟨subset_rfl, hT5.2.1, hT5.2.2⟩, ?_⟩
  intro ν l _ _ hν hl hνl X B U ι hι f hf uIdx bU hU ιs r hr hιs
  obtain ⟨A, V, g, hg, hsq, hsA, htV, hrA⟩ :=
    General.exists_retraction_closed_pair (hν := hν) hW.2.1 hW.1 hνl f hf hιs.le r
      (Set.range ι.mapOcc) (mk_range_le.trans (General.cardOcc X))
      (Set.range bU) (mk_range_le.trans hU.le)
  have hsig {Y : W.Object ν hν} (j : SystemArrow K S (W.asSystem hν Y) (W.asSystem hl B))
      {v : S.Vertex} {z : ((W.asSystem hl B).obj v).carrier}
      (h : (⟨v, z⟩ : Occurrence K S (W.asSystem hl B)) ∈ Set.range j.mapOcc) :
      ∃ y, j.onVertex v y = z := by
    obtain ⟨⟨w, y⟩, he⟩ := h
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp he
    exact ⟨y, eq_of_heq he⟩
  have hb : ∀ k, ∃ o : Occurrence K S (W.asSystem hν V.obj), V.into.mapOcc o = bU k :=
    fun k => htV ⟨k, rfl⟩
  choose b' hb' using hb
  refine ⟨A.obj, V.obj, A.into, V.into, g, b', A.permitted, V.permitted, hg, ?_, ?_, ?_, ?_⟩
  · intro v
    exact (congrArg (fun a => a.onVertex v) hsq).symm
  · intro k
    exact (hb' k).symm
  · intro v x
    exact hsig A.into (hsA ⟨⟨v, x⟩, rfl⟩)
  · intro v i x
    exact hsig A.into (hrA i ⟨⟨v, V.into.onVertex v x⟩, ⟨⟨v, x⟩, rfl⟩, rfl⟩)

end
end AEC
end

/-! ### From infra_79s_seq_shrink -/
section
/-!
- result: Lemma 7.6 (descent of isolation), mixed levels, arbitrary working scheme
- step: an approximation sequence can be cut down to length the successor of its query size
- excerpt: aec.tex 2916 "Choose a sufficiently long bounded approximation list (w_i)_{i<τ} for this type inside A, where τ < ν."
- note: piece of `infra_79s_m76_approx`; Definition 6.8 passes to any subfamily of the indices (the exception sets only shrink). Not a repair.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Shortening an approximation sequence.** A long approximation sequence has a subfamily of
length exactly `(τ + ℵ₀)⁺`, still an approximation sequence at the same query size. -/
theorem infra_79s_seq_shrink {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {p : GaloisTypeRep K S W hμ A} (seq : ApproximationSequence p)
    (hlong : seq.τ + ℵ₀ < #seq.κIndex) :
    ∃ s : ApproximationSequence p, s.τ = seq.τ ∧ s.τ + ℵ₀ < #s.κIndex ∧
      #s.κIndex = Order.succ (seq.τ + ℵ₀) := by
  classical
  have hle : Order.succ (seq.τ + ℵ₀) ≤ #seq.κIndex := Order.succ_le_of_lt hlong
  obtain ⟨s, hs⟩ := Cardinal.le_mk_iff_exists_set.mp hle
  refine ⟨⟨seq.τ, s, fun k => seq.family k.1, ?_, ?_⟩, rfl, ?_, hs⟩
  · refine lt_of_le_of_lt ?_ seq.concat_bounded
    exact Cardinal.mk_le_of_injective (f := fun x : s × p.idx => (x.1.1, x.2))
      (fun a b h => Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2)
  · intro ι Z hι
    refine le_trans ?_ (seq.few_exceptions Z hι)
    exact Cardinal.mk_le_of_injective
      (f := fun x => (⟨x.1.1, x.2⟩ : {i : seq.κIndex // ¬ W.DiagramEq (X := p.host) (Y := A)
        (typeJoint Z) (seqJoint (seq.family i) Z)}))
      (fun a b h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)))
  · change seq.τ + ℵ₀ < #s
    rw [hs]
    exact Order.lt_succ_of_not_isMax (not_isMax _)

end
end AEC
end

/-! ### From infra_79s_tied_congr -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: tied freeness of a lift depends only on the type it lifts
- excerpt: aec.tex 3010 "Choose a much larger eligible λ > ν and lift the type to a level-λ base by a presentation arrow."
- note: piece of `infra_79s_lift`: the lift is tied free over the type `p`, read as the restriction of the realization.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A list bounded below the level of the source of an arrow is bounded below the level of its
target (if the shape has a vertex, the vertex embeddings compare the levels; otherwise there are
no occurrences and the list is empty). -/
theorem infra_79s_lt_of_arrow {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    {α : Type u} (xs : α → Occurrence K S (W.asSystem hμ X)) (hα : #α < μ) : #α < ν := by
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v⟩ := hv
    have a := W.vertex_card hμ X v
    have b := W.vertex_card hν Y v
    have : μ ≤ ν := by
      rw [← a, ← b]
      exact Cardinal.mk_le_of_injective (f.onVertex v).injective
    exact hα.trans_le this
  · have hα0 : IsEmpty α := ⟨fun a => hv ⟨(xs a).1⟩⟩
    rw [Cardinal.mk_eq_zero]
    exact lt_of_lt_of_le Cardinal.aleph0_pos (W.eligible_infinite ν hν)

/-- The level of a tuple's host is at least the level of its base, as seen by bounded lists. -/
theorem infra_79s_lt_host {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    (t : GaloisTypeRep K S W hμ A) {α : Type u}
    (xs : α → Occurrence K S (W.asSystem t.hν t.host)) (hα : #α < μ) : #α < t.ν := by
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v⟩ := hv
    have a := W.vertex_card hμ A v
    have b := W.vertex_card t.hν t.host v
    have h : Model.card ((W.asSystem hμ A).obj v) ≤ Model.card ((W.asSystem t.hν t.host).obj v) :=
      Cardinal.mk_le_of_injective (t.incl.onVertex v).injective
    have h' := h.trans_eq b
    rw [a] at h'
    have : μ ≤ t.ν := h'

    exact hα.trans_le this
  · have hα0 : IsEmpty α := ⟨fun a => hv ⟨(xs a).1⟩⟩
    rw [Cardinal.mk_eq_zero]
    exact lt_of_lt_of_le Cardinal.aleph0_pos (W.eligible_infinite _ t.hν)

/-- Reindexing a diagram equality along an equivalence (any working scheme). -/
theorem infra_79s_dEq_transport {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {α β : Type u}
    {xs : α → Occurrence K S (W.asSystem hμ X)}
    {ys : α → Occurrence K S (W.asSystem hν Y)}
    (h : W.DiagramEq (X := X) (Y := Y) xs ys) (π : β ≃ α)
    {xs' : β → Occurrence K S (W.asSystem hμ X)}
    {ys' : β → Occurrence K S (W.asSystem hν Y)}
    (hx : ∀ b, xs' b = xs (π b)) (hy : ∀ b, ys' b = ys (π b)) :
    W.DiagramEq (X := X) (Y := Y) xs' ys' := by
  have h2 := (W.diagram_reindex X Y π.symm xs ys).mp h
  have e1 : xs' = fun b => xs (π.symm.symm b) := funext fun b => by simpa using hx b
  have e2 : ys' = fun b => ys (π.symm.symm b) := funext fun b => by simpa using hy b
  rw [e1, e2]; exact h2

/-- A Galois identification identifies the bounded diagrams over every parameter list
(any working scheme; the single-model form is `infra_78_diagramEq_of_sameGalois`). -/
theorem infra_79s_diagramEq_of_sameGalois {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν : Cardinal.{u}} {hν : ν ∈ W.eligible}
    {A : W.Object ν hν}
    {t1 t2 : GaloisTypeRep K S W hν A} {ι : Type u}
    {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι}
    (h : SameGaloisType t1 t2 e1 e2)
    {β : Type u} (Z : β → Occurrence K S (W.asSystem hν A))
    (h1 : #(ι ⊕ β) < t1.ν) (h2 : #(ι ⊕ β) < t2.ν) :
    W.DiagramEq (X := t1.host) (Y := t2.host)
      (alignJoint e1 (typeJoint (p := t1) Z))
      (alignJoint e2 (typeJoint (p := t2) Z)) := by
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := h
  have d1 := W.diagram_preserved t1.host top f1 hf1
    (alignJoint e1 (typeJoint (p := t1) Z)) h1
    (infra_79s_lt_of_arrow f1 (alignJoint e1 (typeJoint (p := t1) Z)) h1)
  have d2 := W.diagram_preserved t2.host top f2 hf2
    (alignJoint e2 (typeJoint (p := t2) Z)) h2
    (infra_79s_lt_of_arrow f2 (alignJoint e2 (typeJoint (p := t2) Z)) h2)
  have heq : ∀ s, (⟨(alignJoint e1 (typeJoint (p := t1) Z) s).1,
        f1.onVertex _ (alignJoint e1 (typeJoint (p := t1) Z) s).2⟩ :
        Occurrence K S (W.asSystem hρ top)) =
      ⟨(alignJoint e2 (typeJoint (p := t2) Z) s).1,
        f2.onVertex _ (alignJoint e2 (typeJoint (p := t2) Z) s).2⟩ := by
    intro s
    cases s with
    | inl i => exact hval i
    | inr b =>
      have hc := DFunLike.congr_fun (hcomm (Z b).1) (Z b).2
      simp only [Language.Embedding.comp_apply] at hc
      change (⟨(Z b).1, f1.onVertex (Z b).1 (t1.incl.onVertex (Z b).1 (Z b).2)⟩ :
          Occurrence K S (W.asSystem hρ top)) =
        ⟨(Z b).1, f2.onVertex (Z b).1 (t2.incl.onVertex (Z b).1 (Z b).2)⟩
      rw [hc]
  have d2' : W.DiagramEq (X := t2.host) (Y := top) (alignJoint e2 (typeJoint (p := t2) Z))
      (fun s => ⟨(alignJoint e1 (typeJoint (p := t1) Z) s).1,
        f1.onVertex _ (alignJoint e1 (typeJoint (p := t1) Z) s).2⟩) := by
    have : (fun s => (⟨(alignJoint e1 (typeJoint (p := t1) Z) s).1,
        f1.onVertex _ (alignJoint e1 (typeJoint (p := t1) Z) s).2⟩ :
        Occurrence K S (W.asSystem hρ top))) = fun s => ⟨(alignJoint e2 (typeJoint (p := t2) Z) s).1,
        f2.onVertex _ (alignJoint e2 (typeJoint (p := t2) Z) s).2⟩ := funext heq
    rw [this]; exact d2
  exact W.diagram_trans _ _ _ _ _ _ d1 (W.diagram_symm _ _ _ _ d2')

/-- Approximation sequences transfer along equal small-test diagrams (any working scheme; the
single-model form is `infra_78_seq_diagram_transfer`). -/
noncomputable def infra_79s_seq_diagram_transfer {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {ν : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {X : W.Object ν hν}
    {t1 t2 : GaloisTypeRep K S W hν X} (e : t1.idx ≃ t2.idx)
    (seq : ApproximationSequence t1)
    (hD : ∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hν X)),
      #β ≤ seq.τ →
      W.DiagramEq (X := t1.host) (Y := t2.host)
        (typeJoint (p := t1) Z) (fun s => typeJoint (p := t2) Z (Sum.map e id s))) :
    ApproximationSequence t2 where
  τ := seq.τ
  κIndex := seq.κIndex
  family := fun i k => seq.family i (e.symm k)
  concat_bounded := by
    have : #(seq.κIndex × t2.idx) = #(seq.κIndex × t1.idx) :=
      Cardinal.mk_congr (Equiv.prodCongr (Equiv.refl _) e.symm)
    rw [this]; exact seq.concat_bounded
  few_exceptions := fun {β} Z hZ => by
    refine le_trans ?_ (seq.few_exceptions Z hZ)
    refine Cardinal.mk_le_of_injective (f := fun j => ⟨j.1, fun hgood => j.2 ?_⟩)
      (by
        intro j₁ j₂ hj
        apply Subtype.ext
        have := congrArg Subtype.val hj
        exact this)
    have d1 := W.diagram_trans _ _ _ _ _ _
      (W.diagram_symm _ _ _ _ (hD Z hZ)) hgood
    refine infra_79s_dEq_transport d1 (Equiv.sumCongr e.symm (Equiv.refl β)) ?_ ?_
    · rintro (k | x)
      · show t2.val k = t2.val (e (e.symm k))
        rw [Equiv.apply_symm_apply]
      · rfl
    · rintro (k | x) <;> rfl

/-- Mixed tied freeness depends only on the small-test diagrams of the lower type (any working
scheme; the single-model form is `infra_78_tiedFreeMixed_left_congr`). -/
theorem infra_79s_tiedFreeMixed_left_congr {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {ν μ : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    {q q' : GaloisTypeRep K S W hν A}
    {qB : GaloisTypeRep K S W hμ B} (eB : q.idx ≃ qB.idx) (e : q'.idx ≃ q.idx)
    (H : General.IsTiedFreeMixed f q qB eB)
    (hD : ∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hν A)),
      #β < ν →
      W.DiagramEq (X := q'.host) (Y := q.host)
        (typeJoint (p := q') Z) (fun s => typeJoint (p := q) Z (Sum.map e id s))) :
    General.IsTiedFreeMixed f q' qB (e.trans eB) := by
  classical
  intro seq ι Z Z0 hlen hιτ hιν hmove
  let seqS : ApproximationSequence q' :=
    { τ := #ι
      κIndex := seq.κIndex
      family := seq.family
      concat_bounded := seq.concat_bounded
      few_exceptions := fun {β} W hW => seq.few_exceptions W (hW.trans hιτ) }
  let seqT : ApproximationSequence q :=
    infra_79s_seq_diagram_transfer e seqS (fun Z hZ => hD Z (hZ.trans_lt hιν))
  have hlenT : seqT.τ + ℵ₀ < #seqT.κIndex := (add_le_add hιτ le_rfl).trans_lt hlen
  have hmoveT : General.infra_78_isMoveMixed f seqT Z Z0 := by
    intro i
    refine infra_79s_dEq_transport (hmove i) (Equiv.sumCongr e.symm (Equiv.refl ι)) ?_ ?_
    · rintro (k | x) <;> rfl
    · rintro (k | x) <;> rfl
  have d := H seqT Z Z0 hlenT le_rfl hιν hmoveT
  have d' := infra_79s_dEq_transport d (Equiv.sumCongr e (Equiv.refl ι))
    (xs' := fun s => typeJoint (p := q) Z0 (Sum.map e id s))
    (ys' := infra_612_anchored (e.trans eB) qB.incl qB.val Z)
    (fun _ => rfl) (by rintro (k | x) <;> rfl)
  exact W.diagram_trans _ _ _ _ _ _ (hD Z0 hιν) d'

/-- Tied freeness over `A` is a property of the type over `A`: a lift tied free over `q` is tied free over its own restriction to `A`. -/
theorem infra_79s_tied_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ≤ l →
      ∀ {A : W.Object ν hν} {B : W.Object l hl}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hl B))
        (hf : W.permitted (X := A) (Y := B) f)
        (q : GaloisTypeRep K S W hν A) (qB : GaloisTypeRep K S W hl B) (e : q.idx ≃ qB.idx),
        qB.ν = l → #q.idx < ν →
        SameGaloisType q (qB.restrict f hf) e (Equiv.refl _) →
        General.IsTiedFreeMixed f q qB e →
        General.IsTiedFreeMixed f (qB.restrict f hf) qB (Equiv.refl _) := by
  refine ⟨T5, ⟨subset_rfl, hT5.2.1, hT5.2.2⟩, ?_⟩
  intro ν l hνT hlT hν hl hνl A B f hf q qB e hqB hlen hgal htied
  have hlen' : #(qB.restrict f hf).idx < ν := (Cardinal.mk_congr e).symm.trans_lt hlen
  have H := infra_79s_tiedFreeMixed_left_congr f e e.symm htied (q' := qB.restrict f hf)
    (fun {β} Z hβ => by
      have hs : #(qB.idx ⊕ β) < ν := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hν) hlen' hβ
      have D := infra_79s_diagramEq_of_sameGalois hgal Z
        (infra_79s_lt_host q (alignJoint e (typeJoint (p := q) Z)) hs)
        (infra_79s_lt_host (qB.restrict f hf) (alignJoint (Equiv.refl _)
          (typeJoint (p := qB.restrict f hf) Z)) hs)
      have D' := W.diagram_symm _ _ _ _ D
      refine infra_79s_dEq_transport D' (Equiv.sumCongr (Equiv.refl _) (Equiv.refl β)) ?_ ?_
      · rintro (k | x) <;> rfl
      · rintro (k | x)
        · change q.val (e.symm k) = q.val (e.symm k); rfl
        · rfl)
  have h1 : e.symm.trans e = Equiv.refl qB.idx := Equiv.symm_trans_self e
  have key : ∀ e' : qB.idx ≃ qB.idx, e' = Equiv.refl _ →
      General.IsTiedFreeMixed f (qB.restrict f hf) qB e' →
      General.IsTiedFreeMixed f (qB.restrict f hf) qB (Equiv.refl _) := by
    rintro e' rfl h; exact h
  exact key _ h1 H

end
end AEC
end

/-! ### From infra_79s_anchor_transport -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: the isomorphism A' ≃ X carries the anchors, and the large mark keeps its small-test answers
- excerpt: aec.tex 3026 "The retained anchors and bounded diagram homogeneity identify its marginal with the original p by an isomorphism A' ≃ X. Transport gives the required object over X."
- note: piece of `infra_79s_identify`; general form of infra_78_anchor_transport.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Anchor transport: with every point of `X` hit by `toA : A' → B` over `ι`, bounded diagram
homogeneity gives `φ : X ≃ A'` carrying the anchors of an approximation sequence of `q ↾ ι`, and
`q ↾ (φ ≫ toA)` answers every small test as `q ↾ ι`. -/
theorem infra_79s_anchor_transport {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {X A : W.Object ν hν} {B : W.Object μ hμ}
    (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hμ B))
    (toA : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hι : W.permitted (X := X) (Y := B) ι) (htoA : W.permitted (X := A) (Y := B) toA)
    (q : GaloisTypeRep K S W hμ B)
    (hT : General.IsTiedFreeMixed ι (q.restrict ι hι) q (Equiv.refl _))
    (seq : ApproximationSequence (q.restrict ι hι))
    (hanch : ∀ v x, ∃ y, toA.onVertex v y = ι.onVertex v x)
    (hidx : #q.idx < ν) (hνμ : ν ≤ μ) (hlen : seq.τ + ℵ₀ < #seq.κIndex) :
    ∃ (φ : SystemArrow K S (W.asSystem hν X) (W.asSystem hν A))
      (hφ : W.IsStructIso (X := X) (Y := A) φ),
      ∀ {β : Type u} (Z0 : β → Occurrence K S (W.asSystem hν X)),
        #β ≤ seq.τ → #β < ν →
        W.DiagramEq (X := q.host) (Y := q.host)
          (typeJoint (p := q.restrict ι hι) Z0)
          (typeJoint (p := q.restrict (SystemArrow.comp φ toA)
            (W.comp φ toA (W.structural_iso X A φ hφ) htoA)) Z0) := by
  classical
  choose y hy using hanch
  let xs : seq.κIndex × q.idx → Occurrence K S (W.asSystem hν X) :=
    fun ik => seq.family ik.1 ik.2
  let ys : seq.κIndex × q.idx → Occurrence K S (W.asSystem hν A) :=
    fun ik => ⟨(xs ik).1, y (xs ik).1 (xs ik).2⟩
  have hα : #(seq.κIndex × q.idx) < ν := seq.concat_bounded
  obtain ⟨φ, hφ, hys⟩ := infra_79s_anchor_iso X A B ι toA hι htoA xs ys hα (hα.trans_le hνμ)
    (fun ik => by
      show (⟨(xs ik).1, ι.onVertex (xs ik).1 (xs ik).2⟩ : Occurrence K S (W.asSystem hμ B)) =
        ⟨(xs ik).1, toA.onVertex (xs ik).1 (y (xs ik).1 (xs ik).2)⟩
      rw [hy])
  refine ⟨φ, hφ, fun Z0 hβτ hβν => ?_⟩
  refine infra_79s_anchor_answers ι (SystemArrow.comp φ toA) hι _ q hT seq ?_ hidx hνμ hlen
    Z0 hβτ hβν
  intro i k
  have h1 := hys (i, k)
  have h2 : y (xs (i, k)).1 (xs (i, k)).2 = φ.onVertex (xs (i, k)).1 (xs (i, k)).2 :=
    eq_of_heq (Sigma.mk.inj h1).2
  show (⟨(xs (i, k)).1, ι.onVertex (xs (i, k)).1 (xs (i, k)).2⟩ :
      Occurrence K S (W.asSystem hμ B)) =
    ⟨(xs (i, k)).1, toA.onVertex (xs (i, k)).1 (φ.onVertex (xs (i, k)).1 (xs (i, k)).2)⟩
  rw [← h2, hy]

end
end AEC
end

/-! ### From infra_79s_lift_base -/
section
/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: a level-ν object has a permitted arrow into a level-λ object (λ > ν)
- excerpt: aec.tex 3010 "Choose a much larger eligible λ > ν and lift the type to a level-λ base by a presentation arrow."
- note: piece of `infra_79s_lift`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Presentation arrows take any object into a larger eligible level, without a closure
hypothesis on its source. -/
theorem WorkingScheme.liftBase {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) {ν l : Cardinal.{u}}
    (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible) (hνl : ν < l) (X : W.Object ν hν) :
    ∃ (B : W.Object l hl) (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B)),
      W.permitted (X := X) (Y := B) ι := by
  classical
  obtain ⟨D⟩ := hW.presentations.exists_data
  -- every object is a well-ordered presentation `F(I)` (Def 5.2(2))
  obtain ⟨I, _, _, _, hI, φ, hφ⟩ := D.onto hν X
  have hb := W.isStructIso_bijective _ X φ hφ
  have hφp := W.structural_iso _ X φ hφ
  let ψ := infra_79s_invArrow φ hb
  have hψ : W.permitted (X := X) (Y := D.pres hν I hI) ψ := by
    refine W.coherent ψ (SystemArrow.refl _) φ
      (W.structural_iso X X _ (W.isStructIso_refl X)) hφp (fun w => ?_)
    ext y
    exact infra_79s_invArrow_right φ hb w y
  -- the level-`l` presentation on `l.ord.ToType`
  let J := l.ord.ToType
  have hJ : #J = l := Cardinal.mk_ord_toType l
  have hl0 : l ≠ 0 := (lt_of_lt_of_le Cardinal.aleph0_pos (W.eligible_infinite l hl)).ne'
  haveI : Nonempty J := by
    rw [← Cardinal.mk_ne_zero_iff, hJ]; exact hl0
  -- an order embedding `I ↪o J`, since `type I < l.ord` (`#I = ν < l`)
  have hlt : Ordinal.type (α := I) (· < ·) < l.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_type, hI]; exact hνl
  have hle : Ordinal.type (α := I) (· < ·) ≤ Ordinal.type (α := J) (· < ·) := by
    rw [Ordinal.type_toType]; exact hlt.le
  obtain ⟨g⟩ := Ordinal.type_le_iff'.1 hle
  let g' : I ↪o J := OrderEmbedding.ofStrictMono g (fun a b h => g.map_rel_iff.2 h)
  obtain ⟨arr, harr, -⟩ := D.arrow hν hl I J hI hJ g'
  exact ⟨D.pres hl J hJ, SystemArrow.comp ψ arr, W.comp ψ arr hψ harr⟩

/-- An object at level `ν` has a permitted arrow into an object at any larger level of the tail. -/
theorem infra_79s_lift_base {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν < l →
      ∀ (X : W.Object ν hν),
        ∃ (B : W.Object l hl) (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B)),
          W.permitted (X := X) (Y := B) ι :=
  ⟨T5, ⟨subset_rfl, hT5.2.1, hT5.2.2⟩, fun _ _ _ _ => W.liftBase hW⟩

end
end AEC
end
