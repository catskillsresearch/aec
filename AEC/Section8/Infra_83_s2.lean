module

public import AEC.Section8.Lemma83GeneralChartsObj
public import AEC.Section8.Infra_83_s1
public import AEC.Section8.BundlePlace83

@[expose] public section
/-! ### From infra_83_eval_dd_incl_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the inclusion and Y_H → L_H carry the distinguished data.
-/


namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- An arrow between presentations with fixed data that sends each fixed term to itself preserves
the distinguished data (Definition 5.2(2), aec.tex 2103; aec.tex 4072). -/
theorem preserves_of_fixed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {DD : DistinguishedData W} {fs : W.template.FiniteSupport}
    {Adm : ∀ (J : Type u) [LinearOrder J], Prop} {N : General.NaturalPresentation W fs Adm}
    {ft : FixedTerms fs} (h : DDFixedAt DD N ft)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {I I' : Type u} [LinearOrder I] [Nonempty I] [Fact (Adm I)]
    [LinearOrder I'] [Nonempty I'] [Fact (Adm I')] (hI : #I = μ) (hI' : #I' = ν)
    (f : SystemArrow K S (W.asSystem hμ (N.pres hμ I hI)) (W.asSystem hν (N.pres hν I' hI')))
    (hf : ∀ j, f.onVertex (ft.vtx j) (N.e hμ I hI _ (fs.realize _ (ft.term j))) =
      N.e hν I' hI' _ (fs.realize _ (ft.term j))) :
    DD.Preserves f := by
  obtain ⟨label, -, hd⟩ := h
  obtain ⟨σ, hσ⟩ := hd hμ I hI
  obtain ⟨σ', hσ'⟩ := hd hν I' hI'
  refine ⟨σ.trans σ'.symm, fun i => ⟨?_, ?_⟩⟩
  · rw [Equiv.trans_apply, (hσ' _).1, (hσ i).1, σ'.apply_symm_apply]
  · rw [Equiv.trans_apply, (hσ i).2, (hσ' _).2]
    simp only [SystemArrow.mapOcc]
    generalize hk : σ' (σ'.symm (σ i)) = k
    rw [σ'.apply_symm_apply] at hk
    subst hk
    rw [hf]

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL)

/-- `ι` fixes the fixed terms: in every admissible (witness) sample the two chart evaluations of a
fixed term agree (`SampleLang83G.dd_eval`). -/
theorem ι_fixed (I : Type u) [LinearOrder I] [Nonempty I] (j : SL.ft.ι) :
    (XY Hc).ι I (SL.ft.vtx j) (SL.fs.realize _ (SL.ft.term j)) = SL.fs.realize _ (SL.ft.term j) := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty I›
  let u : OCol83.Idx I := ⟨{i0}, Finset.singleton_nonempty _⟩
  let g : Fin (SL.fs.arity _ (SL.ft.lab0 j)) → G Hc 0 u.1.card.pred :=
    fun a => (Fin.cast (SL.ft.arity0 j) a).elim0
  let g' : Fin (SL.fs.arity _ (SL.ft.lab0 j)) → G Hc 1 u.1.card.pred :=
    fun a => (Fin.cast (SL.ft.arity0 j) a).elim0
  have hg : StrictMono g := fun a => (Fin.cast (SL.ft.arity0 j) a).elim0
  have hg' : StrictMono g' := fun a => (Fin.cast (SL.ft.arity0 j) a).elim0
  refine (XY_spec Hc).1 I _ _ _ ⟨u, SL.ft.lab0 j, g, hg, SL.ft.lab0 j, g', hg',
    congrArg _ (SL.ft.eq_term j _ rfl), congrArg _ (SL.ft.eq_term j _ rfl), ?_⟩
  have e1 : (fun a => hv Hc (g' a)) = fun a => (Fin.cast (SL.ft.arity0 j) a).elim0 :=
    funext fun a => (Fin.cast (SL.ft.arity0 j) a).elim0
  have e0 : (fun a => hv Hc (g a)) = fun a => (Fin.cast (SL.ft.arity0 j) a).elim0 :=
    funext fun a => (Fin.cast (SL.ft.arity0 j) a).elim0
  rw [e1, e0]
  exact (SL.dd_eval _ (wit Hc u.1.card.pred).mem j).symm

/-- `λ` fixes the fixed terms (`ι_fixed` and `λ ∘ ι = F(J ↪ J + W)`). -/
theorem lam_fixed (I : Type u) [LinearOrder I] [Nonempty I] (j : SL.ft.ι) :
    (XY Hc).lam I (SL.ft.vtx j) (SL.fs.realize _ (SL.ft.term j)) = SL.fs.realize _ (SL.ft.term j) := by
  rw [← ι_fixed Hc I j, (XY Hc).lam_ι, SL.fs.realize_map]
  exact congrArg _ (SL.ft.eq_term j _ rfl)

/-- English (Lemma 8.3 proof): 3301 "C is a working scheme whose arrows are precisely the componentwise strong embeddings preserving its specified maps and distinguished data"; Definition 5.2(2) "Fixed distinguished data are included in this request". The inclusion `X_H → Y_H` and `Y_H → L_H` carry the distinguished data.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_eval_dd_general` (the
inclusion clauses).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): takes the standing assumption 3301 "C is a
working scheme whose arrows are precisely the componentwise strong embeddings preserving its
specified maps and distinguished data" (`Section8Arrows W DD`, already a hypothesis of
`infra_83_eval_template_general`); without it `DD` is unrelated to the arrows and the clauses are
false in general. -/
theorem infra_83_eval_dd_incl_general (A : EvalCol83G SL Hc) {DD : DistinguishedData W}
    (harr : Section8Arrows W DD) (hSL : DDFixedAt DD SL.pres SL.ft) :
    (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), DD.Preserves (inclo Hc A SL.pres I hI)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), DD.Preserves (toLo Hc A SL.pres I hI)) := by
  refine ⟨fun I _ _ _ hI => ?_, fun I _ _ _ hI => ?_⟩
  · have : Fact (IsPadded (Ch Hc 0 I)) := ⟨((size Hc A I hI).1 0).2⟩
    have : Fact (IsPadded (Ch Hc 1 I)) := ⟨((size Hc A I hI).1 1).2⟩
    refine preserves_of_fixed hSL ((size Hc A I hI).1 0).1 ((size Hc A I hI).1 1).1
      (inclo Hc A SL.pres I hI) fun j => ?_
    show eYo Hc A SL.pres I hI _ ((XY Hc).ι I _ ((eXo Hc A SL.pres I hI _).symm
      (eXo Hc A SL.pres I hI _ _))) = eYo Hc A SL.pres I hI _ _
    rw [Language.Equiv.symm_apply_apply, ι_fixed]
  · have : Fact (IsPadded (Ch Hc 1 I)) := ⟨((size Hc A I hI).1 1).2⟩
    have : Fact (IsPadded (Ch Hc 0 I ⊕ₗ Ch Hc 2 I)) := ⟨(size Hc A I hI).2.2⟩
    refine preserves_of_fixed hSL ((size Hc A I hI).1 1).1 (size Hc A I hI).2.1
      (toLo Hc A SL.pres I hI) fun j => ?_
    show eLo Hc A SL.pres I hI _ ((XY Hc).lam I _ ((eYo Hc A SL.pres I hI _).symm
      (eYo Hc A SL.pres I hI _ _))) = eLo Hc A SL.pres I hI _ _
    rw [Language.Equiv.symm_apply_apply, lam_fixed]

end Charts83G
end AEC
end

/-! ### From infra_83_eval_dd_maps_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the order maps of the evaluation carry the distinguished data.
-/


namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof): 3301 "C is a working scheme whose arrows are precisely the componentwise strong embeddings preserving its specified maps and distinguished data"; Definition 5.2(2) "Substitution of positions along an order embedding induces an arrow ... Fixed distinguished data are included in this request". The order maps `F^b(f)` of the evaluation on `X` and on `Y` are the presentation arrows of the order embeddings of the chart orders (`N.arrow`), which are permitted, so they carry the distinguished data.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_eval_dd_general` (the
order-map clauses).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): takes the standing assumption 3301 "C is a
working scheme whose arrows are precisely the componentwise strong embeddings preserving its
specified maps and distinguished data" (`Section8Arrows W DD`, already a hypothesis of
`infra_83_eval_template_general`); without it `DD` is unrelated to the arrows and the clauses are
false in general. -/
theorem infra_83_eval_dd_maps_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))
    (harr : Section8Arrows W DD) :
(∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J) (hI : #I ∈ A.T) (hJ : #J ∈ A.T),
        ∃ σ : DD.idx (Xo Hc A N I hI) ≃ DD.idx (Xo Hc A N J hJ), ∀ i, DD.lab _ (σ i) = DD.lab _ i ∧
          (⟨(DD.dat _ i).1, eXo Hc A N J hJ _ (((FbT Hc).onOrder f).onVertex (Sum.inl _)
            ((eXo Hc A N I hI _).symm (DD.dat _ i).2))⟩ : Occurrence K S _) = DD.dat _ (σ i)) ∧
      (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J) (hI : #I ∈ A.T) (hJ : #J ∈ A.T),
        ∃ σ : DD.idx (Yo Hc A N I hI) ≃ DD.idx (Yo Hc A N J hJ), ∀ i, DD.lab _ (σ i) = DD.lab _ i ∧
          (⟨(DD.dat _ i).1, eYo Hc A N J hJ _ (((FbT Hc).onOrder f).onVertex (Sum.inr _)
            ((eYo Hc A N I hI _).symm (DD.dat _ i).2))⟩ : Occurrence K S _) = DD.dat _ (σ i)) := by
  classical
  have key : ∀ (t : Fin 3) (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
      [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J) (hI : #I ∈ A.T) (hJ : #J ∈ A.T),
      ∃ arr : SystemArrow K S (W.asSystem (A.hT.1 hI)
          (@General.NaturalPresentationT.pres _ _ _ _ _ _ N _ (A.hT.1 hI) (Ch Hc t I) _ _
            ⟨((size Hc A I hI).1 t).2⟩ ((size Hc A I hI).1 t).1))
          (W.asSystem (A.hT.1 hJ) (@General.NaturalPresentationT.pres _ _ _ _ _ _ N _ (A.hT.1 hJ)
            (Ch Hc t J) _ _ ⟨((size Hc A J hJ).1 t).2⟩ ((size Hc A J hJ).1 t).1)),
        W.permitted (X := _) (Y := _) arr ∧ ∀ v x, arr.onVertex v (@General.NaturalPresentationT.e _ _ _ _ _ _ N _
          (A.hT.1 hI) (Ch Hc t I) _ _ ⟨((size Hc A I hI).1 t).2⟩ ((size Hc A I hI).1 t).1 v x) =
          @General.NaturalPresentationT.e _ _ _ _ _ _ N _ (A.hT.1 hJ) (Ch Hc t J) _ _
            ⟨((size Hc A J hJ).1 t).2⟩ ((size Hc A J hJ).1 t).1 v
            ((W.template.onOrder (chMap Hc t f)).onVertex v x) := by
    intro t I J _ _ _ _ _ _ f hI hJ
    have : Fact (IsPadded (Ch Hc t I)) := ⟨((size Hc A I hI).1 t).2⟩
    have : Fact (IsPadded (Ch Hc t J)) := ⟨((size Hc A J hJ).1 t).2⟩
    exact N.arrow (A.hT.1 hI) (A.hT.1 hJ) (Ch Hc t I) (Ch Hc t J) (chMap Hc t f)
      ((size Hc A I hI).1 t).1 ((size Hc A J hJ).1 t).1
  refine ⟨fun I J _ _ _ _ _ _ f hI hJ => ?_, fun I J _ _ _ _ _ _ f hI hJ => ?_⟩
  · obtain ⟨arr, hp, he⟩ := key 0 I J f hI hJ
    obtain ⟨-, σ, hσ⟩ := (harr _ _ arr).1 hp
    refine ⟨σ, fun i => ⟨(hσ i).1, Eq.trans ?_ (hσ i).2⟩⟩
    show (⟨_, eXo Hc A N J hJ _ _⟩ : Occurrence K S _) = ⟨_, arr.onVertex _ _⟩
    have h := he _ ((eXo Hc A N I hI _).symm (DD.dat _ i).2)
    exact congrArg _ (h.symm.trans (congrArg (arr.onVertex _)
      ((eXo Hc A N I hI _).apply_symm_apply _)))
  · obtain ⟨arr, hp, he⟩ := key 1 I J f hI hJ
    obtain ⟨-, σ, hσ⟩ := (harr _ _ arr).1 hp
    refine ⟨σ, fun i => ⟨(hσ i).1, Eq.trans ?_ (hσ i).2⟩⟩
    show (⟨_, eYo Hc A N J hJ _ _⟩ : Occurrence K S _) = ⟨_, arr.onVertex _ _⟩
    have h := he _ ((eYo Hc A N I hI _).symm (DD.dat _ i).2)
    exact congrArg _ (h.symm.trans (congrArg (arr.onVertex _)
      ((eYo Hc A N I hI _).apply_symm_apply _)))

end Charts83G
end AEC
end

/-! ### From infra_83_eval_ddgen_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the template charts carry the fixed distinguished data.
-/


namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)

/-- English (Definition 5.2(2), aec.tex 2103): "Fixed distinguished data are included in this
request." In the canonical template, `X_H = Xo = N.pres` and `genX = eXo = N.e` (and the same for
`L_H`; aec.tex 3364 "X_H = F(J_H), ... L_H = F(J_H + W_H)"; aec.tex 3341 "choose a pair X = F(J)";
aec.tex 3343 "L = F(J + W)"), so the fixed-data clauses are `hSL` itself.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): supplies `Template83G.ddGenX` and
`ddGenL` inside `infra_83_eval_template_general`. -/
theorem infra_83_eval_ddgen_general {DD : DistinguishedData W}
    (hSL : DDFixedAt DD SL.pres SL.ft) :
    (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
      DDHostClause DD SL.ft hSL.choose (Xo Hc A SL.pres I hI) (eXo Hc A SL.pres I hI)) ∧
    (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
      DDHostClause DD SL.ft hSL.choose (Lo Hc A SL.pres I hI) (eLo Hc A SL.pres I hI)) := by
  refine ⟨fun I _ _ _ hI => ?_, fun I _ _ _ hI => ?_⟩
  · have : Fact (IsPadded (Ch Hc 0 I)) := ⟨((size Hc A I hI).1 0).2⟩
    obtain ⟨σ, hσ⟩ := hSL.choose_spec.2 (A.hT.1 hI) (Ch Hc 0 I) ((size Hc A I hI).1 0).1
    exact ⟨σ, hσ⟩
  · have : Fact (IsPadded (Ch Hc 0 I ⊕ₗ Ch Hc 2 I)) := ⟨(size Hc A I hI).2.2⟩
    obtain ⟨σ, hσ⟩ := hSL.choose_spec.2 (A.hT.1 hI) (Ch Hc 0 I ⊕ₗ Ch Hc 2 I) (size Hc A I hI).2.1
    exact ⟨σ, hσ⟩

end Charts83G
end AEC
end

/-! ### From infra_83_eval_occ_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the occurrences of Y_H in the expanded structure, with the vertex reducts.
-/


namespace AEC

namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL)

/-- **The occurrences at one finite level** (3346 "chart evaluation maps"; 3365 "Representation
equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples"):
a point of `F(G 1 k)` goes to the hull element `evalFn 1 v l (positions)` of any representative;
in the expanded witness sample of level `k` its value is the occurrence of its image in `Y`, so
the map is well defined, injective on occurrences and a reduct embedding along `SL.red`. -/
theorem level_occ (k : ℕ) :
    ∃ oc : ∀ v, ((W.template.present (G Hc 1 k)).obj v).carrier → HullK Hc k,
      (∀ v l' (g' : Fin (SL.fs.arity v l') → G Hc 1 k) (hg' : StrictMono g'),
        oc v (SL.fs.realize v ⟨l', g', hg'⟩) =
          Language.Structure.funMap (SL.evalFn 1 v l') (fun a => (g' a).1)) ∧
      (∀ v w a b, oc v a = oc w b →
        (⟨v, a⟩ : Σ v, ((W.template.present (G Hc 1 k)).obj v).carrier) = ⟨w, b⟩) ∧
      (∀ v {n} (fn : K.τ.Functions n) (xs : Fin n → ((W.template.present (G Hc 1 k)).obj v).carrier),
        oc v (Language.Structure.funMap fn xs) =
          Language.Structure.funMap ((SL.red v).onFunction fn) (fun i => oc v (xs i))) ∧
      (∀ v {n} (rl : K.τ.Relations n) (xs : Fin n → ((W.template.present (G Hc 1 k)).obj v).carrier),
        Language.Structure.RelMap rl xs ↔
          Language.Structure.RelMap ((SL.red v).onRelation rl) (fun i => oc v (xs i))) := by
  classical
  obtain ⟨μ, -, Sm, occ, hocc, hF, hR, -, -, -, -, ⟨cJ, cZ, cL, iJ, iZ, iL, hLJ, c0, c1, c2, l0, l1,
    l2, ev0, ev1, -, -, rZ, rL⟩, -⟩ := SL.expands _ (wit Hc k).mem
  have hz : ∀ g : G Hc 1 k, ∃ z, cZ z = hv Hc g := fun g => (c1 _).1 g.2.1
  choose z hz using hz
  let e1 : G Hc 1 k ↪o Sm.Z.α := OrderEmbedding.ofStrictMono z (fun a b hab => (l1 _ _).1 (by
    rw [hz, hz]; exact hab))
  let F := W.template
  let ψ := fun v => ((Sm.eZ v).toEmbedding.comp ((F.onOrder e1).onVertex v) :
      ((F.present (G Hc 1 k)).obj v).carrier ↪[K.τ] ((W.asSystem Sm.M.hμ Sm.M.Y).obj v).carrier)
  have F1 : ∀ v l (g : Fin (SL.fs.arity v l) → G Hc 1 k) (hg : StrictMono g),
      Hull83.hullVal (wit Hc k).v (Language.Structure.funMap (SL.evalFn 1 v l) (fun a => (g a).1)) =
        occ ⟨v, ψ v (SL.fs.realize v ⟨l, g, hg⟩)⟩ := by
    intro v l g hg
    rw [← Hull83.hullEmb_apply, (Hull83.hullEmb (wit Hc k).v).map_fun]
    have e : (Hull83.hullEmb (wit Hc k).v) ∘ (fun a => (g a).1) = cZ ∘ (e1 ∘ g) :=
      funext fun a => (hz (g a)).symm
    rw [e, ev1 v l _ (e1.strictMono.comp hg)]
    show _ = occ ⟨v, Sm.eZ v ((F.onOrder e1).onVertex v _)⟩
    rw [SL.fs.realize_map]
  let oc : ∀ v, ((F.present (G Hc 1 k)).obj v).carrier → HullK Hc k := fun v ρ =>
    Language.Structure.funMap (SL.evalFn 1 v (SL.fs.realize_surjective v ρ).choose.label)
      (fun a => ((SL.fs.realize_surjective v ρ).choose.pos a).1)
  have hval : ∀ v ρ, Hull83.hullVal (wit Hc k).v (oc v ρ) = occ ⟨v, ψ v ρ⟩ := by
    intro v ρ
    have := F1 v _ _ (SL.fs.realize_surjective v ρ).choose.increasing
    rw [show (⟨(SL.fs.realize_surjective v ρ).choose.label, (SL.fs.realize_surjective v ρ).choose.pos,
      (SL.fs.realize_surjective v ρ).choose.increasing⟩ : SupportTerm _ _ _) =
      (SL.fs.realize_surjective v ρ).choose from rfl, (SL.fs.realize_surjective v ρ).choose_spec] at this
    exact this
  refine ⟨oc, fun v l' g' hg' => Hull83.hullVal_injective (wit Hc k).v ((hval _ _).trans
    (F1 v l' g' hg').symm), fun v w a b hab => ?_, fun v n fn xs => ?_, fun v n rl xs => ?_⟩
  · have h1 := congrArg (Hull83.hullVal (wit Hc k).v) hab
    rw [hval, hval] at h1
    have h2 := hocc h1
    simp only [Sigma.mk.injEq] at h2
    obtain ⟨rfl, h3⟩ := h2
    rw [(ψ v).injective (eq_of_heq h3)]
  · apply Hull83.hullVal_injective (wit Hc k).v
    rw [hval, (ψ v).map_fun, hF, ← Hull83.hullEmb_apply, (Hull83.hullEmb (wit Hc k).v).map_fun]
    congr 1
    funext i
    exact (hval v (xs i)).symm
  · rw [← (ψ v).map_rel, hR, ← (Hull83.hullEmb (wit Hc k).v).map_rel]
    have : (fun i => occ ⟨v, (ψ v ∘ xs) i⟩) = (Hull83.hullEmb (wit Hc k).v) ∘ (fun i => oc v (xs i)) :=
      funext fun i => (hval v (xs i)).symm
    rw [this]

/-- The chosen finite-level occurrence maps. -/
noncomputable def ocL (k : ℕ) : ∀ v, ((W.template.present (G Hc 1 k)).obj v).carrier → HullK Hc k :=
  (level_occ Hc k).choose

theorem ocL_spec (k : ℕ) :
      (∀ v l' (g' : Fin (SL.fs.arity v l') → G Hc 1 k) (hg' : StrictMono g'),
        ocL Hc k v (SL.fs.realize v ⟨l', g', hg'⟩) =
          Language.Structure.funMap (SL.evalFn 1 v l') (fun a => (g' a).1)) ∧
      (∀ v w a b, ocL Hc k v a = ocL Hc k w b →
        (⟨v, a⟩ : Σ v, ((W.template.present (G Hc 1 k)).obj v).carrier) = ⟨w, b⟩) ∧
      (∀ v {n} (fn : K.τ.Functions n) (xs : Fin n → ((W.template.present (G Hc 1 k)).obj v).carrier),
        ocL Hc k v (Language.Structure.funMap fn xs) =
          Language.Structure.funMap ((SL.red v).onFunction fn) (fun i => ocL Hc k v (xs i))) ∧
      (∀ v {n} (rl : K.τ.Relations n) (xs : Fin n → ((W.template.present (G Hc 1 k)).obj v).carrier),
        Language.Structure.RelMap rl xs ↔
          Language.Structure.RelMap ((SL.red v).onRelation rl) (fun i => ocL Hc k v (xs i))) :=
  (level_occ Hc k).choose_spec

/-- The finite-level occurrence maps are carried by the hull maps. -/
theorem ocL_map {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (v : S.Vertex) ρ :
    ocL Hc l v ((W.template.onOrder (hG Hc 1 e)).onVertex v ρ) =
      Hull83.hullMap (Prod.map e id) (tp Hc k l e) (ocL Hc k v ρ) := by
  obtain ⟨⟨l', g', hg'⟩, rfl⟩ := SL.fs.realize_surjective v ρ
  rw [SL.fs.realize_map, (ocL_spec Hc l).1, (ocL_spec Hc k).1, ← Hull83.hullMapEmb_apply,
    (Hull83.hullMapEmb _ _).map_fun]
  rfl

theorem card_succ_pred {I : Type u} [LinearOrder I] (s : OCol83.Idx I) :
    s.1.card = s.1.card.pred + 1 :=
  (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr s.2)).symm

variable (A : EvalCol83G SL Hc)

theorem tpE (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (s : OCol83.Idx I) :
    Hull83.tpCode (L := SL.L) (wit Hc s.1.card.pred).v =
      @Hull83.tpCode SL.L _ (A.lstr I hI) _
        (Hull83.bundleOf (A.seq I hI) s.1 (card_succ_pred s) ∘ id) :=
  (wit Hc _).tp.trans (A.evaluates I hI _ (Nat.succ_pos _) s.1 (card_succ_pred s)).symm

/-- **The hull of a finite support in the evaluation** (3363 "evaluate the extracted term data on
H"): the hull of the witness bundle of size `|s|` embeds in `EH` sending its generators to the
bundle of the distinguished sequence on `s` (both bundles have the colour `Hc.c |s|`). -/
noncomputable def Es (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (s : OCol83.Idx I) :
    @Language.Embedding SL.L (HullK Hc s.1.card.pred) (A.EH I hI) _ (A.lstr I hI) :=
  letI := A.lstr I hI
  (Hull83.hullEmb (Hull83.bundleOf (A.seq I hI) s.1 (card_succ_pred s))).comp
    (Hull83.hullMapEmb id (tpE Hc A I hI s))

theorem Es_apply (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (s : OCol83.Idx I) (x : HullK Hc s.1.card.pred) :
    Es Hc A I hI s x = @Language.Term.realize SL.L _ (A.lstr I hI) _
      (Hull83.bundleOf (A.seq I hI) s.1 (card_succ_pred s)) x.out := by
  let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
  show Hull83.hullVal _ (Hull83.hullMap id (tpE Hc A I hI s) x) = _
  rw [Hull83.hullVal_hullMap]
  rfl

/-- The support embeddings are compatible along inclusions of supports
(`infra_83_bundleOf_placeSucc`). -/
theorem Es_compat (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    {s t : OCol83.Idx I} (hst : s.1 ⊆ t.1) (x : HullK Hc s.1.card.pred) :
    Es Hc A I hI t (Hull83.hullMap (Prod.map (placeSucc hst s.2 t.2) id)
      (tp Hc _ _ (placeSucc hst s.2 t.2)) x) = Es Hc A I hI s x := by
  let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
  have hb : Hull83.bundleOf (A.seq I hI) t.1 (card_succ_pred t) ∘ (id ∘ Prod.map (placeSucc hst s.2 t.2) id) =
      Hull83.bundleOf (A.seq I hI) s.1 (card_succ_pred s) ∘ id :=
    funext fun p => infra_83_bundleOf_placeSucc (A.seq I hI) hst s.2 t.2 _ _ p
  have h'' : Hull83.tpCode (L := SL.L) (wit Hc s.1.card.pred).v =
      Hull83.tpCode (Hull83.bundleOf (A.seq I hI) t.1 (card_succ_pred t) ∘
        (id ∘ Prod.map (placeSucc hst s.2 t.2) id)) := by
    rw [hb]; exact tpE Hc A I hI s
  show Hull83.hullVal _ (Hull83.hullMap id (tpE Hc A I hI t) (Hull83.hullMap _ (tp Hc _ _ (placeSucc hst s.2 t.2)) x)) =
    Hull83.hullVal _ (Hull83.hullMap id (tpE Hc A I hI s) x)
  rw [Hull83.hullMap_comp _ _ _ _ h'', Hull83.hullVal_hullMap, Hull83.hullVal_hullMap, hb]

variable {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))

theorem occ_desc (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (v : S.Vertex) :
    ∃ g : ((W.template.present (Ch Hc 1 I)).obj v).carrier → A.EH I hI, ∀ (s : OCol83.Idx I) y,
      g ((W.template.onOrder (chι Hc 1 I s)).onVertex v y) = Es Hc A I hI s (ocL Hc _ v y) :=
  OCol83.template_desc W.template SL.fs (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v
    (fun s y => Es Hc A I hI s (ocL Hc _ v y)) (fun {s t} hst y => by
      show Es Hc A I hI t (ocL Hc _ v ((W.template.onOrder (hG Hc 1 (placeSucc hst s.2 t.2))).onVertex v y)) = _
      rw [ocL_map, Es_compat])

/-- **The occurrences of `Y_I` in the evaluation `EH`** (3346, 3364): an occurrence `⟨v, y⟩`,
`y = eY(ρ)` with `ρ = F(ι_s)(ρ₀)` over a finite support `s`, goes to the chart evaluation of the
representative of `ρ₀`, read in `EH` on the bundle of the distinguished sequence on `s`. -/
noncomputable def occo (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) :
    Occurrence K S (W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)) → A.EH I hI :=
  fun y => (occ_desc Hc A I hI y.1).choose ((eYo Hc A N I hI y.1).symm y.2)

theorem occo_spec (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (v : S.Vertex) (s : OCol83.Idx I) (ρ : ((W.template.present (G Hc 1 s.1.card.pred)).obj v).carrier)
    (y : ((W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)).obj v).carrier)
    (hy : (eYo Hc A N I hI v).symm y = (W.template.onOrder (chι Hc 1 I s)).onVertex v ρ) :
    occo Hc A N I hI ⟨v, y⟩ = Es Hc A I hI s (ocL Hc _ v ρ) := by
  show (occ_desc Hc A I hI v).choose _ = _
  rw [hy]
  exact (occ_desc Hc A I hI v).choose_spec s ρ

/-- English (Lemma 8.3 proof): 3346 "Expand a sample by sorts for the orders and charts, chart evaluation maps, the inclusions, and the mark"; 3364 "The evaluation and representation functions give both directions of generation: ... Y_H ≃ F(Z_H)". The occurrences of `Y_I = N.pres Z_I` embed injectively in the evaluation `A.EH` (each element is a label at chart-`Z` positions, sent to the chart evaluation of the evaluated chart positions, which match `Z_I ≃o Z_H` through `A.evaluates`), and the vertex `K`-structures are the reducts along `SL.red`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): stated for the constructed map `occo`
(instead of an existential), since the mark and retraction leaves (`infra_83_eval_mark_general`,
`infra_83_eval_ret_general`) are statements about this particular map. -/
theorem infra_83_eval_occ_general :
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), Function.Injective (occo Hc A N I hI)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ v {n} (fn : K.τ.Functions n)
        (xs : Fin n → ((W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)).obj v).carrier),
        occo Hc A N I hI ⟨v, Language.Structure.funMap fn xs⟩ =
          @Language.Structure.funMap SL.L _ (A.lstr I hI) _ ((SL.red v).onFunction fn)
            (fun i => occo Hc A N I hI ⟨v, xs i⟩)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ v {n} (rl : K.τ.Relations n)
        (xs : Fin n → ((W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)).obj v).carrier),
        Language.Structure.RelMap rl xs ↔
          @Language.Structure.RelMap SL.L _ (A.lstr I hI) _ ((SL.red v).onRelation rl)
            (fun i => occo Hc A N I hI ⟨v, xs i⟩)) := by
  classical
  let F := W.template
  have cov := fun (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex) =>
    OCol83.template_cover F SL.fs (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v
  have com := fun (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex) {n : ℕ} =>
    OCol83.template_common (n := n) F SL.fs (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v
  refine ⟨fun I _ _ _ hI => ?_, fun I _ _ _ hI v n fn xs => ?_, fun I _ _ _ hI v n rl xs => ?_⟩
  · let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
    rintro ⟨v, y⟩ ⟨w, y'⟩ hyy
    obtain ⟨s, ρ, hρ⟩ := cov I v ((eYo Hc A N I hI v).symm y)
    obtain ⟨s', ρ', hρ'⟩ := cov I w ((eYo Hc A N I hI w).symm y')
    let U := OCol83.up s s'
    have h1 : s.1 ⊆ U.1 := Finset.subset_union_left
    have h2 : s'.1 ⊆ U.1 := Finset.subset_union_right
    have e1 := (OCol83.template_lift F (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v h1 ρ).trans hρ
    have e2 := (OCol83.template_lift F (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I w h2 ρ').trans hρ'
    rw [occo_spec Hc A N I hI v U _ y e1.symm, occo_spec Hc A N I hI w U _ y' e2.symm] at hyy
    have h3 := (ocL_spec Hc _).2.1 _ _ _ _ ((Es Hc A I hI U).injective hyy)
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj h3
    have h5 := e1.symm.trans ((congrArg ((W.template.onOrder (chι Hc 1 I U)).onVertex v)
      (eq_of_heq h4)).trans e2)
    rw [(eYo Hc A N I hI v).symm.injective h5]
  · let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
    obtain ⟨U, ρs, hρs⟩ := com I v (fun i => (eYo Hc A N I hI v).symm (xs i))
    have hx : (eYo Hc A N I hI v).symm (Language.Structure.funMap fn xs) =
        (W.template.onOrder (chι Hc 1 I U)).onVertex v (Language.Structure.funMap fn ρs) := by
      rw [Language.Equiv.map_fun, Language.Embedding.map_fun]
      congr 1
      funext i
      exact (hρs i).symm
    rw [occo_spec Hc A N I hI v U _ _ hx, (ocL_spec Hc _).2.2.1, Language.Embedding.map_fun]
    congr 1
    funext i
    exact (occo_spec Hc A N I hI v U _ _ (hρs i).symm).symm
  · let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
    obtain ⟨U, ρs, hρs⟩ := com I v (fun i => (eYo Hc A N I hI v).symm (xs i))
    have hx : (eYo Hc A N I hI v).symm ∘ xs = (W.template.onOrder (chι Hc 1 I U)).onVertex v ∘ ρs :=
      funext fun i => (hρs i).symm
    rw [← (eYo Hc A N I hI v).symm.map_rel, hx, Language.Embedding.map_rel, (ocL_spec Hc _).2.2.2,
      ← (Es Hc A I hI U).map_rel]
    have : (fun i => occo Hc A N I hI ⟨v, xs i⟩) = (Es Hc A I hI U) ∘ (fun i => ocL Hc _ v (ρs i)) :=
      funext fun i => occo_spec Hc A N I hI v U _ _ (hρs i).symm
    rw [this]

end Charts83G
end AEC
end

/-! ### From infra_83_eval_small_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the values of F^b on finite suborders are bounded.
-/


namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Bounded values on finite suborders** (proof of Lemma 8.3: 3339 "a fixed set-sized finitary
term template F^b"; 3388 "Choose nested bounded lists exhausting Y_H"; 3363 "a sufficiently closed
input size λ"): for `#I` in the evaluation class, the values of `F^b` on nonempty finite suborders
of `I` have their `Y`-vertices of size at most a common `κ < #I` (its chart orders are colimits of hulls of size at most
`|L| + ℵ₀`, `OCol83.card_col_le`, and the template of `C` has labels of size below `#I`, `hTL`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(the field `Template83G.smallF`). -/
theorem infra_83_eval_small_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc) :
    ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
      ∃ κ < #I, ∀ (s : Finset I) [Nonempty {x // x ∈ s}] (v : S.Vertex),
      #(((FbT Hc).present {x // x ∈ s}).obj (Sum.inr v)).carrier ≤ κ := by
  classical
  intro I _ _ _ hI
  obtain ⟨hω, hL, hLab⟩ := A.hTL _ hI
  have : Fintype S.Vertex := @Fintype.ofFinite _ S.vertexFinite
  let κL : Cardinal.{u} := Finset.univ.sup fun v => #(SL.fs.Lab v)
  have hκL : κL < #I := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le hω)).2 fun v _ => hLab v
  refine ⟨max κL (max ℵ₀ SL.L.card), max_lt hκL (max_lt hω hL), fun s _ v => ?_⟩
  let C := Ch Hc 1 {x // x ∈ s}
  let κ : Cardinal.{u} := max ℵ₀ SL.L.card
  have hκ0 : ℵ₀ ≤ κ := le_max_left _ _
  -- the chart order `Z_s` on a finite suborder: finitely many finite supports, hulls of size `≤ κ`
  have hC : #C ≤ κ := by
    refine (OCol83.card_col_le (OCol83.phiH (hG Hc 1) {x // x ∈ s})
      (OCol83.phiH_comp (hG Hc 1) (hG_comp Hc 1) {x // x ∈ s}) κ
      (fun t => charts83_G_card_le Hc 1 _ κ hκ0 (le_max_right _ _))).trans ?_
    exact (mul_le_mul' Cardinal.mk_le_aleph0 le_rfl).trans (Cardinal.aleph0_mul_eq hκ0).le
  -- a value is a label applied to a finite increasing list of positions in `Z_s`
  have hinj : Function.Injective
      (fun t : SupportTerm (SL.fs.Lab v) (SL.fs.arity v) C => (t.label, List.ofFn t.pos)) := by
    rintro ⟨l, p, hp⟩ ⟨l', p', hp'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have := List.ofFn_injective h2
    subst this
    rfl
  have hY : #((W.template.present C).obj v).carrier ≤
      #(SupportTerm (SL.fs.Lab v) (SL.fs.arity v) C) :=
    Cardinal.mk_le_of_surjective (SL.fs.realize_surjective (I := C) v)
  show #((W.template.present C).obj v).carrier ≤ max κL κ
  refine hY.trans ((Cardinal.mk_le_of_injective hinj).trans ?_)
  have hv : #(SL.fs.Lab v) ≤ κL := Finset.le_sup (f := fun v => #(SL.fs.Lab v)) (Finset.mem_univ v)
  · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    refine (Cardinal.mul_le_max _ _).trans (max_le (max_le (hv.trans (le_max_left _ _)) ?_) ?_)
    · exact (Cardinal.mk_list_le_max C).trans (max_le hκ0 hC) |>.trans (le_max_right _ _)
    · exact hκ0.trans (le_max_right _ _)

end Charts83G
end AEC
end

/-! ### From infra_83_eval_wit_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the vertex LS witness covers of the evaluated maps.
-/


namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof): 3368 "The vertex LS witnesses prove X_H → Y_H → L_H componentwise strong over X_H → L_H. They also prove this for maps induced by order embeddings of H, including mixed sizes. Each witness model is an isomorphic copy of its sample model, and the full component map is a directed union of these strong maps"; 3352-3354.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`).
Proof: the finite levels `F(G_k)` over the finite supports of `I` cover each value
(`OCol83.template_level_cover`, shared with `OCol83.template_glue_strong`), and on each level the
map is a composite of strong maps (the transports are strong, `F` of an order map is strong). -/
theorem infra_83_eval_wit_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))
     :
    (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ v, StrongCover83 ((inclo Hc A N I hI).onVertex v)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ v, StrongCover83 ((toLo Hc A N I hI).onVertex v)) ∧
      (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J) (hI : #I ∈ A.T) (hJ : #J ∈ A.T), ∀ v,
        StrongCover83 (((eYo Hc A N J hJ v).toEmbedding.comp (((FbT Hc).onOrder f).onVertex (Sum.inr v))).comp
          (eYo Hc A N I hI v).symm.toEmbedding)) := by
  classical
  refine ⟨fun I _ _ _ hI v => ?_, fun I _ _ _ hI v => ?_, fun I J _ _ _ _ _ _ f hI hJ v => ?_⟩
  · unfold StrongCover83
    refine OCol83.template_level_cover W.template SL.fs (hG Hc 0) (hG_id Hc 0) (hG_comp Hc 0) I v
      (eXo Hc A N I hI v) _ (fun s => ?_)
    have e : ((inclo Hc A N I hI).onVertex v).comp ((eXo Hc A N I hI v).toEmbedding.comp
        ((W.template.onOrder (chι Hc 0 I s)).onVertex v)) =
        (eYo Hc A N I hI v).toEmbedding.comp (((XY Hc).ι I v).comp
          ((W.template.onOrder (chι Hc 0 I s)).onVertex v)) := by
      ext y
      simp [inclo]
    rw [e]
    exact K.strong_trans _ _
      (K.strong_trans _ _ ((W.template.onOrder _).onVertex_strong v) ((XY Hc).ι_strong I v))
      (strong_equiv83 ((W.template.present _).inK v) _)
  · unfold StrongCover83
    refine OCol83.template_level_cover W.template SL.fs (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v
      (eYo Hc A N I hI v) _ (fun s => ?_)
    have e : ((toLo Hc A N I hI).onVertex v).comp ((eYo Hc A N I hI v).toEmbedding.comp
        ((W.template.onOrder (chι Hc 1 I s)).onVertex v)) =
        (eLo Hc A N I hI v).toEmbedding.comp (((XY Hc).lam I v).comp
          ((W.template.onOrder (chι Hc 1 I s)).onVertex v)) := by
      ext y
      simp [toLo]
    rw [e]
    exact K.strong_trans _ _
      (K.strong_trans _ _ ((W.template.onOrder _).onVertex_strong v) ((XY Hc).lam_strong I v))
      (strong_equiv83 ((W.template.present _).inK v) _)
  · unfold StrongCover83
    refine OCol83.template_level_cover W.template SL.fs (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v
      (eYo Hc A N I hI v) _ (fun s => ?_)
    have e : ((((eYo Hc A N J hJ v).toEmbedding.comp (((FbT Hc).onOrder f).onVertex (Sum.inr v))).comp
        (eYo Hc A N I hI v).symm.toEmbedding)).comp ((eYo Hc A N I hI v).toEmbedding.comp
        ((W.template.onOrder (chι Hc 1 I s)).onVertex v)) =
        (eYo Hc A N J hJ v).toEmbedding.comp (((W.template.onOrder (chMap Hc 1 f)).onVertex v).comp
          ((W.template.onOrder (chι Hc 1 I s)).onVertex v)) := by
      ext y
      show eYo Hc A N J hJ v (((FbT Hc).onOrder f).onVertex (Sum.inr v) ((eYo Hc A N I hI v).symm
        (eYo Hc A N I hI v ((W.template.onOrder (chι Hc 1 I s)).onVertex v y)))) = _
      rw [Language.Equiv.symm_apply_apply]
      rfl
    rw [e]
    exact K.strong_trans _ _
      (K.strong_trans _ _ ((W.template.onOrder _).onVertex_strong v)
        ((W.template.onOrder _).onVertex_strong v))
      (strong_equiv83 ((W.template.present _).inK v) _)

end Charts83G
end AEC
end

/-! ### From infra_83_eval_dd_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the distinguished data are carried by the evaluated maps.
-/


namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof): 3301 "C is a working scheme whose arrows are precisely the componentwise strong embeddings preserving its specified maps and distinguished data"; Definition 5.2(2) "Fixed distinguished data are included in this request". The inclusion, `Y_H → L_H` and the transported `F^b(f)` carry the distinguished data (they are term-defined, and the data are named in the template language).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): takes the standing assumption 3301 "C is a
working scheme whose arrows are precisely the componentwise strong embeddings preserving its
specified maps and distinguished data" (`Section8Arrows W DD`, already a hypothesis of
`infra_83_eval_template_general`); without it `DD` is unrelated to the arrows and the clauses are
false in general.
Proved from `infra_83_eval_dd_incl_general` and `infra_83_eval_dd_maps_general`. -/
theorem infra_83_eval_dd_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    (harr : Section8Arrows W DD) (hSL : DDFixedAt DD SL.pres SL.ft) :
    (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), DD.Preserves (inclo Hc A SL.pres I hI)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), DD.Preserves (toLo Hc A SL.pres I hI)) ∧
      (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J) (hI : #I ∈ A.T) (hJ : #J ∈ A.T),
        ∃ σ : DD.idx (Xo Hc A SL.pres I hI) ≃ DD.idx (Xo Hc A SL.pres J hJ), ∀ i, DD.lab _ (σ i) = DD.lab _ i ∧
          (⟨(DD.dat _ i).1, eXo Hc A SL.pres J hJ _ (((FbT Hc).onOrder f).onVertex (Sum.inl _)
            ((eXo Hc A SL.pres I hI _).symm (DD.dat _ i).2))⟩ : Occurrence K S _) = DD.dat _ (σ i)) ∧
      (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J) (hI : #I ∈ A.T) (hJ : #J ∈ A.T),
        ∃ σ : DD.idx (Yo Hc A SL.pres I hI) ≃ DD.idx (Yo Hc A SL.pres J hJ), ∀ i, DD.lab _ (σ i) = DD.lab _ i ∧
          (⟨(DD.dat _ i).1, eYo Hc A SL.pres J hJ _ (((FbT Hc).onOrder f).onVertex (Sum.inr _)
            ((eYo Hc A SL.pres I hI _).symm (DD.dat _ i).2))⟩ : Occurrence K S _) = DD.dat _ (σ i)) := by
  obtain ⟨h1, h2⟩ := infra_83_eval_dd_incl_general Hc A harr hSL
  obtain ⟨h3, h4⟩ := infra_83_eval_dd_maps_general (DD := DD) Hc A SL.pres harr
  exact ⟨h1, h2, h3, h4⟩

end Charts83G
end AEC
end

/-! ### From infra_83_eval_mark_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the mark of Y_H, carried by the order maps and named by closed terms.
-/


namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL)

/-- The designated mark entry `j` as an element of the hull of level `k`. -/
noncomputable def kap (k : ℕ) (j : Fin P.n) : HullK Hc k :=
  Language.Structure.funMap (SL.markC j) (fun i : Fin 0 => i.elim0)

theorem kap_hullMap {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (j : Fin P.n) :
    Hull83.hullMap (Prod.map e id) (tp Hc k l e) (kap Hc k j) = kap Hc l j := by
  rw [← Hull83.hullMapEmb_apply, kap, (Hull83.hullMapEmb _ _).map_fun, kap]
  exact congrArg _ (Subsingleton.elim _ _)

/-- **The designated mark entries lie in every hull** (3354 "Designated entries"; 3365
"Representation equalities concern fixed finite tuples of terms and therefore hold in actual
homogeneous samples"): in the expanded witness sample of level `k` the constant `markC j` names
a mark occurrence, whose `Z`-representation positions are hull chart positions. -/
theorem level_mark (k : ℕ) (j : Fin P.n) :
    ∃ (w : S.Vertex) (ρ : ((W.template.present (G Hc 1 k)).obj w).carrier), ocL Hc k w ρ = kap Hc k j := by
  classical
  obtain ⟨μ, -, Sm, occ, hocc, -, -, -, -, -, -, ⟨cJ, cZ, cL, iJ, iZ, iL, hLJ, c0, c1, c2, l0, l1,
    l2, ev0, ev1, -, -, rZ, rL⟩, -, -, hmC, -⟩ := SL.expands _ (wit Hc k).mem
  set o := Sm.M.b ((Sm.M.realEq.trans (P.arity Sm.M.hμ Sm.M.X)).symm j)
  have hTh : Hull83.hullVal (wit Hc k).v (kap Hc k j) = occ o := by
    rw [← Hull83.hullEmb_apply, kap, (Hull83.hullEmb (wit Hc k).v).map_fun, ← hmC j]
    exact congrArg _ (Subsingleton.elim _ _)
  obtain ⟨t, -, hco, -, hreal⟩ := rZ o.1 o.2
  have hd : ∀ a : Fin (SL.fs.arity o.1 t.label), Hull83.hullVal (wit Hc k).v
      (Language.Structure.funMap (SL.coord 1 a) ![kap Hc k j]) = cZ (t.pos a) := by
    intro a
    rw [← Hull83.hullEmb_apply, (Hull83.hullEmb (wit Hc k).v).map_fun, ← hco a]
    congr 1
    funext i
    fin_cases i
    exact hTh
  let c : Fin (SL.fs.arity o.1 t.label) → G Hc 1 k := fun a =>
    ⟨Language.Structure.funMap (SL.coord 1 a) ![kap Hc k j],
      ⟨(c1 _).2 ⟨t.pos a, (hd a).symm⟩, fun h => absurd h (by decide)⟩⟩
  have hc : StrictMono c := fun a b hab => by
    show SL.LtK 1 (hv Hc (c a)) (hv Hc (c b))
    unfold SampleLangData83G.LtK
    rw [show hv Hc (c a) = cZ (t.pos a) from hd a, show hv Hc (c b) = cZ (t.pos b) from hd b]
    exact (l1 _ _).2 (t.increasing hab)
  refine ⟨o.1, SL.fs.realize o.1 ⟨t.label, c, hc⟩, ?_⟩
  apply Hull83.hullVal_injective (wit Hc k).v
  rw [(ocL_spec Hc k).1, hTh, ← Hull83.hullEmb_apply, (Hull83.hullEmb (wit Hc k).v).map_fun]
  have e : (Hull83.hullEmb (wit Hc k).v) ∘ (fun a => (c a).1) = cZ ∘ t.pos := funext hd
  rw [e, ev1 o.1 t.label t.pos t.increasing, hreal, Language.Equiv.apply_symm_apply]

variable (A : EvalCol83G SL Hc)

/-- The designated mark entry `j` in the evaluation. -/
noncomputable def kapE (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (j : Fin P.n) : A.EH I hI :=
  @Language.Structure.funMap SL.L _ (A.lstr I hI) 0 (SL.markC j) (fun i : Fin 0 => i.elim0)

theorem Es_kap (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (s : OCol83.Idx I) (j : Fin P.n) : Es Hc A I hI s (kap Hc _ j) = kapE Hc A I hI j := by
  let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
  rw [kap, (Es Hc A I hI s).map_fun, kapE]
  exact congrArg _ (Subsingleton.elim _ _)

variable {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))

/-- The order maps of the charts on supports (`OCol83.colMap_iota`), read on `F` (any chart kind
`t`). -/
theorem chMap_chι {t : Fin 3} {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
    (f : I ↪o J) (u : OCol83.Idx I) (v : S.Vertex) ρ :
    (W.template.onOrder (chMap Hc t f)).onVertex v ((W.template.onOrder (chι Hc t I u)).onVertex v ρ) =
      (W.template.onOrder (chι Hc t J (imageIndex f u))).onVertex v
        ((W.template.onOrder (hG Hc t (indexCast f u))).onVertex v ρ) := by
  rw [← W.template.onOrder_comp, ← W.template.onOrder_comp]
  rfl

/-- The mark entry `j` of `Y_I`: the occurrence named by `markC j`. -/
theorem mark_exists (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (j : Fin P.n) : ∃ o, occo Hc A N I hI o = kapE Hc A I hI j := by
  let u : OCol83.Idx I := ⟨{Classical.arbitrary I}, Finset.singleton_nonempty _⟩
  obtain ⟨w, ρ, hρ⟩ := level_mark Hc u.1.card.pred j
  refine ⟨⟨w, eYo Hc A N I hI w ((W.template.onOrder (chι Hc 1 I u)).onVertex w ρ)⟩, ?_⟩
  rw [occo_spec Hc A N I hI w u ρ _ (Language.Equiv.symm_apply_apply _ _), hρ, Es_kap]

noncomputable def bo (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (k : ULift.{u} (Fin P.n)) : Occurrence K S (W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)) :=
  (mark_exists Hc A N I hI k.down).choose

theorem bo_spec (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (k : ULift.{u} (Fin P.n)) : occo Hc A N I hI (bo Hc A N I hI k) = kapE Hc A I hI k.down :=
  (mark_exists Hc A N I hI k.down).choose_spec

theorem bo_unique (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (k : ULift.{u} (Fin P.n)) o (h : occo Hc A N I hI o = kapE Hc A I hI k.down) :
    bo Hc A N I hI k = o :=
  (infra_83_eval_occ_general Hc A N).1 I hI ((bo_spec Hc A N I hI k).trans h.symm)

/-- English (Lemma 8.3 proof): 3346 "... the inclusions, and the mark"; 3354 "Designated entries
keep the necessary sorts nonempty"; 3309 "An arrow is a commuting pair of componentwise strong
embeddings taking the mark to the mark". The mark entry `j` of `Y_I` is the occurrence named by the
designated constant `markC j` (it lies in the term hull of every finite support: `level_mark`); the
order maps `F^b(f)` carry it to the mark entry `j` (`hmark`), and it lies in the value on every
nonempty finite suborder (`markSupp`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): about the constructed occurrence map
`occo` of `infra_83_eval_occ_general` instead of an arbitrary `occH` (for an arbitrary map the
statement is false).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `realEq` moved to the bounded-arity stage
(`infra_83_ba_mark_general`; 3372 "The mixed stationary prescription first shows that the mark in
Y_H realizes p_{X_H}").
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the clause "the mark relation of `EH` holds
exactly at the mark" is replaced by "the mark entries are the values of the designated constants"
(`markC`): `EH` may have elements outside every term hull, on which nothing controls the mark
relation, while the constants are what the later stages use (3354). -/
theorem infra_83_eval_mark_general :
    ∃ (bIdx : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), Type u)
      (b : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), bIdx I hI → Occurrence K S (W.asSystem (A.hT.1 hI) (Yo Hc A N I hI))),
      (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J) (hI : #I ∈ A.T) (hJ : #J ∈ A.T),
        ∃ σ : bIdx I hI ≃ bIdx J hJ, ∀ k,
          b J hJ (σ k) = ⟨(b I hI k).1, eYo Hc A N J hJ _
            (((FbT Hc).onOrder f).onVertex (Sum.inr _) ((eYo Hc A N I hI _).symm (b I hI k).2))⟩) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
        ∃ e : bIdx I hI ≃ Fin P.n, ∀ k, occo Hc A N I hI (b I hI k) =
          @Language.Structure.funMap SL.L _ (A.lstr I hI) 0 (SL.markC (e k)) (fun i : Fin 0 => i.elim0)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ k (s : Finset I), s.Nonempty →
        InSupp83 (FbT Hc) I s (Sum.inr (b I hI k).1) ((eYo Hc A N I hI _).symm (b I hI k).2)) := by
  classical
  refine ⟨fun _ _ _ _ _ => ULift.{u} (Fin P.n), bo Hc A N, ?_, fun I _ _ _ hI =>
    ⟨Equiv.ulift, fun k => bo_spec Hc A N I hI k⟩, ?_⟩
  · intro I J _ _ _ _ _ _ f hI hJ
    refine ⟨Equiv.refl _, fun k => bo_unique Hc A N J hJ k _ ?_⟩
    have hk := bo_spec Hc A N I hI k
    generalize bo Hc A N I hI k = o at hk ⊢
    obtain ⟨w, y⟩ := o
    obtain ⟨u, ρ, hρ⟩ := OCol83.template_cover W.template SL.fs (hG Hc 1) (hG_id Hc 1)
      (hG_comp Hc 1) I w ((eYo Hc A N I hI w).symm y)
    rw [occo_spec Hc A N I hI w u ρ y hρ.symm, ← Es_kap Hc A I hI u] at hk
    let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
    have hk' := (Es Hc A I hI u).injective hk
    refine (occo_spec Hc A N J hJ w (imageIndex f u)
      ((W.template.onOrder (hG Hc 1 (indexCast f u))).onVertex w ρ) _ ?_).trans ?_
    · refine ((eYo Hc A N J hJ w).symm_apply_apply _).trans ?_
      show (W.template.onOrder (chMap Hc 1 f)).onVertex w ((eYo Hc A N I hI w).symm y) = _
      rw [← hρ, chMap_chι]
    · rw [ocL_map, hk', kap_hullMap, Es_kap]
  · intro I _ _ _ hI k s hs
    let Is := {a // a ∈ s}
    have : Nonempty Is := ⟨⟨hs.choose, hs.choose_spec⟩⟩
    let u : OCol83.Idx Is := ⟨Finset.univ, Finset.univ_nonempty⟩
    obtain ⟨w, ρ, hρ⟩ := level_mark Hc u.1.card.pred k.down
    let x := (W.template.onOrder (chι Hc 1 Is u)).onVertex w ρ
    let y := eYo Hc A N I hI w ((W.template.onOrder (chMap Hc 1 (OrderEmbedding.subtype (· ∈ s)))).onVertex w x)
    have hb : bo Hc A N I hI k = ⟨w, y⟩ := by
      refine bo_unique Hc A N I hI k _ ((occo_spec Hc A N I hI w
        (imageIndex (OrderEmbedding.subtype (· ∈ s)) u)
        ((W.template.onOrder (hG Hc 1 (indexCast (OrderEmbedding.subtype (· ∈ s)) u))).onVertex w ρ)
        _ ((Language.Equiv.symm_apply_apply _ _).trans (chMap_chι Hc _ u w ρ))).trans ?_)
      rw [ocL_map, hρ, kap_hullMap, Es_kap]
    show InSupp83 (FbT Hc) I s (Sum.inr (bo Hc A N I hI k).1) ((eYo Hc A N I hI _).symm (bo Hc A N I hI k).2)
    rw [hb]
    exact ⟨‹_›, x, (Language.Equiv.symm_apply_apply _ _).symm⟩

end Charts83G
end AEC
end

/-! ### From infra_83_eval_ret_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the retractions of the evaluation and their supports.
-/


namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

section Pieces

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL)

/-- **Both chart representations of a hull element of `X`** (3347 "For each element of a chart
choose a representing label and its finite list of positions"; 3365 "Representation equalities
concern fixed finite tuples of terms and therefore hold in actual homogeneous samples"): a hull
element naming an occurrence of `X` at vertex `v` is the `X`-chart evaluation of hull `J`-positions
and the `Y`-chart evaluation of hull `Z`-positions. -/
theorem level_rep (k : ℕ) (v : S.Vertex) (h : HullK Hc k)
    (hvt : Language.Structure.RelMap (SL.vtx v) ![Hull83.hullVal (wit Hc k).v h])
    (hX : Language.Structure.RelMap SL.isX ![Hull83.hullVal (wit Hc k).v h]) :
    ∃ (l : SL.fs.Lab v) (g : Fin (SL.fs.arity v l) → G Hc 0 k) (hg : StrictMono g)
      (l' : SL.fs.Lab v) (g' : Fin (SL.fs.arity v l') → G Hc 1 k) (hg' : StrictMono g'),
      Language.Structure.funMap (SL.evalFn 0 v l) (fun a => (g a).1) = h ∧
      Language.Structure.funMap (SL.evalFn 1 v l') (fun a => (g' a).1) = h := by
  classical
  obtain ⟨μ, -, Sm, occ, hocc, -, -, -, -, -, -, ⟨cJ, cZ, cL, iJ, iZ, iL, hLJ, c0, c1, c2, l0, l1,
    l2, ev0, ev1, hXd, rX, rZ, rL⟩, -, -, -, hvtx⟩ := SL.expands _ (wit Hc k).mem
  obtain ⟨y, hy⟩ := (hvtx v _).1 hvt
  obtain ⟨w, x, hx⟩ := (hXd _).1 hX
  obtain ⟨rfl, -⟩ := Sigma.mk.inj (hocc (hy.symm.trans hx))
  obtain ⟨t, -, hco, -, hreal⟩ := rX v x
  obtain ⟨t', -, hco', -, hreal'⟩ := rZ v (Sm.M.incl.onVertex v x)
  have hd : ∀ a : Fin (SL.fs.arity v t.label), Hull83.hullVal (wit Hc k).v
      (Language.Structure.funMap (SL.coord 0 a) ![h]) = cJ (t.pos a) := by
    intro a
    rw [← fun_hv Hc, ← hco a]
    congr 1
    funext i
    fin_cases i
    exact hx
  have hd' : ∀ a : Fin (SL.fs.arity v t'.label), Hull83.hullVal (wit Hc k).v
      (Language.Structure.funMap (SL.coord 1 a) ![h]) = cZ (t'.pos a) := by
    intro a
    rw [← fun_hv Hc, ← hco' a]
    congr 1
    funext i
    fin_cases i
    exact hx
  let g : Fin (SL.fs.arity v t.label) → G Hc 0 k := fun a =>
    ⟨Language.Structure.funMap (SL.coord 0 a) ![h],
      ⟨(c0 _).2 ⟨t.pos a, (hd a).symm⟩, fun h => absurd h (by decide)⟩⟩
  let g' : Fin (SL.fs.arity v t'.label) → G Hc 1 k := fun a =>
    ⟨Language.Structure.funMap (SL.coord 1 a) ![h],
      ⟨(c1 _).2 ⟨t'.pos a, (hd' a).symm⟩, fun h => absurd h (by decide)⟩⟩
  have hg : StrictMono g := fun a b hab => by
    show SL.LtK 0 (hv Hc (g a)) (hv Hc (g b))
    unfold SampleLangData83G.LtK
    rw [show hv Hc (g a) = cJ (t.pos a) from hd a, show hv Hc (g b) = cJ (t.pos b) from hd b]
    exact (l0 _ _).2 (t.increasing hab)
  have hg' : StrictMono g' := fun a b hab => by
    show SL.LtK 1 (hv Hc (g' a)) (hv Hc (g' b))
    unfold SampleLangData83G.LtK
    rw [show hv Hc (g' a) = cZ (t'.pos a) from hd' a, show hv Hc (g' b) = cZ (t'.pos b) from hd' b]
    exact (l1 _ _).2 (t'.increasing hab)
  refine ⟨t.label, g, hg, t'.label, g', hg', ?_, ?_⟩
  · apply Hull83.hullVal_injective (wit Hc k).v
    rw [← fun_hv Hc]
    have e : (fun a => Hull83.hullVal (wit Hc k).v (g a).1) = cJ ∘ t.pos := funext hd
    rw [e, ev0 v t.label t.pos t.increasing, hreal, Language.Equiv.apply_symm_apply, hx]
  · apply Hull83.hullVal_injective (wit Hc k).v
    rw [← fun_hv Hc]
    have e : (fun a => Hull83.hullVal (wit Hc k).v (g' a).1) = cZ ∘ t'.pos := funext hd'
    rw [e, ev1 v t'.label t'.pos t'.increasing, hreal', Language.Equiv.apply_symm_apply, hx]

/-- The retraction-index entry at position `a` of the hull of level `k`. -/
noncomputable def rv (k : ℕ) (a : Fin (k + 1)) : HullK Hc k :=
  Quotient.mk _ (Language.Term.var (a, SL.retSlot))

/-- The hull element `r_i(ρ)` (3348 "an evaluation function for a family r_i: Y → X"). -/
noncomputable def retH (k : ℕ) (a : Fin (k + 1)) (v : S.Vertex)
    (ρ : ((W.template.present (G Hc 1 k)).obj v).carrier) : HullK Hc k :=
  Language.Structure.funMap (SL.retFn v) ![rv Hc k a, ocL Hc k v ρ]

/-- **`r_i(ρ)` names an occurrence of `X` at vertex `v`** (3348; 3361 "a sequence of distinct
retraction indices"): the `retSlot` entries of the witness bundle are retraction indices
(`slotθ`), and `retFn` at a retraction index sends `Y` into `X`. -/
theorem retH_rel (k : ℕ) (a : Fin (k + 1)) (v : S.Vertex)
    (ρ : ((W.template.present (G Hc 1 k)).obj v).carrier) :
    Language.Structure.RelMap (SL.vtx v) ![Hull83.hullVal (wit Hc k).v (retH Hc k a v ρ)] ∧
      Language.Structure.RelMap SL.isX ![Hull83.hullVal (wit Hc k).v (retH Hc k a v ρ)] := by
  classical
  obtain ⟨μ, -, Sm, occ, hocc, -, -, -, -, -, -, ⟨cJ, cZ, cL, iJ, iZ, iL, hLJ, c0, c1, c2, l0, l1,
    l2, ev0, ev1, hXd, rX, rZ, rL⟩, -, ⟨AR, ix, -, hret, hisR⟩, -, hvtx⟩ := SL.expands _ (wit Hc k).mem
  obtain ⟨⟨l1', g1, hg1⟩, rfl⟩ := SL.fs.realize_surjective v ρ
  have hz : ∀ g : G Hc 1 k, ∃ z, cZ z = hv Hc g := fun g => (c1 _).1 g.2.1
  choose z hz using hz
  have hzm : StrictMono (z ∘ g1) := fun a b hab => (l1 _ _).1 (by
    show SL.LtK 1 (cZ (z (g1 a))) (cZ (z (g1 b)))
    rw [hz, hz]; exact hg1 hab)
  have hy : Hull83.hullVal (wit Hc k).v (ocL Hc k v (SL.fs.realize v ⟨l1', g1, hg1⟩)) =
      occ ⟨v, Sm.eZ v (SL.fs.realize v ⟨l1', z ∘ g1, hzm⟩)⟩ := by
    rw [(ocL_spec Hc k).1, ← fun_hv Hc, ← ev1 v l1' _ hzm]
    congr 1
    funext a
    exact (hz (g1 a)).symm
  obtain ⟨i, hi⟩ := (hisR _).1 (((SL.realize_slotθ SL.retSlot ((wit Hc k).v (a, SL.retSlot))).1
    (Hull83.witB_realize Hc.hJ Hc.hθ k a SL.retSlot)).2.2.2 rfl)
  have hval : Hull83.hullVal (wit Hc k).v (retH Hc k a v (SL.fs.realize v ⟨l1', g1, hg1⟩)) =
      occ ⟨v, Sm.M.incl.onVertex v ((AR.retr i).onVertex v
        (Sm.eZ v (SL.fs.realize v ⟨l1', z ∘ g1, hzm⟩)))⟩ := by
    rw [retH, ← fun_hv Hc, ← hret i v]
    congr 1
    funext j
    fin_cases j
    · exact hi.symm
    · exact hy
  rw [hval]
  exact ⟨(hvtx v _).2 ⟨_, rfl⟩, (hXd _).2 ⟨v, _, rfl⟩⟩

/-- **The finite supports of a point given on a suborder** (helper; 3374 "Coordinate functions and
representations preserve finite support"): a point of `F(Ch_t s)` pushed to `F(Ch_t I)` comes
from one finite level over a support contained in `s`. -/
theorem supp_cover (t : Fin 3) (I : Type u) [LinearOrder I] [Nonempty I] (s : Finset I)
    [Nonempty {a // a ∈ s}] (v : S.Vertex)
    (y : ((W.template.present (Ch Hc t {a // a ∈ s})).obj v).carrier) :
    ∃ (U : OCol83.Idx I) (ρ : ((W.template.present (G Hc t U.1.card.pred)).obj v).carrier),
      U.1 ⊆ s ∧ (W.template.onOrder (chMap Hc t (OrderEmbedding.subtype (· ∈ s)))).onVertex v y =
        (W.template.onOrder (chι Hc t I U)).onVertex v ρ := by
  obtain ⟨u, ρ, rfl⟩ := OCol83.template_cover W.template SL.fs (hG Hc t) (hG_id Hc t) (hG_comp Hc t)
    {a // a ∈ s} v y
  refine ⟨imageIndex (OrderEmbedding.subtype (· ∈ s)) u, _, fun x hx => ?_, chMap_chι Hc _ u v ρ⟩
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
  exact a.2

/-- **A point over a support inside `s` lies in the value on `s`** (helper; converse of
`supp_cover`). -/
theorem supp_of_cover (t : Fin 3) (I : Type u) [LinearOrder I] [Nonempty I] (s : Finset I)
    (v : S.Vertex) (U : OCol83.Idx I) (hU : U.1 ⊆ s)
    (ρ : ((W.template.present (G Hc t U.1.card.pred)).obj v).carrier) :
    ∃ (_ : Nonempty {a // a ∈ s}) (y : ((W.template.present (Ch Hc t {a // a ∈ s})).obj v).carrier),
      (W.template.onOrder (chMap Hc t (OrderEmbedding.subtype (· ∈ s)))).onVertex v y =
        (W.template.onOrder (chι Hc t I U)).onVertex v ρ := by
  classical
  have hne : Nonempty {a // a ∈ s} := ⟨⟨U.2.choose, hU U.2.choose_spec⟩⟩
  refine ⟨hne, ?_⟩
  let U' : OCol83.Idx {a // a ∈ s} := ⟨U.1.subtype (· ∈ s), by
    obtain ⟨x, hx⟩ := U.2
    exact ⟨⟨x, hU hx⟩, Finset.mem_subtype.2 hx⟩⟩
  obtain ⟨U'', hU''⟩ : ∃ U'' : OCol83.Idx {a // a ∈ s},
      imageIndex (OrderEmbedding.subtype (· ∈ s)) U'' = U := by
    refine ⟨U', Subtype.ext (Finset.ext fun x => ?_)⟩
    simp only [imageIndex, Finset.mem_map, U', Finset.mem_subtype]
    exact ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hx => ⟨⟨x, hU hx⟩, hx, rfl⟩⟩
  subst hU''
  obtain ⟨⟨l, g, hg⟩, rfl⟩ := SL.fs.realize_surjective v ρ
  let e := indexCast (OrderEmbedding.subtype (· ∈ s)) U''
  let e' : Fin ((imageIndex (OrderEmbedding.subtype (· ∈ s)) U'').1.card.pred + 1) ↪o
      Fin (U''.1.card.pred + 1) :=
    (Fin.castOrderIso (congrArg (fun n : ℕ => n.pred + 1)
      (imageIndex_card (OrderEmbedding.subtype (· ∈ s)) U''))).toOrderEmbedding
  have hee : e'.trans e = idEmb := by
    ext a
    simp [e, e', indexCast, idEmb]
  have hinv : ∀ p, hG Hc t e (hG Hc t e' p) = p := fun p => by
    rw [← hG_comp, hee, hG_id]
  refine ⟨(W.template.onOrder (chι Hc t {a // a ∈ s} U'')).onVertex v
    (SL.fs.realize v ⟨l, hG Hc t e' ∘ g, (hG Hc t e').strictMono.comp hg⟩), ?_⟩
  rw [chMap_chι, SL.fs.realize_map]
  congr 2
  exact SupportTerm.ext rfl (heq_of_eq (funext fun a => hinv (g a)))

variable (A : EvalCol83G SL Hc)
variable {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))

theorem Es_rv (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (U : OCol83.Idx I) (a : Fin (U.1.card.pred + 1)) :
    Es Hc A I hI U (rv Hc _ a) =
      A.seq I hI (U.1.orderEmbOfFin (card_succ_pred U) a) SL.retSlot := by
  let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
  show Hull83.hullVal _ (Hull83.hullMap id (tpE Hc A I hI U) (rv Hc _ a)) = _
  rw [rv, Hull83.hullMap_mk, Hull83.hullVal_mk]
  rfl

/-- **`r_i` at one support** (3376 "The positions representing r_i(u) in J_H, for the λ
distinguished retraction indices, require only the additional index i"): for `i ∈ U` and a point
`ρ` of `Y` over `U`, the evaluation of `retFn` at the `i`-th retraction index is the occurrence of
the inclusion of a point of `X` over the same support `U`. -/
theorem ret_at (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
    (i : I) (v : S.Vertex) (U : OCol83.Idx I) (hiU : i ∈ U.1)
    (ρ : ((W.template.present (G Hc 1 U.1.card.pred)).obj v).carrier) :
    ∃ ρ0 : ((W.template.present (G Hc 0 U.1.card.pred)).obj v).carrier,
      occo Hc A N I hI ⟨v, (inclo Hc A N I hI).onVertex v
        (eXo Hc A N I hI v ((W.template.onOrder (chι Hc 0 I U)).onVertex v ρ0))⟩ =
        @Language.Structure.funMap SL.L _ (A.lstr I hI) 2 (SL.retFn v)
          ![A.seq I hI i SL.retSlot, occo Hc A N I hI ⟨v, eYo Hc A N I hI v
            ((W.template.onOrder (chι Hc 1 I U)).onVertex v ρ)⟩] := by
  classical
  let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
  let a : Fin (U.1.card.pred + 1) := (U.1.orderIsoOfFin (card_succ_pred U)).symm ⟨i, hiU⟩
  have ha : U.1.orderEmbOfFin (card_succ_pred U) a = i := by
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  obtain ⟨l, g, hg, l', g', hg', e0, e1⟩ := level_rep Hc _ v (retH Hc _ a v ρ)
    (retH_rel Hc _ a v ρ).1 (retH_rel Hc _ a v ρ).2
  refine ⟨SL.fs.realize v ⟨l, g, hg⟩, ?_⟩
  have hι : (XY Hc).ι I v ((W.template.onOrder (chι Hc 0 I U)).onVertex v (SL.fs.realize v ⟨l, g, hg⟩)) =
      (W.template.onOrder (chι Hc 1 I U)).onVertex v (SL.fs.realize v ⟨l', g', hg'⟩) := by
    refine (XY_spec Hc).1 I v _ _ ⟨U, l, g, hg, l', g', hg',
      (SL.fs.realize_map (chι Hc 0 I U) v ⟨l, g, hg⟩).symm,
      (SL.fs.realize_map (chι Hc 1 I U) v ⟨l', g', hg'⟩).symm, ?_⟩
    rw [fun_hv Hc, fun_hv Hc, e0, e1]
  have hincl : (inclo Hc A N I hI).onVertex v (eXo Hc A N I hI v
      ((W.template.onOrder (chι Hc 0 I U)).onVertex v (SL.fs.realize v ⟨l, g, hg⟩))) =
      eYo Hc A N I hI v ((W.template.onOrder (chι Hc 1 I U)).onVertex v
        (SL.fs.realize v ⟨l', g', hg'⟩)) := by
    simp only [inclo, Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding,
      Language.Equiv.symm_apply_apply]
    rw [hι]
  rw [hincl, occo_spec Hc A N I hI v U _ _ (Language.Equiv.symm_apply_apply _ _),
    occo_spec Hc A N I hI v U _ _ (Language.Equiv.symm_apply_apply _ _), (ocL_spec Hc _).1, e1,
    retH, (Es Hc A I hI U).map_fun]
  congr 1
  funext j
  fin_cases j
  · show Es Hc A I hI U (rv Hc _ a) = _
    rw [Es_rv, ha]
    rfl
  · rfl

end Pieces

/-- English (Lemma 8.3 proof): 3348 "Include a sort of retraction indices and an evaluation function for a family r_i: Y → X from Corollary 6.16"; 3376 "The positions representing r_i(u) in J_H, for the λ distinguished retraction indices, require only the additional index i". The retraction `r_i` at the `i`-th distinguished retraction index is the expansion's `retFn`, and it adds only `i` to the horizontal support.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): about the constructed occurrence map
`occo` of `infra_83_eval_occ_general` instead of an arbitrary `occH` (for an arbitrary map the
statement is false). -/
theorem infra_83_eval_ret_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ => IsPadded J)) :
    ∃ (ret : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), I → ∀ v,
        ((W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)).obj v).carrier → ((W.asSystem (A.hT.1 hI) (Xo Hc A N I hI)).obj v).carrier),
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ i v y,
        occo Hc A N I hI ⟨v, (inclo Hc A N I hI).onVertex v (ret I hI i v y)⟩ =
          @Language.Structure.funMap SL.L _ (A.lstr I hI) 2 (SL.retFn v)
            ![A.seq I hI i SL.retSlot, occo Hc A N I hI ⟨v, y⟩]) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ i v y (s : Finset I), InSupp83 (FbT Hc) I s (Sum.inr v) ((eYo Hc A N I hI v).symm y) →
        InSupp83 (FbT Hc) I (insert i s) (Sum.inl v) ((eXo Hc A N I hI v).symm (ret I hI i v y))) := by
  classical
  have ex : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) (i : I) v
      (y : ((W.asSystem (A.hT.1 hI) (Yo Hc A N I hI)).obj v).carrier),
      ∃ x, occo Hc A N I hI ⟨v, (inclo Hc A N I hI).onVertex v x⟩ =
        @Language.Structure.funMap SL.L _ (A.lstr I hI) 2 (SL.retFn v)
          ![A.seq I hI i SL.retSlot, occo Hc A N I hI ⟨v, y⟩] := by
    intro I _ _ _ hI i v y
    obtain ⟨u, ρ, hρ⟩ := OCol83.template_cover W.template SL.fs (hG Hc 1) (hG_id Hc 1)
      (hG_comp Hc 1) I v ((eYo Hc A N I hI v).symm y)
    let U : OCol83.Idx I := ⟨insert i u.1, Finset.insert_nonempty _ _⟩
    have hu : u.1 ⊆ U.1 := Finset.subset_insert _ _
    obtain ⟨ρ0, h0⟩ := ret_at Hc A N I hI i v U (Finset.mem_insert_self _ _)
      ((W.template.onOrder (OCol83.phiH (hG Hc 1) I hu)).onVertex v ρ)
    refine ⟨_, h0.trans ?_⟩
    rw [OCol83.template_lift W.template (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v hu ρ, hρ,
      Language.Equiv.apply_symm_apply]
  have uniq : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) v x x',
      occo Hc A N I hI ⟨v, (inclo Hc A N I hI).onVertex v x⟩ =
        occo Hc A N I hI ⟨v, (inclo Hc A N I hI).onVertex v x'⟩ → x = x' := by
    intro I _ _ _ hI v x x' h
    have h1 := (infra_83_eval_occ_general Hc A N).1 I hI h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h1
    exact ((inclo Hc A N I hI).onVertex v).injective h1
  refine ⟨fun I _ _ _ hI i v y => (ex I hI i v y).choose, fun I _ _ _ hI i v y =>
    (ex I hI i v y).choose_spec, fun I _ _ _ hI i v y s hs => ?_⟩
  obtain ⟨hne, y', hy'⟩ := hs
  obtain ⟨u, ρ, hus, hρ⟩ := supp_cover Hc 1 I s v y'
  let U : OCol83.Idx I := ⟨insert i u.1, Finset.insert_nonempty _ _⟩
  have hu : u.1 ⊆ U.1 := Finset.subset_insert _ _
  obtain ⟨ρ0, h0⟩ := ret_at Hc A N I hI i v U (Finset.mem_insert_self _ _)
    ((W.template.onOrder (OCol83.phiH (hG Hc 1) I hu)).onVertex v ρ)
  have hyU : eYo Hc A N I hI v ((W.template.onOrder (chι Hc 1 I U)).onVertex v
      ((W.template.onOrder (OCol83.phiH (hG Hc 1) I hu)).onVertex v ρ)) = y := by
    rw [OCol83.template_lift W.template (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v hu ρ, ← hρ]
    exact (congrArg (eYo Hc A N I hI v) hy').trans (Language.Equiv.apply_symm_apply _ _)
  rw [hyU] at h0
  have hx := uniq I hI v _ _ (h0.trans (ex I hI i v y).choose_spec.symm)
  show InSupp83 (FbT Hc) I (insert i s) (Sum.inl v) ((eXo Hc A N I hI v).symm (ex I hI i v y).choose)
  rw [← hx, Language.Equiv.symm_apply_apply]
  obtain ⟨hne', x', hx'⟩ := supp_of_cover Hc 0 I (insert i s) v U (Finset.insert_subset_insert _ hus) ρ0
  exact ⟨hne', x', hx'⟩

end Charts83G
end AEC
end
