module

public import AEC.Section8.Lemma83GeneralChartEls
public import AEC.Section8.Infra_83_s2
public import AEC.Section8.DDFixed
public import AEC.Section8.Lemma83GeneralStages
public import AEC.Section8.TiedAlongGeneral
public import AEC.Section8.Infra_83_s0
public import AEC.Section7.Infra_79s_s0_a
public import AEC.Section8.Infra_83_s1

@[expose] public section
/-! ### From infra_83_eval_chartlink_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the chart positions of J_H, W_H in the expansion, term-defined on their supports.
-/


namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof): 3374 "Coordinate functions and representations preserve finite support. Thus the positions representing u in J_H + W_H use a fixed finite number of indices per position"; 3377-3383 "The specified positions match those representing an actual tuple u_* ∈ Y ... Extend the partial matches to embeddings of the entire orders J_H, W_H into the respective sample orders ... The initial partial maps are order embeddings by the recorded comparisons". A chart position of `J_I` (resp. `W_I`) is a chart element of `A.EH`, in the chart order.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): stated for the constructed chart elements
`cH` (`Lemma83GeneralChartEls`) instead of arbitrary `cJH`, `cWH`, and with "the positions of an
element supported in `s` are terms over the bundle of `s`" instead of per-position support functions
(3374 "Coordinate functions and representations preserve finite support. Thus the positions
representing u in J_H + W_H use a fixed finite number of indices per position"; the paper never
claims canonical minimal supports). The `Z_H`-clause is dropped (3374 concerns `J_H + W_H`). The term clauses moved to `infra_83_eval_supp_general`. -/
theorem infra_83_eval_chartlink_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc) :
      ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T),
        (∀ a, @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 (SL.isChart 0) ![cH Hc A 0 I hI a]) ∧
        (∀ a, @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 (SL.isChart 2) ![cH Hc A 2 I hI a] ∧
          ¬ @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 (SL.isChart 0) ![cH Hc A 2 I hI a]) ∧
        (∀ a b, @Language.Structure.RelMap SL.L _ (A.lstr I hI) 2 (SL.chartLt 0)
          ![cH Hc A 0 I hI a, cH Hc A 0 I hI b] ↔ a < b) ∧
        (∀ a b, @Language.Structure.RelMap SL.L _ (A.lstr I hI) 2 (SL.chartLt 2)
          ![cH Hc A 2 I hI a, cH Hc A 2 I hI b] ↔ a < b) := by
  intro I _ _ _ hI
  let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
  have r1 : ∀ (t : Fin 3) (u : OCol83.Idx I) (p : G Hc t u.1.card.pred) (r : SL.L.Relations 1),
      Language.Structure.RelMap r ![cH Hc A t I hI (chι Hc t I u p)] ↔
        Language.Structure.RelMap r ![Hull83.hullVal (wit Hc u.1.card.pred).v p.1] :=
    fun t u p r => by
      rw [cH_spec]
      exact (emb_rel1 (Es Hc A I hI u) r p.1).trans
        (emb_rel1 (Hull83.hullEmb (wit Hc u.1.card.pred).v) r p.1).symm
  have r2 : ∀ (t : Fin 3) (a b : Ch Hc t I),
      Language.Structure.RelMap (SL.chartLt t) ![cH Hc A t I hI a, cH Hc A t I hI b] ↔ a < b := by
    intro t a b
    obtain ⟨u, p, rfl⟩ := chι_surj Hc t I a
    obtain ⟨u', q, rfl⟩ := chι_surj Hc t I b
    rw [← chι_lift Hc t I (w := OCol83.up u u') Finset.subset_union_left p,
      ← chι_lift Hc t I (w := OCol83.up u u') Finset.subset_union_right q,
      cH_spec, cH_spec, (chι Hc t I _).lt_iff_lt, lt_iff]
    exact (emb_rel2 (Es Hc A I hI _) _ _ _).trans (emb_rel2 (Hull83.hullEmb _) _ _ _).symm
  refine ⟨fun a => ?_, fun a => ?_, r2 0, r2 2⟩
  · obtain ⟨u, p, rfl⟩ := chι_surj Hc 0 I a
    exact (r1 0 u p _).2 p.2.1
  · obtain ⟨u, p, rfl⟩ := chι_surj Hc 2 I a
    exact ⟨(r1 2 u p _).2 p.2.1, fun h => p.2.2 rfl ((r1 2 u p _).1 h)⟩

end Charts83G
end AEC
end

/-! ### From infra_83_eval_supp_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: horizontal supports and representation equalities.
-/


namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A template element whose positions lie in a nonempty finite set `Q` is supported in `Q`. -/
theorem insupp_of_pos {K : AbstractElementaryClass.{u}} {T : SystemShape.{u}} {F : TermTemplate K T}
    (fs : F.FiniteSupport) {I : Type u} [LinearOrder I] [Nonempty I] (v : T.Vertex) (Q : Finset I)
    (hne : Q.Nonempty) (t : EMTerm (fs.Lab v) (fs.arity v) I) (hQ : ∀ a, t.pos a ∈ Q) :
    InSupp83 F I Q v (fs.realize v t) :=
  have : Nonempty {a // a ∈ Q} := hne.to_subtype
  ⟨this, fs.realize v ⟨t.label, fun a => ⟨t.pos a, hQ a⟩, fun _ _ h => t.increasing h⟩,
    fs.realize_map _ v _⟩

/-- A hull element over a level inside `s`, read in `EH`, is a term in the distinguished sequence
on `s` (3364, 3374; shared by `cH_term` and `infra_83_eval_rep_general`). -/
theorem Es_term {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) (s : Finset I)
    (U : OCol83.Idx I) (hU : U.1 ⊆ s) (x : HullK Hc U.1.card.pred) :
    ∃ τ : SL.L.Term ({a // a ∈ s} × Fin SL.r), Es Hc A I hI U x =
      @Language.Term.realize SL.L _ (A.lstr I hI) _ (fun q => A.seq I hI q.1.1 q.2) τ := by
  let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
  rw [Es_apply]
  refine ⟨x.out.relabel (fun ai => (⟨U.1.orderEmbOfFin (card_succ_pred U) ai.1,
    hU (Finset.orderEmbOfFin_mem _ _ _)⟩, ai.2)), ?_⟩
  rw [Language.Term.realize_relabel]
  rfl

/-- A chart element over a level inside `s` is a term in the distinguished sequence on `s`
(3374, 3364). -/
theorem cH_term {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc) (t : Fin 3)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) (s : Finset I)
    (U : OCol83.Idx I) (hU : U.1 ⊆ s) (p : G Hc t U.1.card.pred) :
    ∃ τ : SL.L.Term ({a // a ∈ s} × Fin SL.r), cH Hc A t I hI (chι Hc t I U p) =
      @Language.Term.realize SL.L _ (A.lstr I hI) _ (fun q => A.seq I hI q.1.1 q.2) τ := by
  rw [cH_spec]
  exact Es_term Hc A I hI s U hU p.1

/-- English (Lemma 8.3 proof): 3387 "Every term has finite arity"; 3364 "The evaluation and representation functions give both directions of generation"; 3366 "Representation equalities concern fixed finite tuples of terms"; 3374 "Coordinate functions and representations preserve finite support". Every element of `Y_I` has finite horizontal support, chart positions have finite supports, and an element supported in `s` is generated by chart positions supported in `s`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`
(a field group of `Template83G` for the evaluation `X_I = N.pres J_I`, `Y_I = N.pres Z_I`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): stated for the constructed chart elements
`cH` (`Lemma83GeneralChartEls`) instead of arbitrary `cJH`, `cWH`, and with "the positions of an
element supported in `s` are terms over the bundle of `s`" instead of per-position support functions
(3374 "Coordinate functions and representations preserve finite support. Thus the positions
representing u in J_H + W_H use a fixed finite number of indices per position"; the paper never
claims canonical minimal supports). The `Z_H`-clause is dropped (3374 concerns `J_H + W_H`). -/
theorem infra_83_eval_supp_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    {fs : W.template.FiniteSupport} (N : General.NaturalPresentation W fs (fun J _ => IsPadded J)) :
    (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ (y : Occurrence K S (W.asSystem (A.hT.1 hI) (Yo Hc A N I hI))),
        ∃ s : Finset I, InSupp83 (FbT Hc) I s (Sum.inr y.1) ((eYo Hc A N I hI y.1).symm y.2)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ v x (s : Finset I), InSupp83 (FbT Hc) I s (Sum.inl v) ((eXo Hc A N I hI v).symm x) →
        ∃ Q : Finset (Ch Hc 0 I), (∀ z ∈ Q, ∃ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
            cH Hc A 0 I hI z = @Language.Term.realize SL.L _ (A.lstr I hI) _ (fun p => A.seq I hI p.1.1 p.2) t) ∧
          InSupp83 W.template (Ch Hc 0 I) Q v ((eXo Hc A N I hI v).symm x)) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T), ∀ v y (s : Finset I), InSupp83 (FbT Hc) I s (Sum.inr v) ((eYo Hc A N I hI v).symm y) →
        ∃ Q : Finset (Ch Hc 0 I ⊕ₗ Ch Hc 2 I),
          (∀ z ∈ Q, ∃ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
            Sum.elim (cH Hc A 0 I hI) (cH Hc A 2 I hI) (ofLex z) =
              @Language.Term.realize SL.L _ (A.lstr I hI) _ (fun p => A.seq I hI p.1.1 p.2) t) ∧
          InSupp83 W.template (Ch Hc 0 I ⊕ₗ Ch Hc 2 I) Q v
            ((eLo Hc A N I hI v).symm ((toLo Hc A N I hI).onVertex v y))) := by
  classical
  refine ⟨fun I _ _ _ hI y => ?_, fun I _ _ _ hI v x s hs => ?_, fun I _ _ _ hI v y s hs => ?_⟩
  · obtain ⟨u, ρ, hρ⟩ := OCol83.template_cover W.template SL.fs (hG Hc 1) (hG_id Hc 1)
      (hG_comp Hc 1) I y.1 ((eYo Hc A N I hI y.1).symm y.2)
    obtain ⟨hne, y', hy'⟩ := supp_of_cover Hc 1 I u.1 y.1 u subset_rfl ρ
    exact ⟨u.1, hne, y', hy'.trans hρ⟩
  · obtain ⟨hne, y', hy'⟩ := hs
    obtain ⟨U, ρ, hUs, hρ⟩ := supp_cover Hc 0 I s v y'
    have hx : (eXo Hc A N I hI v).symm x = (W.template.onOrder (chι Hc 0 I U)).onVertex v ρ :=
      hy'.symm.trans hρ
    obtain ⟨tm, rfl⟩ := SL.fs.realize_surjective v ρ
    rw [hx, SL.fs.realize_map]
    let Q : Finset (Ch Hc 0 I) :=
      insert (chι Hc 0 I U (Classical.arbitrary _)) (Finset.univ.image (chι Hc 0 I U ∘ tm.pos))
    have hQ : ∀ z ∈ Q, ∃ p, chι Hc 0 I U p = z := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨_, rfl⟩
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
        exact ⟨_, rfl⟩
    refine ⟨Q, fun z hz => ?_, insupp_of_pos SL.fs v Q (Finset.insert_nonempty _ _) _
      (fun a => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))⟩
    obtain ⟨p, rfl⟩ := hQ z hz
    exact cH_term Hc A 0 I hI s U hUs p
  · obtain ⟨hne, y', hy'⟩ := hs
    obtain ⟨U, ρ, hUs, hρ⟩ := supp_cover Hc 1 I s v y'
    have hy : (eYo Hc A N I hI v).symm y = (W.template.onOrder (chι Hc 1 I U)).onVertex v ρ :=
      hy'.symm.trans hρ
    obtain ⟨θ1, h1⟩ := (level_emb Hc U.1.card.pred).2
    obtain ⟨l', g', hg', l'', q, hq, -, hσ, -⟩ := h1.2.1 v ρ
    have hlam := XY_spec Hc |>.2 I v _ _ (relZL_of Hc I v U ρ (θ1 v ρ) (h1.2.1 v ρ))
    have hL : (eLo Hc A N I hI v).symm ((toLo Hc A N I hI).onVertex v y) =
        (XY Hc).lam I v ((eYo Hc A N I hI v).symm y) := by
      show (eLo Hc A N I hI v).symm (eLo Hc A N I hI v _) = _
      exact Language.Equiv.symm_apply_apply _ _
    rw [hL, hy, hlam, ← hσ, SL.fs.realize_map]
    let φ := lexSumEmb83 (chι Hc 0 I U) (chι Hc 2 I U)
    let Q : Finset (Ch Hc 0 I ⊕ₗ Ch Hc 2 I) :=
      insert (φ (toLex (Sum.inl (Classical.arbitrary _)))) (Finset.univ.image (φ ∘ q))
    have hQ : ∀ z ∈ Q, ∃ p, φ p = z := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨_, rfl⟩
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
        exact ⟨_, rfl⟩
    refine ⟨Q, fun z hz => ?_, insupp_of_pos SL.fs v Q (Finset.insert_nonempty _ _) _
      (fun a => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))⟩
    obtain ⟨p, rfl⟩ := hQ z hz
    induction p using Lex.rec with | _ p => ?_
    rcases p with p | p
    · exact cH_term Hc A 0 I hI s U hUs p
    · exact cH_term Hc A 2 I hI s U hUs p


end Charts83G
end AEC
end

/-! ### From infra_83_eval_rep_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the occurrences of Y_H in the evaluation: terms, vertex sorts and J + W representations.
-/


namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The occurrence map of a finite level lands in the vertex sort (3352 "Perform this in all the
finitely many vertex occurrences"; 3354 "Designated entries keep the necessary sorts nonempty"): in
the expanded witness sample its value is an occurrence of `Y` at `v`. -/
theorem ocL_vtx {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (k : ℕ) (v : S.Vertex)
    (ρ : ((W.template.present (G Hc 1 k)).obj v).carrier) :
    Language.Structure.RelMap (SL.vtx v) ![ocL Hc k v ρ] := by
  classical
  obtain ⟨μ, -, Sm, occ, hocc, -, -, -, -, -, -, ⟨cJ, cZ, cL, iJ, iZ, iL, hLJ, c0, c1, c2, l0, l1,
    l2, ev0, ev1, hXd, rX, rZ, rL⟩, -, -, -, hvtx⟩ := SL.expands _ (wit Hc k).mem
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
  rw [← emb_rel1 (Hull83.hullEmb (wit Hc k).v), Hull83.hullEmb_apply, hy]
  exact (hvtx v _).2 ⟨_, rfl⟩

/-- English (Lemma 8.3 proof, aec.tex 3364-3366, 3347, 3352): "The evaluation and representation
functions give both directions of generation: X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H).
Representation equalities concern fixed finite tuples of terms and therefore hold in actual
homogeneous samples"; "For each element of a chart choose a representing label and its finite list
of positions"; "Perform this in all the finitely many vertex occurrences". For the canonical
construction (`Yo`, `occo`, `toLo`, `eLo`): an occurrence of `Y_I` supported in `s` is a term over
the bundle of `s` in the evaluation, it has its vertex sort, and its `J + W` representation tag and
coordinates are the label and chart positions of its image in `L_I`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the field group `occTerm`/`vtxH`/`repLH`
of `Template83G`, needed by the matching of `infra_83_ba_match_general` (3378). -/
theorem infra_83_eval_rep_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (A : EvalCol83G SL Hc) :
    (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T)
        (y : Occurrence K S (W.asSystem (A.hT.1 hI) (Yo Hc A SL.pres I hI))) (s : Finset I),
        InSupp83 (FbT Hc) I s (Sum.inr y.1) ((eYo Hc A SL.pres I hI y.1).symm y.2) →
        ∃ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
          occo Hc A SL.pres I hI y =
            @Language.Term.realize SL.L _ (A.lstr I hI) _ (fun p => A.seq I hI p.1.1 p.2) t) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) v y,
        @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 (SL.vtx v)
          ![occo Hc A SL.pres I hI ⟨v, y⟩]) ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) v y,
        ∃ t : EMTerm (SL.fs.Lab v) (SL.fs.arity v) (Ch Hc 0 I ⊕ₗ Ch Hc 2 I),
          @Language.Structure.RelMap SL.L _ (A.lstr I hI) 1 (SL.repTag 2 v t.label)
            ![occo Hc A SL.pres I hI ⟨v, y⟩] ∧
          (∀ k : Fin (SL.fs.arity v t.label),
            @Language.Structure.funMap SL.L _ (A.lstr I hI) 1 (SL.coord 2 k)
              ![occo Hc A SL.pres I hI ⟨v, y⟩] =
              Sum.elim (cH Hc A 0 I hI) (cH Hc A 2 I hI) (ofLex (t.pos k))) ∧
          SL.fs.realize v t = (eLo Hc A SL.pres I hI v).symm
            ((toLo Hc A SL.pres I hI).onVertex v y)) := by
  classical
  refine ⟨fun I _ _ _ hI y s hs => ?_, fun I _ _ _ hI v y => ?_, fun I _ _ _ hI v y => ?_⟩
  · obtain ⟨hne, y', hy'⟩ := hs
    obtain ⟨U, ρ, hUs, hρ⟩ := supp_cover Hc 1 I s y.1 y'
    have hy : (eYo Hc A SL.pres I hI y.1).symm y.2 =
        (W.template.onOrder (chι Hc 1 I U)).onVertex y.1 ρ := hy'.symm.trans hρ
    rw [show y = ⟨y.1, y.2⟩ from rfl, occo_spec Hc A SL.pres I hI y.1 U ρ y.2 hy]
    exact Es_term Hc A I hI s U hUs _
  · obtain ⟨U, ρ, hρ⟩ := OCol83.template_cover W.template SL.fs (hG Hc 1) (hG_id Hc 1)
      (hG_comp Hc 1) I v ((eYo Hc A SL.pres I hI v).symm y)
    let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
    rw [occo_spec Hc A SL.pres I hI v U ρ y hρ.symm, emb_rel1]
    exact ocL_vtx Hc _ v ρ
  · let _i : SL.L.Structure (A.EH I hI) := A.lstr I hI
    obtain ⟨U, ρ, hρ⟩ := OCol83.template_cover W.template SL.fs (hG Hc 1) (hG_id Hc 1)
      (hG_comp Hc 1) I v ((eYo Hc A SL.pres I hI v).symm y)
    have hocc := occo_spec Hc A SL.pres I hI v U ρ y hρ.symm
    obtain ⟨θ1, h1⟩ := (level_emb Hc U.1.card.pred).2
    obtain ⟨l', g', hg', l'', q, hq, hρ', hσ, htag, hco⟩ := h1.2.1 v ρ
    have hlam := (XY_spec Hc).2 I v _ _ (relZL_of Hc I v U ρ (θ1 v ρ) (h1.2.1 v ρ))
    have hL : (eLo Hc A SL.pres I hI v).symm ((toLo Hc A SL.pres I hI).onVertex v y) =
        (XY Hc).lam I v ((eYo Hc A SL.pres I hI v).symm y) := by
      show (eLo Hc A SL.pres I hI v).symm (eLo Hc A SL.pres I hI v _) = _
      exact Language.Equiv.symm_apply_apply _ _
    have hval : Hull83.hullVal (wit Hc U.1.card.pred).v (ocL Hc _ v ρ) =
        Language.Structure.funMap (SL.evalFn 1 v l') (fun a => hv Hc (g' a)) := by
      rw [← hρ', (ocL_spec Hc _).1, fun_hv]
    let φ := lexSumEmb83 (chι Hc 0 I U) (chι Hc 2 I U)
    have key : ∀ x : GLk Hc U.1.card.pred, Es Hc A I hI U (qv Hc x) =
        Sum.elim (cH Hc A 0 I hI) (cH Hc A 2 I hI) (ofLex (φ x)) := by
      intro x
      induction x using Lex.rec with | _ x => ?_
      rcases x with x | x
      · exact (cH_spec Hc A 0 I hI U x).symm
      · exact (cH_spec Hc A 2 I hI U x).symm
    refine ⟨⟨l'', φ ∘ q, φ.strictMono.comp hq⟩, ?_, fun a => ?_, ?_⟩
    · rw [hocc, emb_rel1, ← emb_rel1 (Hull83.hullEmb (wit Hc _).v), Hull83.hullEmb_apply, hval]
      exact htag
    · have hq' : Language.Structure.funMap (SL.coord 2 a) ![ocL Hc _ v ρ] = qv Hc (q a) := by
        apply Hull83.hullVal_injective (wit Hc _).v
        rw [← Hull83.hullEmb_apply, ← fun1, Hull83.hullEmb_apply, hval, hco a, hvL_eq]
      rw [hocc, fun1, hq']
      exact key (q a)
    · show SL.fs.realize v ⟨l'', φ ∘ q, _⟩ = _
      rw [hL, ← hρ, hlam, ← hσ, SL.fs.realize_map]

end Charts83G
end AEC
end

/-! ### From infra_83_eval_template_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Evaluate the extracted term data on H: the objects, charts and expansion data.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

structure Template83ChartBaseTerms {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) where
  chartBaseTerm : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (v : S.Vertex),
    ((D.F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
      ((W.template.present (Charts83G.Ch Hc 0 I)).obj v).carrier
  chartBaseTerm_edge : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) {i j : S.Vertex} (h : S.specified i j)
    (x : ((D.F.present I).obj (Sum.inl i)).carrier),
    (W.template.present (Charts83G.Ch Hc 0 I)).edge h (chartBaseTerm I hI i x) =
      chartBaseTerm I hI j
        ((D.F.present I).edge
          (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x)
  chartBaseTerm_natural : ∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] (f : I ↪o J)
    (hI : #I ∈ D.T) (hJ : #J ∈ D.T) (v : S.Vertex)
    (x : ((D.F.present I).obj (Sum.inl v)).carrier),
    chartBaseTerm J hJ v ((D.F.onOrder f).onVertex (Sum.inl v) x) =
      (W.template.onOrder (Charts83G.chMap Hc 0 f)).onVertex v
        (chartBaseTerm I hI v x)
  /-- The chart names the same base object, not just isomorphic vertex carriers. -/
  baseTerm_realizes : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T),
    ∃ a : SystemArrow K S
        (W.asSystem (D.hT.1 hI) (Charts83G.Xo Hc D.toEvalCol83G SL.pres I hI))
        (W.asSystem (D.hT.1 hI) (D.X I hI)),
      W.permitted _ (D.X I hI) a ∧ ∀ v x,
        a.onVertex v (Charts83G.eXo Hc D.toEvalCol83G SL.pres I hI v
          (chartBaseTerm I hI v x)) = D.eX I hI v x

/-- The upper chart identification on all nonempty orders, with its actual
permitted realization at eligible levels. -/
structure Template83ChartUpperTerms {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) where
  upperTerm : ∀ (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex),
    ((D.F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
      ((W.template.present (Charts83G.Ch Hc 1 I)).obj v).carrier
  upperTerm_natural : ∀ (I J : Type u) [LinearOrder I] [Nonempty I]
    [LinearOrder J] [Nonempty J] (f : I ↪o J) (v : S.Vertex)
    (x : ((D.F.present I).obj (Sum.inr v)).carrier),
    upperTerm J v ((D.F.onOrder f).onVertex (Sum.inr v) x) =
      (W.template.onOrder (Charts83G.chMap Hc 1 f)).onVertex v (upperTerm I v x)
  upperTerm_realizes : ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T),
    ∃ a : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.Y I hI))
        (W.asSystem (D.hT.1 hI) (Charts83G.Yo Hc D.toEvalCol83G SL.pres I hI)),
      W.permitted (X := D.Y I hI)
        (Y := Charts83G.Yo Hc D.toEvalCol83G SL.pres I hI) a ∧
      ∀ v x, a.onVertex v (D.eY I hI v x) =
        Charts83G.eYo Hc D.toEvalCol83G SL.pres I hI v (upperTerm I v x)

structure Template83ChartProvenance {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) : Prop where
  baseTerms : Nonempty (Template83ChartBaseTerms D)
  upperTerms : Nonempty (Template83ChartUpperTerms D)
  template_eq : D.F = Charts83G.FbT Hc

/-- English (Lemma 8.3 proof, aec.tex 3362-3370): "Write the resulting chart orders as J_H, W_H,
Z_H, and the underlying objects as X_H, Y_H, L_H. The evaluation and representation functions give
both directions of generation: X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H). Representation
equalities concern fixed finite tuples of terms and therefore hold in actual homogeneous samples.
... The vertex LS witnesses prove X_H → Y_H → L_H componentwise strong over X_H → L_H." From an
evaluation of the colours on `H` (on a possibly smaller tail of levels) the general template whose
expanded structure is that evaluation.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): second piece of
`infra_83_evaluate_on_H_general` (the template fields other than `EvalCol83G`). It is not split
further yet: the later field groups (`hpres`/`hmark`, reducts and witness covers, distinguished
data, retractions and supports) hold only for the canonical construction of `F^b`, `eX`, `eY`
from the charts of `EH`, so they become lemmas once that construction is written as definitions.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): now proved from that construction
(`Lemma83GeneralCharts`, `Lemma83GeneralChartsObj`: `J_I, Z_I, W_I` the chart colimits of the
witness hulls, `F^b`, `X_I = N.pres J_I`, `Y_I = N.pres Z_I`, `L_I = N.pres (J_I + W_I)`) and the
leaves `infra_83_chart_order_general`, `infra_83_colMap_functor`, `infra_83_charts_size_general`,
`infra_83_XY_transport_general` and the field groups `infra_83_eval_{occ,mark,ret,wit,dd,supp,
chartlink}_general`; the field group `occTerm`/`vtxH`/`repLH` from `infra_83_eval_rep_general`
(REPAIR OF STUB DECOMPOSITION, Dec 9). -/
theorem infra_83_eval_template_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (SL : SampleLang83G W P R) (Hc : Hulls83G SL) (A : EvalCol83G SL Hc)
    (hSL : DDFixedAt DD SL.pres SL.ft) :
    ∃ (T' : Set Cardinal.{u}) (hT' : EligibleSubclass W.eligible T') (h : T' ⊆ A.T)
      (D : Template83G W P R DD SL Hc),
      D.toEvalCol83G = A.restrict T' hT' h ∧ Template83ChartProvenance D := by
  classical
  open Charts83G in
  obtain ⟨hinj, hrF, hrR⟩ := infra_83_eval_occ_general Hc A SL.pres
  open Charts83G in
  obtain ⟨bIdx, b, hmk, hmR, hmS⟩ := infra_83_eval_mark_general Hc A SL.pres
  open Charts83G in
  obtain ⟨ret, hrE, hrS⟩ := infra_83_eval_ret_general (DD := DD) Hc A SL.pres
  open Charts83G in
  obtain ⟨w1, w2, w3⟩ := infra_83_eval_wit_general (DD := DD) Hc A SL.pres
  open Charts83G in
  obtain ⟨d1, d2, d3, d4⟩ := infra_83_eval_dd_general (DD := DD) Hc A harr hSL
  open Charts83G in
  obtain ⟨hfin, rX, rL⟩ := infra_83_eval_supp_general (DD := DD) Hc A SL.pres
  open Charts83G in
  have hlink := infra_83_eval_chartlink_general (DD := DD) Hc A
  open Charts83G in
  obtain ⟨hoT, hvH, hrL⟩ := infra_83_eval_rep_general Hc A
  refine ⟨A.T, A.hTEligible, subset_rfl,
    { toEvalCol83G := A.restrict A.T A.hTEligible subset_rfl
      F := Charts83G.FbT Hc
      X := Charts83G.Xo Hc A SL.pres
      Y := Charts83G.Yo Hc A SL.pres
      incl := Charts83G.inclo Hc A SL.pres
      bIdx := bIdx, b := b
      eX := Charts83G.eXo Hc A SL.pres
      eY := Charts83G.eYo Hc A SL.pres
      hpres := fun I _ _ _ hI => ⟨fun v x => by
          show Charts83G.eYo Hc A SL.pres I hI v ((Charts83G.XY Hc).ι I v
            ((Charts83G.eXo Hc A SL.pres I hI v).symm (Charts83G.eXo Hc A SL.pres I hI v x))) = _
          exact congrArg (fun z => Charts83G.eYo Hc A SL.pres I hI v ((Charts83G.XY Hc).ι I v z))
            ((Charts83G.eXo Hc A SL.pres I hI v).symm_apply_apply x),
        fun i j h x => Charts83G.eXo_edge Hc A SL.pres I hI h x,
        fun i j h x => Charts83G.eYo_edge Hc A SL.pres I hI h x⟩
      hmark := hmk
      JH := fun I _ _ _ _ => ⟨Charts83G.Ch Hc 0 I⟩
      ZH := fun I _ _ _ _ => ⟨Charts83G.Ch Hc 1 I⟩
      WH := fun I _ _ _ _ => ⟨Charts83G.Ch Hc 2 I⟩
      genX := Charts83G.eXo Hc A SL.pres
      genX_edge := fun I _ _ _ hI i j h x => Charts83G.eXo_edge Hc A SL.pres I hI h x
      JHcard := fun I _ _ _ hI => (Charts83G.size Hc A I hI).1 0 |>.1
      JHpadded := fun I _ _ _ hI => (Charts83G.size Hc A I hI).1 0 |>.2
      JHmap := fun I J _ _ _ _ _ _ f _ _ => Charts83G.chMap Hc 0 f
      baseTerm := fun I _ _ _ _ v =>
        Language.Equiv.refl K.τ ((W.template.present (Charts83G.Ch Hc 0 I)).obj v).carrier
      baseTerm_edge := fun I _ _ _ hI i j h x => by
        rfl
      baseTerm_natural := fun I J _ _ _ _ _ _ f hI hJ v x => by
        rfl
      genY := Charts83G.eYo Hc A SL.pres
      LH := Charts83G.Lo Hc A SL.pres
      toLH := Charts83G.toLo Hc A SL.pres
      genL := Charts83G.eLo Hc A SL.pres
      genL_edge := fun I _ _ _ hI i j h x => Charts83G.eLo_edge Hc A SL.pres I hI h x
      ddGenX := fun hSL' I _ _ _ hI => (infra_83_eval_ddgen_general Hc A hSL').1 I hI
      ddGenL := fun hSL' I _ _ _ hI => (infra_83_eval_ddgen_general Hc A hSL').2 I hI
      genXL := fun I _ _ _ hI v x => by
        show Charts83G.eLo Hc A SL.pres I hI v ((Charts83G.XY Hc).lam I v
          ((Charts83G.eYo Hc A SL.pres I hI v).symm (Charts83G.eYo Hc A SL.pres I hI v
            ((Charts83G.XY Hc).ι I v ((Charts83G.eXo Hc A SL.pres I hI v).symm
              (Charts83G.eXo Hc A SL.pres I hI v x)))))) = _
        rw [Language.Equiv.symm_apply_apply, Language.Equiv.symm_apply_apply,
          (Charts83G.XY Hc).lam_ι]
      occH := Charts83G.occo Hc A SL.pres, occH_inj := hinj, hredF := hrF, hredR := hrR
      witIncl := w1, witL := w2, witOrd := w3
      ddIncl := d1, ddL := d2, ddOrdX := d3, ddOrdY := d4
      ret := ret, hretEval := hrE, hmarkC := hmR, markSupp := hmS
      finitary := hfin, smallF := Charts83G.infra_83_eval_small_general Hc A, retSupp := hrS
      cJH := Charts83G.cH Hc A 0, cWH := Charts83G.cH Hc A 2, chartLink := hlink
      repX := rX, repL := rL, occTerm := hoT, vtxH := hvH, repLH := hrL }, rfl, ?_⟩
  refine ⟨?_, ?_, rfl⟩
  · refine ⟨{
      chartBaseTerm := ?_
      chartBaseTerm_edge := ?_
      chartBaseTerm_natural := ?_
      baseTerm_realizes := ?_ }⟩
    · intro I _ _ _ hI v
      exact Language.Equiv.refl K.τ
        ((W.template.present (Charts83G.Ch Hc 0 I)).obj v).carrier
    · intro I _ _ _ hI i j h x
      rfl
    · intro I J _ _ _ _ _ _ f hI hJ v x
      rfl
    · intro I _ _ _ hI
      exact ⟨SystemArrow.refl _, W.structural_iso _ _ _ (W.isStructIso_refl _), fun _ _ => rfl⟩
  · refine ⟨{
      upperTerm := fun I _ _ v => Language.Equiv.refl K.τ
        ((W.template.present (Charts83G.Ch Hc 1 I)).obj v).carrier
      upperTerm_natural := fun I J _ _ _ _ f v x => rfl
      upperTerm_realizes := ?_ }⟩
    intro I _ _ _ hI
    refine ⟨SystemArrow.refl _, W.structural_iso _ _ _ (W.isStructIso_refl _), ?_⟩
    intro v x
    rfl

end
end AEC
end

/-! ### From infra_83_evaluate_on_H_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Evaluate the extracted term data on H.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, 3362-3366): "Let H be a well-order of a sufficiently closed input
size λ, and evaluate the extracted term data on H. ... X_H = F(J_H), Y_H ≃ F(Z_H),
L_H = F(J_H + W_H). Representation equalities concern fixed finite tuples of terms and therefore
hold in actual homogeneous samples." REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): restated from a trivially true support stub to a stage of the general `Template83G` (`Lemma83GeneralStages`). (Previously a wrapper of
`infra_83_values_general`.)
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): proved from two pieces, the colours
evaluated on `H` (`infra_83_eval_colours_general`) and the template read off that evaluation
(`infra_83_eval_template_general`). -/
theorem infra_83_evaluate_on_H_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (SL : SampleLang83G W P R) (Hc : Hulls83G SL) (hSL : DDFixedAt DD SL.pres SL.ft) :
    ∃ D : Template83G W P R DD SL Hc, Template83ChartProvenance D := by
  obtain ⟨A⟩ := infra_83_eval_colours_general W P hpack harr hiso hTA hcompIso hElig R hR SL Hc
  obtain ⟨-, -, -, D, ⟨-, hchart⟩⟩ :=
    infra_83_eval_template_general W P hpack (DD := DD) harr hiso hTA hcompIso hElig R hR SL Hc A hSL
  exact ⟨D, hchart⟩

end
end AEC
end

/-! ### From infra_83_values_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: There is a fixed set-sized finitary term template $ F^{b} $ such that, on a further class of sufficiently closed eligible levels, its values on well-orders are objects of $ C^{b}. $
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

structure Template83ConstructionWithChart {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {R : Set Cardinal.{u}} {DD : DistinguishedData W}
    (C : Template83Construction W P R DD) : Prop where
  chart : Template83ChartProvenance C.data

/-- Lemma 8.3, first sentence (aec.tex 3339): "There is a fixed set-sized finitary term template F^b
such that, on a further class of sufficiently closed eligible levels, its values on well-orders are
objects of C^b."
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the sample levels are cut down to the
amalgamation subclass of `infra_79s_amalgam_subclass` (aec.tex 2643 "At sufficiently closed levels,
C has amalgamation"; aec.tex 3339 "on a further class of sufficiently closed eligible levels").
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): the stub took an arbitrary template
`F` and only asked for some marked pair of size `#I` at each level, which says nothing about `F`
(it follows from Lemma 8.2's existence clause), while `infra_83_from_values` received an arbitrary
`val` and so had to prove all of Lemma 8.3. The template is now constructed here, and the
conclusion is `Lemma83Values`: the values are marked pairs presented by `F^b`, with the order arrows
carrying the mark. The class lies inside a given eligible subclass `R` ("on a further class of
sufficiently closed eligible levels"), so that `infra_83_from_values` can intersect with Lemma 8.2's
class. Lemma 8.2 is used through the proof ("Proposition 6.15 ... puts Y over X into", 3351ff), so
`[CategoricalInUnboundedlyMany K]`, `hTA` (Definition 8.1, 3303) and `hcompIso`, `hElig` (aec.tex 3301
"Throughout this Section, C is a working scheme whose arrows are precisely the componentwise strong
embeddings preserving its specified maps and distinguished data"; "An unbounded output class is
asserted under the eligible-subclass hypothesis of Convention 5.3") are taken, as in `lemma_8_2`.
Port plan: the single-model proof `infra_83_lemma_8_3_full_single_closed` (`Lemma83ListStages`:
`infra_83_pair_template_clauses_small`, `infra_83_bounded_list_match`; Stage 1-3 data in
`Lemma83Stages12`, `Lemma83Stage3F/L/X`; isolation in `Lemma83Isolation`). -/
theorem infra_83_construction_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hfix : DDFixedPres W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ R' : Set Cardinal.{u}, R' ⊆ R ∧
      ∃ C : Template83Construction W P R' DD, Template83ConstructionWithChart C := by
  -- the stages of the English proof, in order; the levels are cut down to those closed enough
  -- for the isolation step (REPAIR OF STUB DECOMPOSITION, Dec 8 night: 3363 "Let H be a
  -- well-order of a sufficiently closed input size λ") and to an amalgamation subclass
  -- (REPAIR OF STUB DECOMPOSITION, Dec 9: aec.tex 2643, 3339)
  obtain ⟨Tam, hTam, hamal⟩ := infra_79s_amalgam_subclass W hpack R hR
  have hRam : EligibleSubclass W.eligible Tam := EligibleSubclass.trans hTam hR
  obtain ⟨T5, hT5, H5⟩ := infra_83_isolation_matched_general W hpack Tam hRam
  have hR5 : EligibleSubclass W.eligible T5 := EligibleSubclass.trans hT5 hRam
  -- REPAIR OF STUB DECOMPOSITION (Dec 9): and to the levels of the arity-removal step
  -- (`RemoveArityLevels83`: countable cofinality, Lemma 8.2's existence, Galois transitivity)
  obtain ⟨T6, hE6, hRA⟩ := RemoveArityLevels83.exists W P hpack harr hiso _ hR5
  have hR6 : EligibleSubclass W.eligible T6 := EligibleSubclass.trans hE6 hR5
  have ham6 : ∀ μ (hμT : μ ∈ T6) (hμ : μ ∈ W.eligible), General.AmalgamationAt W hμ :=
    fun μ hμT hμ => hamal μ (hT5.1 (hE6.1 hμT)) hμ
  obtain ⟨SL, hSL⟩ := infra_83_samples_language_general W P hpack harr hiso hTA hcompIso hElig _ hR6 hfix
  obtain ⟨Hc⟩ := infra_83_homogeneous_hulls_general W P hpack harr hiso hTA hcompIso hElig _ hR6 SL
  obtain ⟨D, hchart⟩ :=
    infra_83_evaluate_on_H_general W P hpack harr hiso hTA hcompIso hElig _ hR6 SL Hc hSL
  have hLS := infra_83_vertex_ls_general W P hpack harr hiso hTA hcompIso hElig _ hR6 D
  have hBA := infra_83_bounded_arity_isolation_general W P hpack harr hiso hTA hcompIso hElig _ hR6
    ham6 D hLS hSL (H5.mono hE6.1)
  have hAD := infra_83_remove_arity_general W P hpack harr hiso hTA hcompIso hElig _ hR6 D hLS hBA hRA
  refine ⟨T6, ?_, ?_⟩
  · intro μ hμ
    exact hTam.1 (hT5.1 (hE6.1 hμ))
  · refine ⟨{
    samples := SL
    fixed := hSL
    hulls := Hc
    data := D
    vertexLS := hLS
    boundedArity := hBA
    allDominated := hAD
    amalgamation := fun μ hμ hμW => ham6 μ hμ hμW
  }, ⟨hchart⟩⟩

/-- The values of the concrete Lemma 8.3 construction, with its presentation provenance erased.
Use `infra_83_construction_general` when a later argument needs the chart orders or the original
natural presentation. -/
theorem infra_83_values_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hfix : DDFixedPres W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ F : TermTemplate K S.doubled, ∃ T, ∃ _hT : Tail W.eligible T, T ⊆ R ∧
      ∃ val : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
          #I ∈ T → MarkedPair K S W P,
      ∃ eX : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
          (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inl v)).carrier ≃[K.τ]
            ((W.asSystem (val I hI).hμ (val I hI).X).obj v).carrier,
      ∃ eY : (I : Type u) → [LinearOrder I] → [WellFoundedLT I] → [Nonempty I] →
          (hI : #I ∈ T) → ∀ v, ((F.present I).obj (Sum.inr v)).carrier ≃[K.τ]
            ((W.asSystem (val I hI).hμ (val I hI).Y).obj v).carrier,
        Lemma83Values W P F T val eX eY := by
  obtain ⟨R', hR'R, C, _hchart⟩ :=
    infra_83_construction_general W P hpack harr hfix hiso hTA hcompIso hElig R hR
  let D := C.data
  exact ⟨D.F, D.T, D.hT, fun μ hμ => hR'R (D.hTR hμ),
    fun I _ _ _ hI => D.val C.vertexLS C.boundedArity C.allDominated I hI,
    fun I _ _ _ hI => D.eX I hI,
    fun I _ _ _ hI => D.eY I hI,
    D.values C.vertexLS C.boundedArity C.allDominated⟩

end
end AEC
end
