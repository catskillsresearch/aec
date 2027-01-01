module

public import AEC.Section8.Lemma83GeneralXY
public import AEC.Section8.TemplateColim83
public import AEC.Section8.TiedAlongGeneral
public import AEC.Section8.BAMatch83
public import AEC.Section8.Lemma82PointedGeneralSupport
public import AEC.Section8.Infra_83_s0
public import AEC.Section8.Lemma83GeneralCharts
public import AEC.Section7.GeneralPresentationF
public import AEC.Section7.infra_galois_transport_permitted
public import AEC.Section8.Lemma83GeneralStages
public import AEC.Section7.Infra_79s_s0_a
public import AEC.Section6.ProductTiedScheme
public import AEC.Section8.ReflectGeneral

@[expose] public section
/-! ### From infra_83_XY_embed_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the transports exist and are determined by the representations.
-/


namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R}

section Level

variable (Hc : Hulls83G SL)

/-- The relation of `ι` at one finite level `k` (on the hull chart orders). -/
def RJZk (k : ℕ) (v : S.Vertex) (ρ : ((W.template.present (G Hc 0 k)).obj v).carrier)
    (ρ' : ((W.template.present (G Hc 1 k)).obj v).carrier) : Prop :=
  ∃ (l : SL.fs.Lab v) (g : Fin (SL.fs.arity v l) → G Hc 0 k) (hg : StrictMono g)
    (l' : SL.fs.Lab v) (g' : Fin (SL.fs.arity v l') → G Hc 1 k) (hg' : StrictMono g'),
    SL.fs.realize v ⟨l, g, hg⟩ = ρ ∧ SL.fs.realize v ⟨l', g', hg'⟩ = ρ' ∧
    Language.Structure.funMap (SL.evalFn 1 v l') (fun a => hv Hc (g' a)) =
      Language.Structure.funMap (SL.evalFn 0 v l) (fun a => hv Hc (g a))

/-- The positions of `J + W` in the hull of level `k`. -/
abbrev GLk (k : ℕ) : Type u := G Hc 0 k ⊕ₗ G Hc 2 k

/-- The hull element of a position of `J + W`. -/
def qv {k : ℕ} (x : GLk Hc k) : HullK Hc k := Sum.elim (fun y => y.1) (fun y => y.1) (ofLex x)

theorem hvL_eq {k : ℕ} (x : GLk Hc k) : hvL Hc x = Hull83.hullVal (wit Hc k).v (qv Hc x) := by
  induction x using Lex.rec with | _ x => ?_
  rcases x with x | x <;> rfl

/-- The relation of `λ` at one finite level `k`. -/
def RZLk (k : ℕ) (v : S.Vertex) (ρ' : ((W.template.present (G Hc 1 k)).obj v).carrier)
    (σ : ((W.template.present (GLk Hc k)).obj v).carrier) : Prop :=
  ∃ (l' : SL.fs.Lab v) (g' : Fin (SL.fs.arity v l') → G Hc 1 k) (hg' : StrictMono g')
    (l'' : SL.fs.Lab v) (q : Fin (SL.fs.arity v l'') → GLk Hc k) (hq : StrictMono q),
    SL.fs.realize v ⟨l', g', hg'⟩ = ρ' ∧ SL.fs.realize v ⟨l'', q, hq⟩ = σ ∧
    Language.Structure.RelMap (SL.repTag 2 v l'')
      ![Language.Structure.funMap (SL.evalFn 1 v l') (fun a => hv Hc (g' a))] ∧
    ∀ a : Fin (SL.fs.arity v l''), Language.Structure.funMap (SL.coord 2 a)
      ![Language.Structure.funMap (SL.evalFn 1 v l') (fun a => hv Hc (g' a))] = hvL Hc (q a)

/-- **One witness sample computes both levels** (3365 "Representation equalities concern fixed
finite tuples of terms and therefore hold in actual homogeneous samples"): in the expanded witness
sample of level `k`, `ι_k` and `λ_k` are the factorizations of `X → Y` and `Y → L` through the
charts. -/
theorem level_emb2 (k : ℕ) :
    ∃ (θ0 : ∀ v, ((W.template.present (G Hc 0 k)).obj v).carrier ↪[K.τ]
        ((W.template.present (G Hc 1 k)).obj v).carrier)
      (θ1 : ∀ v, ((W.template.present (G Hc 1 k)).obj v).carrier ↪[K.τ]
        ((W.template.present (GLk Hc k)).obj v).carrier),
      ((∀ v, K.Strong (θ0 v)) ∧ (∀ v ρ, RJZk Hc k v ρ (θ0 v ρ)) ∧
        (∀ v ρ ρ', RJZk Hc k v ρ ρ' → θ0 v ρ = ρ') ∧
        ∀ {i j : S.Vertex} (h : S.specified i j) ρ,
          θ0 j ((W.template.present (G Hc 0 k)).edge h ρ) =
            (W.template.present (G Hc 1 k)).edge h (θ0 i ρ)) ∧
      ((∀ v, K.Strong (θ1 v)) ∧ (∀ v ρ, RZLk Hc k v ρ (θ1 v ρ)) ∧
        (∀ v ρ σ, RZLk Hc k v ρ σ → θ1 v ρ = σ) ∧
        ∀ {i j : S.Vertex} (h : S.specified i j) ρ,
          θ1 j ((W.template.present (G Hc 1 k)).edge h ρ) =
            (W.template.present (GLk Hc k)).edge h (θ1 i ρ)) ∧
      ∀ v ρ, θ1 v (θ0 v ρ) =
        (W.template.onOrder (sumLexEmbedLeftIncl (G Hc 0 k) (G Hc 2 k))).onVertex v ρ := by
  classical
  obtain ⟨μ, -, Sm, occ, hocc, -, -, -, -, -, -, ⟨cJ, cZ, cL, iJ, iZ, iL, hLJ, c0, c1, c2, l0, l1, l2,
    ev0, ev1, -, -, rZ, rL⟩, -⟩ := SL.expands _ (wit Hc k).mem
  -- the chart orders of the hull sit in the sample orders
  have hj : ∀ g : G Hc 0 k, ∃ j, cJ j = hv Hc g := fun g => (c0 _).1 g.2.1
  have hz : ∀ g : G Hc 1 k, ∃ z, cZ z = hv Hc g := fun g => (c1 _).1 g.2.1
  have hw : ∀ g : G Hc 2 k, ∃ w, cL (toLex (Sum.inr w)) = hv Hc g := by
    intro g
    obtain ⟨z, hz⟩ := (c2 _).1 g.2.1
    induction z using Lex.rec with | _ z => ?_
    rcases z with j | w
    · exact absurd ((c0 _).2 ⟨j, (hLJ j).symm.trans hz⟩) (g.2.2 rfl)
    · exact ⟨w, hz⟩
  choose j hj using hj
  choose z hz using hz
  choose w hw using hw
  let e0 : G Hc 0 k ↪o Sm.J.α := OrderEmbedding.ofStrictMono j (fun a b hab => (l0 _ _).1 (by
    rw [hj, hj]; exact hab))
  let e1 : G Hc 1 k ↪o Sm.Z.α := OrderEmbedding.ofStrictMono z (fun a b hab => (l1 _ _).1 (by
    rw [hz, hz]; exact hab))
  let e2 : G Hc 2 k ↪o Sm.Wo.α := OrderEmbedding.ofStrictMono w (fun a b hab =>
    Sum.Lex.inr_lt_inr_iff.1 ((l2 _ _).1 (by rw [hw, hw]; exact hab)))
  let e02 : GLk Hc k ↪o Sm.J.α ⊕ₗ Sm.Wo.α := lexSumEmb83 e0 e2
  have he02 : ∀ x, cL (e02 x) = hvL Hc x := by
    intro x
    induction x using Lex.rec with | _ x => ?_
    rcases x with x | x
    · exact (hLJ _).trans (hj x)
    · exact hw x
  let F := W.template
  let φv := fun v => ((Sm.M.incl.onVertex v).comp ((Sm.eJ v).toEmbedding.comp
    ((F.onOrder e0).onVertex v)) :
      ((F.present (G Hc 0 k)).obj v).carrier ↪[K.τ] ((W.asSystem Sm.M.hμ Sm.M.Y).obj v).carrier)
  let ψv := fun v => ((Sm.eZ v).toEmbedding.comp ((F.onOrder e1).onVertex v) :
      ((F.present (G Hc 1 k)).obj v).carrier ↪[K.τ] ((W.asSystem Sm.M.hμ Sm.M.Y).obj v).carrier)
  let ψLv := fun v => ((Sm.eL v).toEmbedding.comp ((F.onOrder e02).onVertex v) :
      ((F.present (GLk Hc k)).obj v).carrier ↪[K.τ] ((W.asSystem Sm.M.hμ Sm.L).obj v).carrier)
  let φLv := fun v => ((Sm.toL.onVertex v).comp (ψv v) :
      ((F.present (G Hc 1 k)).obj v).carrier ↪[K.τ] ((W.asSystem Sm.M.hμ Sm.L).obj v).carrier)
  have comm1 : ∀ {A B : SystemObject K S} (f : SystemArrow K S A B) {i j : S.Vertex}
      (h : S.specified i j) x, f.onVertex j (A.edge h x) = B.edge h (f.onVertex i x) :=
    by intro A B f i j h x; exact congrFun (congrArg DFunLike.coe (f.comm h)) x
  have eφ : ∀ {i j : S.Vertex} (h : S.specified i j) ρ,
      φv j ((F.present (G Hc 0 k)).edge h ρ) = (W.asSystem Sm.M.hμ Sm.M.Y).edge h (φv i ρ) := by
    intro i j h ρ
    show Sm.M.incl.onVertex j (Sm.eJ j ((F.onOrder e0).onVertex j _)) = _
    rw [comm1, ← Sm.eJ_edge, comm1]
    rfl
  have eψ : ∀ {i j : S.Vertex} (h : S.specified i j) ρ,
      ψv j ((F.present (G Hc 1 k)).edge h ρ) = (W.asSystem Sm.M.hμ Sm.M.Y).edge h (ψv i ρ) := by
    intro i j h ρ
    show Sm.eZ j ((F.onOrder e1).onVertex j _) = _
    rw [comm1, ← Sm.eZ_edge]
    rfl
  have eψL : ∀ {i j : S.Vertex} (h : S.specified i j) ρ,
      ψLv j ((F.present (GLk Hc k)).edge h ρ) = (W.asSystem Sm.M.hμ Sm.L).edge h (ψLv i ρ) := by
    intro i j h ρ
    show Sm.eL j ((F.onOrder e02).onVertex j _) = _
    rw [comm1, ← Sm.eL_edge]
    rfl
  have eφL : ∀ {i j : S.Vertex} (h : S.specified i j) ρ,
      φLv j ((F.present (G Hc 1 k)).edge h ρ) = (W.asSystem Sm.M.hμ Sm.L).edge h (φLv i ρ) := by
    intro i j h ρ
    show Sm.toL.onVertex j (ψv j _) = _
    rw [eψ, comm1]
    rfl
  have perv : ∀ v, (∃ θ : ((W.template.present (G Hc 0 k)).obj v).carrier ↪[K.τ]
        ((W.template.present (G Hc 1 k)).obj v).carrier,
      K.Strong θ ∧ (∀ ρ, RJZk Hc k v ρ (θ ρ)) ∧ (∀ ρ ρ', RJZk Hc k v ρ ρ' → θ ρ = ρ') ∧
        ∀ ρ, ψv v (θ ρ) = φv v ρ) ∧
    (∃ θ : ((W.template.present (G Hc 1 k)).obj v).carrier ↪[K.τ]
        ((W.template.present (GLk Hc k)).obj v).carrier,
      K.Strong θ ∧ (∀ ρ, RZLk Hc k v ρ (θ ρ)) ∧ (∀ ρ σ, RZLk Hc k v ρ σ → θ ρ = σ) ∧
        ∀ ρ, ψLv v (θ ρ) = φLv v ρ) := by
   intro v
   let φ := φv v
   let ψ := ψv v
   let ψL := ψLv v
   let φL := φLv v
   have F0 : ∀ l (g : Fin (SL.fs.arity v l) → G Hc 0 k) (hg : StrictMono g),
       Language.Structure.funMap (SL.evalFn 0 v l) (fun a => hv Hc (g a)) =
         occ ⟨v, φ (SL.fs.realize v ⟨l, g, hg⟩)⟩ := by
     intro l g hg
     have e : (fun a => hv Hc (g a)) = cJ ∘ (e0 ∘ g) := funext fun a => (hj (g a)).symm
     rw [e, ev0 v l _ (e0.strictMono.comp hg)]
     show _ = occ ⟨v, Sm.M.incl.onVertex v (Sm.eJ v ((F.onOrder e0).onVertex v _))⟩
     rw [SL.fs.realize_map]
   have F1 : ∀ l (g : Fin (SL.fs.arity v l) → G Hc 1 k) (hg : StrictMono g),
       Language.Structure.funMap (SL.evalFn 1 v l) (fun a => hv Hc (g a)) =
         occ ⟨v, ψ (SL.fs.realize v ⟨l, g, hg⟩)⟩ := by
     intro l g hg
     have e : (fun a => hv Hc (g a)) = cZ ∘ (e1 ∘ g) := funext fun a => (hz (g a)).symm
     rw [e, ev1 v l _ (e1.strictMono.comp hg)]
     show _ = occ ⟨v, Sm.eZ v ((F.onOrder e1).onVertex v _)⟩
     rw [SL.fs.realize_map]
   have occv : ∀ {a b}, occ ⟨v, a⟩ = occ ⟨v, b⟩ → a = b := fun h => by
     have := hocc h
     simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
     exact this
   -- the hull values of the chart evaluations
   have hullF : ∀ {n} (f : SL.L.Functions n) (xs : Fin n → HullK Hc k),
       Hull83.hullVal (wit Hc k).v (Language.Structure.funMap f xs) =
         Language.Structure.funMap f (fun i => Hull83.hullVal (wit Hc k).v (xs i)) := fun f xs =>
     (Hull83.hullEmb (wit Hc k).v).map_fun f xs
   refine ⟨?_, ?_⟩
   · -- `ι_k`
     have hchar : ∀ ρ ρ', RJZk Hc k v ρ ρ' → ψ ρ' = φ ρ := by
       rintro _ _ ⟨l, g, hg, l', g', hg', rfl, rfl, he⟩
       rw [F0 l g hg, F1 l' g' hg'] at he
       exact occv he
     have hex : ∀ ρ, ∃ ρ', RJZk Hc k v ρ ρ' := by
       intro ρ
       obtain ⟨⟨l, g, hg⟩, rfl⟩ := SL.fs.realize_surjective v ρ
       obtain ⟨t, -, hco, -, hreal⟩ := rZ v (φ (SL.fs.realize v ⟨l, g, hg⟩))
       let Th : HullK Hc k := Language.Structure.funMap (SL.evalFn 0 v l) (fun a => (g a).1)
       have hTh : Hull83.hullVal (wit Hc k).v Th = occ ⟨v, φ (SL.fs.realize v ⟨l, g, hg⟩)⟩ := by
         rw [hullF, ← F0]
       have hd : ∀ a : Fin (SL.fs.arity v t.label), Hull83.hullVal (wit Hc k).v
           (Language.Structure.funMap (SL.coord 1 a) ![Th]) = cZ (t.pos a) := by
         intro a
         rw [hullF, ← hco a, ← hTh]
         congr 1
         funext i
         fin_cases i
         rfl
       let c : Fin (SL.fs.arity v t.label) → G Hc 1 k := fun a =>
         ⟨Language.Structure.funMap (SL.coord 1 a) ![Th],
           ⟨(c1 _).2 ⟨t.pos a, (hd a).symm⟩, fun h => absurd h (by decide)⟩⟩
       have hec : ∀ a, e1 (c a) = t.pos a := fun a => iZ ((hz (c a)).trans (hd a))
       have hc : StrictMono c := fun a b hab => e1.lt_iff_lt.1 (by
         rw [hec, hec]; exact t.increasing hab)
       refine ⟨SL.fs.realize v ⟨t.label, c, hc⟩, l, g, hg, t.label, c, hc, rfl, rfl, ?_⟩
       rw [F0 l g hg, F1 t.label c hc]
       congr 2
       show Sm.eZ v ((F.onOrder e1).onVertex v _) = _
       rw [SL.fs.realize_map]
       have : (⟨t.label, e1 ∘ c, e1.strictMono.comp hc⟩ :
           SupportTerm (SL.fs.Lab v) (SL.fs.arity v) Sm.Z.α) = t :=
         SupportTerm.ext rfl (heq_of_eq (funext hec))
       rw [this, hreal]
       exact (Sm.eZ v).apply_symm_apply _
     obtain ⟨θ, hθ⟩ := OCol83.emb_factor φ ψ fun ρ => by
       obtain ⟨ρ', h⟩ := hex ρ
       exact ⟨ρ', hchar ρ ρ' h⟩
     have hφs : K.Strong φ := K.strong_trans _ _ (K.transport_strong _ _
       ((F.onOrder e0).onVertex_strong v)) (Sm.M.incl.onVertex_strong v)
     have hψs : K.Strong ψ := K.transport_strong _ _ ((F.onOrder e1).onVertex_strong v)
     refine ⟨θ, K.coherence θ φ ψ hφs hψs (Language.Embedding.ext hθ), fun ρ => ?_,
       fun ρ ρ' h => ψ.injective ((hθ ρ).trans (hchar ρ ρ' h).symm), hθ⟩
     obtain ⟨ρ', h⟩ := hex ρ
     rwa [show θ ρ = ρ' from ψ.injective ((hθ ρ).trans (hchar ρ ρ' h).symm)]
   · -- `λ_k`
     have hchar : ∀ ρ σ, RZLk Hc k v ρ σ → ψL σ = φL ρ := by
       rintro _ _ ⟨l', g', hg', l'', q, hq, rfl, rfl, htag, hco⟩
       rw [F1 l' g' hg'] at htag hco
       obtain ⟨t, -, huniq, hco', -, hreal⟩ := rL v (ψ (SL.fs.realize v ⟨l', g', hg'⟩))
       obtain rfl := huniq l'' htag
       have hq' : ∀ a, e02 (q a) = t.pos a := fun a => iL ((he02 _).trans ((hco a).symm.trans (hco' a)))
       show Sm.eL v ((F.onOrder e02).onVertex v _) = Sm.toL.onVertex v (ψ _)
       rw [SL.fs.realize_map]
       have : (⟨t.label, e02 ∘ q, e02.strictMono.comp hq⟩ :
           SupportTerm (SL.fs.Lab v) (SL.fs.arity v) (Sm.J.α ⊕ₗ Sm.Wo.α)) = t :=
         SupportTerm.ext rfl (heq_of_eq (funext hq'))
       rw [this, hreal]
       exact (Sm.eL v).apply_symm_apply _
     have hex : ∀ ρ, ∃ σ, RZLk Hc k v ρ σ := by
       intro ρ
       obtain ⟨⟨l', g', hg'⟩, rfl⟩ := SL.fs.realize_surjective v ρ
       obtain ⟨t, htag, -, hco, -, -⟩ := rL v (ψ (SL.fs.realize v ⟨l', g', hg'⟩))
       let Th : HullK Hc k := Language.Structure.funMap (SL.evalFn 1 v l') (fun a => (g' a).1)
       have hTh : Hull83.hullVal (wit Hc k).v Th = occ ⟨v, ψ (SL.fs.realize v ⟨l', g', hg'⟩)⟩ := by
         rw [hullF, ← F1]
       let d : Fin (SL.fs.arity v t.label) → HullK Hc k := fun a =>
         Language.Structure.funMap (SL.coord 2 a) ![Th]
       have hd : ∀ a, Hull83.hullVal (wit Hc k).v (d a) = cL (t.pos a) := by
         intro a
         show Hull83.hullVal (wit Hc k).v (Language.Structure.funMap (SL.coord 2 a) ![Th]) = _
         rw [hullF, ← hco a, ← hTh]
         congr 1
         funext i
         fin_cases i
         rfl
       have hd2 : ∀ a, Language.Structure.RelMap (SL.isChart 2) ![Hull83.hullVal (wit Hc k).v (d a)] :=
         fun a => (c2 _).2 ⟨t.pos a, (hd a).symm⟩
       let q : Fin (SL.fs.arity v t.label) → GLk Hc k := fun a =>
         if h : Language.Structure.RelMap (SL.isChart 0) ![Hull83.hullVal (wit Hc k).v (d a)] then
           toLex (Sum.inl ⟨d a, ⟨h, fun h' => absurd h' (by decide)⟩⟩)
         else toLex (Sum.inr ⟨d a, ⟨hd2 a, fun _ => h⟩⟩)
       have hqv : ∀ a, hvL Hc (q a) = Hull83.hullVal (wit Hc k).v (d a) := by
         intro a
         simp only [q]
         split_ifs <;> rfl
       have hq' : ∀ a, e02 (q a) = t.pos a := fun a => iL (((he02 _).trans (hqv a)).trans (hd a))
       have hq : StrictMono q := fun a b hab => e02.lt_iff_lt.1 (by
         rw [hq', hq']; exact t.increasing hab)
       refine ⟨SL.fs.realize v ⟨t.label, q, hq⟩, l', g', hg', t.label, q, hq, rfl, rfl, ?_, ?_⟩
       · rw [F1 l' g' hg']; exact htag
       · intro a
         rw [F1 l' g' hg', hco a, ← hd a, ← hqv a]
     obtain ⟨θ, hθ⟩ := OCol83.emb_factor φL ψL fun ρ => by
       obtain ⟨σ, h⟩ := hex ρ
       exact ⟨σ, hchar ρ σ h⟩
     have hψs : K.Strong ψ := K.transport_strong _ _ ((F.onOrder e1).onVertex_strong v)
     have hφs : K.Strong φL := K.strong_trans _ _ hψs (Sm.toL.onVertex_strong v)
     have hψLs : K.Strong ψL := K.transport_strong _ _ ((F.onOrder e02).onVertex_strong v)
     refine ⟨θ, K.coherence θ φL ψL hφs hψLs (Language.Embedding.ext hθ), fun ρ => ?_,
       fun ρ σ h => ψL.injective ((hθ ρ).trans (hchar ρ σ h).symm), hθ⟩
     obtain ⟨σ, h⟩ := hex ρ
     rwa [show θ ρ = σ from ψL.injective ((hθ ρ).trans (hchar ρ σ h).symm)]
  choose θ0 hθ0 using fun v => (perv v).1
  choose θ1 hθ1 using fun v => (perv v).2
  refine ⟨θ0, θ1, ⟨fun v => (hθ0 v).1, fun v => (hθ0 v).2.1, fun v => (hθ0 v).2.2.1, ?_⟩,
    ⟨fun v => (hθ1 v).1, fun v => (hθ1 v).2.1, fun v => (hθ1 v).2.2.1, ?_⟩, ?_⟩
  rotate_left 2
  · intro v ρ
    apply (ψLv v).injective
    rw [(hθ1 v).2.2.2]
    show Sm.toL.onVertex v (ψv v (θ0 v ρ)) = _
    rw [(hθ0 v).2.2.2]
    show Sm.toL.onVertex v (Sm.M.incl.onVertex v (Sm.eJ v ((F.onOrder e0).onVertex v ρ))) =
      Sm.eL v ((F.onOrder e02).onVertex v _)
    rw [Sm.overX, ← F.onOrder_comp, ← F.onOrder_comp]
    rfl
  · intro i j h ρ
    apply (ψv j).injective
    rw [(hθ0 j).2.2.2, eφ, eψ, (hθ0 i).2.2.2]
  · intro i j h ρ
    apply (ψLv j).injective
    rw [(hθ1 j).2.2.2, eφL, eψL, (hθ1 i).2.2.2]

theorem level_emb (k : ℕ) :
    (∃ θ : ∀ v, ((W.template.present (G Hc 0 k)).obj v).carrier ↪[K.τ]
        ((W.template.present (G Hc 1 k)).obj v).carrier,
      (∀ v, K.Strong (θ v)) ∧ (∀ v ρ, RJZk Hc k v ρ (θ v ρ)) ∧
      (∀ v ρ ρ', RJZk Hc k v ρ ρ' → θ v ρ = ρ') ∧
      ∀ {i j : S.Vertex} (h : S.specified i j) ρ,
        θ j ((W.template.present (G Hc 0 k)).edge h ρ) =
          (W.template.present (G Hc 1 k)).edge h (θ i ρ)) ∧
    (∃ θ : ∀ v, ((W.template.present (G Hc 1 k)).obj v).carrier ↪[K.τ]
        ((W.template.present (GLk Hc k)).obj v).carrier,
      (∀ v, K.Strong (θ v)) ∧ (∀ v ρ, RZLk Hc k v ρ (θ v ρ)) ∧
      (∀ v ρ σ, RZLk Hc k v ρ σ → θ v ρ = σ) ∧
      ∀ {i j : S.Vertex} (h : S.specified i j) ρ,
        θ j ((W.template.present (G Hc 1 k)).edge h ρ) =
          (W.template.present (GLk Hc k)).edge h (θ i ρ)) := by
  obtain ⟨θ0, θ1, h0, h1, -⟩ := level_emb2 Hc k
  exact ⟨⟨θ0, h0⟩, ⟨θ1, h1⟩⟩

theorem hv_hG {t : Fin 3} {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (x : G Hc t k) :
    hv Hc (hG Hc t e x) = hm Hc e x.1 := rfl

theorem fun_hm {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) {n : ℕ} (f : SL.L.Functions n)
    (xs : Fin n → HullK Hc k) :
    Language.Structure.funMap f (fun a => hm Hc e (xs a)) = hm Hc e (Language.Structure.funMap f xs) :=
  ((hm Hc e).map_fun f xs).symm

theorem fun_hv {k : ℕ} {n : ℕ} (f : SL.L.Functions n) (xs : Fin n → HullK Hc k) :
    Language.Structure.funMap f (fun a => Hull83.hullVal (wit Hc k).v (xs a)) =
      Hull83.hullVal (wit Hc k).v (Language.Structure.funMap f xs) :=
  ((Hull83.hullEmb (wit Hc k).v).map_fun f xs).symm

theorem fun1 {M : Type u} {N : Type u} [SL.L.Structure M] [SL.L.Structure N] (φ : M ↪[SL.L] N)
    (f : SL.L.Functions 1) (x : M) :
    Language.Structure.funMap f ![φ x] = φ (Language.Structure.funMap f ![x]) := by
  rw [φ.map_fun]
  congr 1
  funext i
  fin_cases i
  rfl

/-- The relation of `ι` is carried by the hull maps (3360 coherence: the hulls of a sample are
compatible along inclusions of index sets). -/
theorem RJZk_map {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (v : S.Vertex) ρ ρ'
    (h : RJZk Hc k v ρ ρ') :
    RJZk Hc l v ((W.template.onOrder (hG Hc 0 e)).onVertex v ρ)
      ((W.template.onOrder (hG Hc 1 e)).onVertex v ρ') := by
  obtain ⟨l0, g, hg, l', g', hg', rfl, rfl, he⟩ := h
  refine ⟨l0, hG Hc 0 e ∘ g, (hG Hc 0 e).strictMono.comp hg, l', hG Hc 1 e ∘ g',
    (hG Hc 1 e).strictMono.comp hg', (SL.fs.realize_map (hG Hc 0 e) v ⟨l0, g, hg⟩).symm,
    (SL.fs.realize_map (hG Hc 1 e) v ⟨l', g', hg'⟩).symm, ?_⟩
  simp only [Function.comp_apply, hv_hG]
  rw [fun_hm, fun_hm]
  congr 1
  apply Hull83.hullVal_injective (wit Hc k).v
  rw [← fun_hv, ← fun_hv]
  exact he

/-- The transitions of the positions of `J + W`. -/
noncomputable def hGL {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) : GLk Hc k ↪o GLk Hc l :=
  lexSumEmb83 (hG Hc 0 e) (hG Hc 2 e)

theorem qv_hGL {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (x : GLk Hc k) :
    hvL Hc (hGL Hc e x) = hm Hc e (qv Hc x) := by
  induction x using Lex.rec with | _ x => ?_
  rcases x with x | x <;> rfl

/-- The relation of `λ` is carried by the hull maps. -/
theorem RZLk_map {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (v : S.Vertex) ρ σ
    (h : RZLk Hc k v ρ σ) :
    RZLk Hc l v ((W.template.onOrder (hG Hc 1 e)).onVertex v ρ)
      ((W.template.onOrder (hGL Hc e)).onVertex v σ) := by
  obtain ⟨l', g', hg', l'', q, hq, rfl, rfl, htag, hco⟩ := h
  refine ⟨l', hG Hc 1 e ∘ g', (hG Hc 1 e).strictMono.comp hg', l'', hGL Hc e ∘ q,
    (hGL Hc e).strictMono.comp hq, (SL.fs.realize_map (hG Hc 1 e) v ⟨l', g', hg'⟩).symm,
    (SL.fs.realize_map (hGL Hc e) v ⟨l'', q, hq⟩).symm, ?_, ?_⟩
  · simp only [Function.comp_apply, hv_hG]
    rw [fun_hm]
    refine (emb_rel1 (hm Hc e) _ _).2 ?_
    refine (emb_rel1 (Hull83.hullEmb (wit Hc k).v) _ _).1 ?_
    rw [Hull83.hullEmb_apply, ← fun_hv]
    exact htag
  · intro a
    simp only [Function.comp_apply, hv_hG]
    rw [fun_hm, fun1, qv_hGL]
    congr 1
    apply Hull83.hullVal_injective (wit Hc k).v
    refine ((fun1 (Hull83.hullEmb (L := SL.L) (wit Hc k).v) _ _).symm.trans ?_)
    rw [Hull83.hullEmb_apply, ← fun_hv, ← hvL_eq]
    exact hco a

end Level

/-- **The glued transports** (3364-3370): the finite-level factorizations glue over the chart
colimits (`OCol83.template_glue`) to embeddings determined by `RelJZ`/`RelZL`, every point has a
related image, and the glued maps are strong (`OCol83.template_glue_strong`: "the full component
map is a directed union of these strong maps"). -/
theorem xy_glued (Hc : Hulls83G SL) :
    ∃ (ι : XYιT Hc) (lam : XYlamT Hc), IsXYι Hc ι ∧ IsXYlam Hc lam ∧
      (∀ (I : Type u) [LinearOrder I] [Nonempty I] v, K.Strong (ι I v)) ∧
      (∀ (I : Type u) [LinearOrder I] [Nonempty I] v, K.Strong (lam I v)) ∧
      (∀ (I : Type u) [LinearOrder I] [Nonempty I] v x, ∃ y, RelJZ Hc I v x y) ∧
      (∀ (I : Type u) [LinearOrder I] [Nonempty I] v y, ∃ w, RelZL Hc I v y w) := by
  classical
  let F := W.template
  choose θ0' hθ0' using fun k => (level_emb Hc k).1
  choose θ1' hθ1' using fun k => (level_emb Hc k).2
  let θ0 := fun k v => θ0' k v
  let θ1 := fun k v => θ1' k v
  have hθ0 : ∀ k v, K.Strong (θ0 k v) ∧ (∀ ρ, RJZk Hc k v ρ (θ0 k v ρ)) ∧
      ∀ ρ ρ', RJZk Hc k v ρ ρ' → θ0 k v ρ = ρ' :=
    fun k v => ⟨(hθ0' k).1 v, (hθ0' k).2.1 v, (hθ0' k).2.2.1 v⟩
  have hθ1 : ∀ k v, K.Strong (θ1 k v) ∧ (∀ ρ, RZLk Hc k v ρ (θ1 k v ρ)) ∧
      ∀ ρ σ, RZLk Hc k v ρ σ → θ1 k v ρ = σ :=
    fun k v => ⟨(hθ1' k).1 v, (hθ1' k).2.1 v, (hθ1' k).2.2.1 v⟩
  have c0 : ∀ v {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x,
      θ0 l v ((F.onOrder (hG Hc 0 e)).onVertex v x) = (F.onOrder (hG Hc 1 e)).onVertex v (θ0 k v x) :=
    fun v k l e x => (hθ0 l v).2.2 _ _ (RJZk_map Hc e v _ _ ((hθ0 k v).2.1 x))
  have c1 : ∀ v {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x,
      θ1 l v ((F.onOrder (hG Hc 1 e)).onVertex v x) = (F.onOrder (hGL Hc e)).onVertex v (θ1 k v x) :=
    fun v k l e x => (hθ1 l v).2.2 _ _ (RZLk_map Hc e v _ _ ((hθ1 k v).2.1 x))
  have g0 := fun (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex) =>
    OCol83.template_glue F SL.fs (hG Hc 0) (hG_id Hc 0) (hG_comp Hc 0) I v (hG Hc 1) (Ch Hc 1 I)
      (chι Hc 1 I) (fun {s t} hst => OCol83.iota_compat (OCol83.phiH (hG Hc 1) I) (OCol83.phiH_comp (hG Hc 1) (hG_comp Hc 1) I) (OCol83.phiH_id (hG Hc 1) (hG_id Hc 1) I) hst) (θ0 · v) (c0 v)
  have g1 := fun (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex) =>
    OCol83.template_glue F SL.fs (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v (hGL Hc)
      (Ch Hc 0 I ⊕ₗ Ch Hc 2 I) (fun s => lexSumEmb83 (chι Hc 0 I s) (chι Hc 2 I s))
      (fun {s t} hst => by
        ext x
        induction x using Lex.rec with | _ x => ?_
        rcases x with x | x
        · exact congrArg (fun y => toLex (Sum.inl y)) (OCol83.iota_comp (OCol83.phiH (hG Hc 0) I) (OCol83.phiH_comp (hG Hc 0) (hG_comp Hc 0) I) (OCol83.phiH_id (hG Hc 0) (hG_id Hc 0) I) hst x)
        · exact congrArg (fun y => toLex (Sum.inr y)) (OCol83.iota_comp (OCol83.phiH (hG Hc 2) I) (OCol83.phiH_comp (hG Hc 2) (hG_comp Hc 2) I) (OCol83.phiH_id (hG Hc 2) (hG_id Hc 2) I) hst x))
      (θ1 · v) (c1 v)
  refine ⟨fun I _ _ v => (g0 I v).choose, fun I _ _ v => (g1 I v).choose, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · intro I _ _ v
    exact OCol83.template_glue_strong F SL.fs (hG Hc 0) (hG_id Hc 0) (hG_comp Hc 0) I v
      (Ch Hc 1 I) (chι Hc 1 I) (θ0 · v) _ (g0 I v).choose_spec (fun k => (hθ0 k v).1)
  · intro I _ _ v
    exact OCol83.template_glue_strong F SL.fs (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v
      (Ch Hc 0 I ⊕ₗ Ch Hc 2 I) (fun s => lexSumEmb83 (chι Hc 0 I s) (chι Hc 2 I s)) (θ1 · v) _
      (g1 I v).choose_spec (fun k => (hθ1 k v).1)
  · intro I _ _ v x
    obtain ⟨u, ρ, rfl⟩ := OCol83.template_cover F SL.fs (hG Hc 0) (hG_id Hc 0) (hG_comp Hc 0) I v x
    obtain ⟨l, g, hg, l', g', hg', rfl, -, he⟩ := (hθ0 _ v).2.1 ρ
    exact ⟨_, u, l, g, hg, l', g', hg', (SL.fs.realize_map (chι Hc 0 I u) v ⟨l, g, hg⟩).symm, rfl, he⟩
  · intro I _ _ v y
    obtain ⟨u, ρ, rfl⟩ := OCol83.template_cover F SL.fs (hG Hc 1) (hG_id Hc 1) (hG_comp Hc 1) I v y
    obtain ⟨l', g', hg', l'', q, hq, rfl, -, htag, hco⟩ := (hθ1 _ v).2.1 ρ
    exact ⟨_, u, l', g', hg', l'', q, hq, (SL.fs.realize_map (chι Hc 1 I u) v ⟨l', g', hg'⟩).symm,
      rfl, htag, hco⟩
  · intro I _ _ v x y ⟨u, l, g, hg, l', g', hg', hx, hy, he⟩
    subst hx hy
    have e1 := (SL.fs.realize_map (chι Hc 0 I u) v ⟨l, g, hg⟩).symm
    have e2 := SL.fs.realize_map (chι Hc 1 I u) v ⟨l', g', hg'⟩
    refine (congrArg _ e1).trans (((g0 I v).choose_spec u _).trans ?_)
    refine Eq.trans ?_ e2
    congr 1
    exact (hθ0 _ v).2.2 _ _ ⟨l, g, hg, l', g', hg', rfl, rfl, he⟩
  · intro I _ _ v y w ⟨u, l', g', hg', l'', q, hq, hy, hw, htag, hco⟩
    subst hy hw
    have e1 := (SL.fs.realize_map (chι Hc 1 I u) v ⟨l', g', hg'⟩).symm
    have e2 := SL.fs.realize_map (lexSumEmb83 (chι Hc 0 I u) (chι Hc 2 I u)) v ⟨l'', q, hq⟩
    refine (congrArg _ e1).trans (((g1 I v).choose_spec u _).trans ?_)
    refine Eq.trans ?_ e2
    congr 1
    exact (hθ1 _ v).2.2 _ _ ⟨l', g', hg', l'', q, hq, rfl, rfl, htag, hco⟩

/-- English (Lemma 8.3 proof, 3364-3366): "The evaluation and representation functions give both
directions of generation: X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H). Representation equalities
concern fixed finite tuples of terms and therefore hold in actual homogeneous samples." Every point
has a related image (`RelJZ`, `RelZL`: the representations exist in the witness samples), and the
related images form `τ`-embeddings (the atomic diagram of finitely many points is computed in one
witness sample, where `X → Y → L` are embeddings).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_XY_transport_general`. -/
theorem infra_83_XY_embed_general (Hc : Hulls83G SL) :
    ∃ (ι : XYιT Hc) (lam : XYlamT Hc), IsXYι Hc ι ∧ IsXYlam Hc lam := by
  obtain ⟨ι, lam, hι, hlam, -⟩ := xy_glued Hc
  exact ⟨ι, lam, hι, hlam⟩

end Charts83G
end AEC
end

/-! ### From infra_83_ba_mark_sample_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the sample mark realizes p_X, read back along toA.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Definition 8.1, aec.tex 3303): "for every arrow X → X', including an arrow between
eligible levels, p_{X'} is the free extension of p_X, after identifying the base by that arrow."
The sample is a marked pair, so its mark realizes `P.assign` (`MarkedPair.realizes`). Read through
`σ : bIdx ≃ M.bIdx` and restricted along `toA`, that is the type of `u_*` over `X_H`. -/
theorem infra_83_ba_mark_sample_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    {M : Type u} [SL.L.Structure M] (E : ExpWit83 SL.toSampleLangData83G DD M)
    (toA : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI))
      (W.asSystem E.Sm.M.hμ E.Sm.M.X))
    (htoA : W.permitted (X := D.X I hI) (Y := E.Sm.M.X) toA)
    (σ : D.bIdx I hI ≃ E.Sm.M.bIdx) :
    SameGaloisType
      ((asTuple E.Sm.M.incl E.Sm.M.incl_arrow (fun k => E.Sm.M.b (σ k))).restrict toA htoA)
      ((P.assign E.Sm.M.hμ E.Sm.M.X).restrict toA htoA)
      (σ.trans E.Sm.M.realEq) (Equiv.refl _) := by
  rcases E.Sm.M.realizes with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  have hRe : SameGaloisType
      (asTuple E.Sm.M.incl E.Sm.M.incl_arrow (fun k => E.Sm.M.b (σ k)))
      (P.assign E.Sm.M.hμ E.Sm.M.X) (σ.trans E.Sm.M.realEq) (Equiv.refl _) := by
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun i => ?_⟩
    obtain ⟨k, rfl⟩ := E.Sm.M.realEq.surjective i
    have hk : σ ((σ.trans E.Sm.M.realEq).symm (E.Sm.M.realEq k)) = k := by
      simp only [Equiv.symm_trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    have hk0 : E.Sm.M.realEq.symm (E.Sm.M.realEq k) = k := by
      simp only [Equiv.symm_apply_apply]
    let occOf (j : E.Sm.M.bIdx) : Occurrence K S (W.asSystem hρ top) :=
      ⟨(E.Sm.M.b j).1, f1.onVertex (E.Sm.M.b j).1 (E.Sm.M.b j).2⟩
    have hb := congrArg occOf hk
    have hb0 := congrArg occOf hk0
    have hvk := hv (E.Sm.M.realEq k)
    simp only [asTuple, Equiv.refl_symm] at hvk ⊢
    exact hb.trans (hb0.symm.trans hvk)
  exact infra_82_sameGalois_restrict_general toA htoA hRe

end
end AEC
end

/-! ### From infra_83_bm_chart_dom_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the partial chart match is a well-defined function on term-named positions.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The chart test of one side (J or W). A J-position is an `isChart 0` element. A W-position is
an `isChart 2` element outside `isChart 0`, the `wSlot` formula (aec.tex 3361 "a sequence ... in
each order sort"; `SampleLangData83G.slotθ`). `no = none` is the J test; `no = some (isChart 0)`
is the W test. -/
def ChartTest83 {L : FirstOrder.Language.{u, u}} {M : Type u} (inst : L.Structure M)
    (yes : L.Relations 1) (no : Option (L.Relations 1)) (x : M) : Prop :=
  @Language.Structure.RelMap L M inst 1 yes ![x] ∧
    match no with
    | none => True
    | some r => ¬ @Language.Structure.RelMap L M inst 1 r ![x]

/-- The chart test as a formula in the variables of a term. -/
def chartForm83 {L : FirstOrder.Language.{u, u}} {α : Type u}
    (yes : L.Relations 1) (no : Option (L.Relations 1)) (t : L.Term α) : L.Formula α :=
  match no with
  | none => yes.formula₁ t
  | some r => yes.formula₁ t ⊓ (r.formula₁ t).not

theorem chartForm83_realize {L : FirstOrder.Language.{u, u}} {M α : Type u} (inst : L.Structure M)
    (yes : L.Relations 1) (no : Option (L.Relations 1)) (t : L.Term α) (v : α → M) :
    @Language.Formula.Realize L M inst α (chartForm83 yes no t) v ↔
      ChartTest83 inst yes no (@Language.Term.realize L M inst α v t) := by
  letI : L.Structure M := inst
  cases no with
  | none =>
      simp only [chartForm83, ChartTest83, Language.Formula.realize_rel₁, and_true]
  | some r =>
      simp only [chartForm83, ChartTest83, Language.Formula.realize_rel₁,
        Language.Formula.realize_inf, Language.Formula.realize_not]

/-- Variables of a sub-bundle, read in a larger index set. -/
def bundleIncl83 {I : Type u} {n : ℕ} {s u : Finset I} (h : s ⊆ u) :
    {a // a ∈ s} × Fin n → {a // a ∈ u} × Fin n :=
  Prod.map (fun x => ⟨x.1, h x.2⟩) id

theorem chartDom83_tH_relabel {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc)
    {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I] {hI : #I ∈ D.T}
    {s u : Finset I} (hsu : s ⊆ u) (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)) :
    D.tH I hI u (t.relabel (bundleIncl83 hsu)) = D.tH I hI s t := by
  letI : SL.L.Structure (D.EH I hI) := D.lstr I hI
  unfold EvalCol83G.tH
  rw [Language.Term.realize_relabel]
  exact congrArg t.realize (funext fun _ => rfl)

theorem chartDom83_tv_relabel {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc)
    {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty I] {hI : #I ∈ D.T}
    {N : ℕ} {κ : Cardinal.{u}} (B : BMSample83 D.toEvalCol83G I hI N κ)
    {s u : Finset I} (hsu : s ⊆ u) (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)) :
    B.tv u (t.relabel (bundleIncl83 hsu)) = B.tv s t := by
  rw [BMSample83.tv, BMSample83.tv, Language.Term.realize_relabel]
  exact congrArg t.realize (funext fun _ => rfl)

/-- English (Lemma 8.3 proof, aec.tex 3376-3381): "Comparing two such positions requires at most
twice a fixed finite arity. ... The specified positions match those representing an actual tuple
u_* ∈ Y. ... The initial partial maps are order embeddings by the recorded comparisons." The
domain is the chart positions whose value in the evaluation is a term over some `s` with
`2|s| ≤ N`. On that domain there is a function to the sample chart positions, sending each such
position to the sample position named by the same term. Two representations give one sample
position (`BMSample83.transfer` of the equality, then injectivity of the chart map).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): one statement for both chart orders; the
sides differ by the chart test `ChartTest83` and the coordinate map (`cJ`, or `cL` on the `W`
summand).
interpretation: `BMSample83.transfer` is stated for a nonempty support. A term over the empty
index set is closed, so it is read on a singleton (`Nonempty I`); that needs `1 ≤ N`. The assembly
takes `N = 2(q + 2)` (aec.tex 3376, the bound per entry doubled for a comparison). -/
theorem infra_83_bm_chart_dom_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    (N : ℕ) (hN : 1 ≤ N) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    {src : Type u} [LinearOrder src] (cH : src → D.EH I hI)
    {tgt : Type u} [LinearOrder tgt] (cS : tgt → B.M) (cS_inj : Function.Injective cS)
    (yes : SL.L.Relations 1) (no : Option (SL.L.Relations 1))
    (hEH : ∀ a, ChartTest83 (D.lstr I hI) yes no (cH a))
    (hS : ∀ x, ChartTest83 B.str yes no x ↔ x ∈ Set.range cS) :
    ∃ (Dom : Set src) (f : Dom → tgt),
      (∀ a, a ∈ Dom ↔ ∃ (s : Finset I) (_ : 2 * s.card ≤ N)
          (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)), cH a = D.tH I hI s t) ∧
      ∀ (z : Dom) (s : Finset I) (hs : 2 * s.card ≤ N)
          (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)),
        cH z.1 = D.tH I hI s t → cS (f z) = B.tv s t := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty I›
  /- A support of size at most `N/2`, or a singleton when the term is closed. -/
  have hcarrier : ∀ (s : Finset I), 2 * s.card ≤ N →
      ∃ u : Finset I, u.Nonempty ∧ u.card ≤ N ∧ s ⊆ u := by
    intro s hs
    by_cases hne : s.Nonempty
    · exact ⟨s, hne, by omega, Finset.Subset.refl s⟩
    · refine ⟨{i0}, Finset.singleton_nonempty i0, by simpa [Finset.card_singleton] using hN, ?_⟩
      intro x hx
      exact (hne ⟨x, hx⟩).elim
  have htv : ∀ a s (hs : 2 * s.card ≤ N) (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)),
      cH a = D.tH I hI s t → ChartTest83 B.str yes no (B.tv s t) := by
    intro a s hs t ht
    obtain ⟨u, hne, hcard, hsu⟩ := hcarrier s hs
    let t' := t.relabel (bundleIncl83 hsu)
    have hterm : D.tH I hI u t' = cH a := (chartDom83_tH_relabel D hsu t).trans ht.symm
    letI : SL.L.Structure (D.EH I hI) := D.lstr I hI
    have hform : (chartForm83 yes no t').Realize (fun p => D.seq I hI p.1.1 p.2) := by
      rw [chartForm83_realize (D.lstr I hI)]
      have hr : @Language.Term.realize SL.L _ (D.lstr I hI) _
          (fun p => D.seq I hI p.1.1 p.2) t' = cH a := by
        simpa [EvalCol83G.tH] using hterm
      simpa [hr] using hEH a
    have hM := (B.transfer u hne hcard (chartForm83 yes no t')).1 hform
    rw [chartForm83_realize B.str] at hM
    have hrM : @Language.Term.realize SL.L _ B.str _
        (fun p => B.base (B.φ p.1.1) p.2) t' = B.tv s t := by
      rw [← chartDom83_tv_relabel D B hsu t, BMSample83.tv]
    simpa [hrM] using hM
  have heq : ∀ a (s1 : Finset I) (hs1 : 2 * s1.card ≤ N)
      (t1 : SL.L.Term ({a // a ∈ s1} × Fin SL.r))
      (s2 : Finset I) (hs2 : 2 * s2.card ≤ N)
      (t2 : SL.L.Term ({a // a ∈ s2} × Fin SL.r)),
      cH a = D.tH I hI s1 t1 → cH a = D.tH I hI s2 t2 → B.tv s1 t1 = B.tv s2 t2 := by
    intro a s1 hs1 t1 s2 hs2 t2 ht1 ht2
    have hpair : ∃ u : Finset I, u.Nonempty ∧ u.card ≤ N ∧ s1 ⊆ u ∧ s2 ⊆ u := by
      by_cases hne : (s1 ∪ s2).Nonempty
      · refine ⟨s1 ∪ s2, hne, ?_, Finset.subset_union_left, Finset.subset_union_right⟩
        exact (Finset.card_union_le s1 s2).trans (by omega)
      · refine ⟨{i0}, Finset.singleton_nonempty i0, by simpa [Finset.card_singleton] using hN, ?_, ?_⟩
        · intro x hx
          exact (hne ⟨x, Finset.mem_union_left s2 hx⟩).elim
        · intro x hx
          exact (hne ⟨x, Finset.mem_union_right s1 hx⟩).elim
    obtain ⟨u, hne, hcard, hs1u, hs2u⟩ := hpair
    let t1' := t1.relabel (bundleIncl83 hs1u)
    let t2' := t2.relabel (bundleIncl83 hs2u)
    have h1 : D.tH I hI u t1' = D.tH I hI u t2' :=
      (chartDom83_tH_relabel D hs1u t1).trans ((ht1.symm.trans ht2).trans
        (chartDom83_tH_relabel D hs2u t2).symm)
    let ψ : SL.L.Formula ({a // a ∈ u} × Fin SL.r) := t1'.equal t2'
    letI : SL.L.Structure (D.EH I hI) := D.lstr I hI
    have hE : ψ.Realize (fun p => D.seq I hI p.1.1 p.2) := by
      simp only [ψ, Language.Formula.realize_equal, EvalCol83G.tH] at h1 ⊢
      exact h1
    have hM := (B.transfer u hne hcard ψ).1 hE
    have htv1 := chartDom83_tv_relabel D B hs1u t1
    have htv2 := chartDom83_tv_relabel D B hs2u t2
    simp only [ψ, Language.Formula.realize_equal, BMSample83.tv] at hM
    exact htv1.symm.trans (hM.trans htv2)
  let Dom : Set src := {a | ∃ s : Finset I, ∃ _ : 2 * s.card ≤ N,
    ∃ t : SL.L.Term ({a // a ∈ s} × Fin SL.r), cH a = D.tH I hI s t}
  have hmem : ∀ a, a ∈ Dom ↔ ∃ s : Finset I, ∃ _ : 2 * s.card ≤ N,
      ∃ t : SL.L.Term ({a // a ∈ s} × Fin SL.r), cH a = D.tH I hI s t := by
    intro a
    simp [Dom]
  have hex : ∀ z : Dom, ∃ b : tgt, ∀ s (hs : 2 * s.card ≤ N)
      (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)),
      cH z.1 = D.tH I hI s t → cS b = B.tv s t := by
    intro z
    obtain ⟨s0, hs0, t0, ht0⟩ := (hmem z.1).1 z.2
    have hunique : ∃! b : tgt, cS b = B.tv s0 t0 := by
      obtain ⟨b, hb⟩ := (hS (B.tv s0 t0)).1 (htv z.1 s0 hs0 t0 ht0)
      exact ⟨b, hb, fun b' hb' => cS_inj (hb'.trans hb.symm)⟩
    obtain ⟨b, hb, -⟩ := hunique
    exact ⟨b, fun s hs t ht => hb.trans (heq z.1 s0 hs0 t0 s hs t ht0 ht)⟩
  refine ⟨Dom, fun z => Classical.choose (hex z), hmem, ?_⟩
  intro z s hs t ht
  exact Classical.choose_spec (hex z) s hs t ht

end
end AEC
end

/-! ### From infra_83_bm_elem_arrow_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: G carries the entry in L_H to the sample occurrence in L.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3382): "The host-order embedding identifies u with u_*."
`G` is substitution along `lexSumEmb83 φJ φW`, read through `genL` and `eL` (`hGdef`). Realization
commutes with that substitution (`realize_map`), so `G` carries `toLH y` to `toL` of the
occurrence whose representation is the image of the representation of `y`.
Piece of `infra_83_bm_elem_general`. -/
theorem infra_83_bm_elem_arrow_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) {M : Type u} [SL.L.Structure M] (E : ExpWit83 SL.toSampleLangData83G DD M)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α)
    (G : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.LH I hI)) (W.asSystem E.Sm.M.hμ E.Sm.L))
    (hGdef : ∀ v x, G.onVertex v (D.genL I hI v x) =
      E.Sm.eL v ((W.template.onOrder (Charts83G.lexSumEmb83 φJ φW)).onVertex v x))
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI)))
    (ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier)
    (u : SupportTerm (SL.fs.Lab y.1) (SL.fs.arity y.1) ((D.JH I hI).α ⊕ₗ (D.WH I hI).α))
    (hH : SL.fs.realize y.1 u =
      (D.genL I hI y.1).symm ((D.toLH I hI).onVertex y.1 y.2))
    (hS : SL.fs.realize y.1 ⟨u.label, (Charts83G.lexSumEmb83 φJ φW) ∘ u.pos,
        (Charts83G.lexSumEmb83 φJ φW).strictMono.comp u.increasing⟩ =
      (E.Sm.eL y.1).symm (E.Sm.toL.onVertex y.1 ys)) :
    G.onVertex y.1 ((D.toLH I hI).onVertex y.1 y.2) = E.Sm.toL.onVertex y.1 ys := by
  rw [← (D.genL I hI y.1).apply_symm_apply ((D.toLH I hI).onVertex y.1 y.2), ← hH, hGdef,
    SL.fs.realize_map, hS, (E.Sm.eL y.1).apply_symm_apply]

end
end AEC
end

/-! ### From infra_83_bm_elem_rep_coord_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the chart embedding sends the coordinates of the representation.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3374, 3378, 3382): "the positions representing u in
J_H + W_H"; "The specified positions match those representing an actual tuple u_* ∈ Y"; "The
host-order embedding identifies u with u_*." Each coordinate of the entry is a chart position.
`BMChartMatch83` sends it to the sample chart, and `ExpWit83.repL` reads that value back as the
position of the sample representation.
The equality is stated after `hlab : u.label = t'.label`, with `Fin.cast` along `hlab.symm`, so
`SupportTerm.ext_of_label_eq` applies to `t'` and the term pushed by `lexSumEmb83 φJ φW`.
Piece of `infra_83_bm_elem_rep_image_general`. -/
theorem infra_83_bm_elem_rep_coord_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α)
    (hm : BMChartMatch83 D B E φJ φW)
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I) (hs0 : s.Nonempty)
    (hs : 2 * s.card ≤ N)
    (ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier)
    (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)) (ht : D.occH I hI y = D.tH I hI s t)
    (hys : ∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
      D.occH I hI y = D.tH I hI s t → E.occ ⟨y.1, ys⟩ = B.tv s t)
    (u : SupportTerm (SL.fs.Lab y.1) (SL.fs.arity y.1) ((D.JH I hI).α ⊕ₗ (D.WH I hI).α))
    (hco : ∀ k : Fin (SL.fs.arity y.1 u.label),
      @Language.Structure.funMap SL.L _ (D.lstr I hI) 1 (SL.coord 2 k) ![D.occH I hI ⟨y.1, y.2⟩] =
        Sum.elim (D.cJH I hI) (D.cWH I hI) (ofLex (u.pos k)))
    (t' : SupportTerm (SL.fs.Lab y.1) (SL.fs.arity y.1) (E.Sm.J.α ⊕ₗ E.Sm.Wo.α))
    (hlab : u.label = t'.label)
    (hco' : ∀ k : Fin (SL.fs.arity y.1 t'.label),
      Language.Structure.funMap (SL.coord 2 k) ![E.occ ⟨y.1, ys⟩] = E.cL (t'.pos k)) :
    ∀ k : Fin (SL.fs.arity y.1 t'.label),
      t'.pos k = (Charts83G.lexSumEmb83 φJ φW)
        (u.pos (Fin.cast (congrArg (SL.fs.arity y.1) hlab.symm) k)) := by
  intro k
  -- `Fin.cast` along `hlab.symm : t'.label = u.label`.
  let k0 : Fin (SL.fs.arity y.1 u.label) := Fin.cast (congrArg (SL.fs.arity y.1) hlab.symm) k
  let tk : SL.L.Term ({a // a ∈ s} × Fin SL.r) :=
    Language.Term.func (SL.coord 2 (k0 : ℕ)) ![t]
  have hrealize : D.tH I hI s tk =
      Sum.elim (D.cJH I hI) (D.cWH I hI) (ofLex (u.pos k0)) := by
    have hfun : D.tH I hI s tk =
        @Language.Structure.funMap SL.L _ (D.lstr I hI) 1 (SL.coord 2 (k0 : ℕ)) ![D.tH I hI s t] := by
      simp only [EvalCol83G.tH, tk, Language.Term.realize_func]
      congr 1
      funext i
      fin_cases i
      simp [Matrix.cons_val_fin_one]
    rw [hfun, ← ht]
    simpa [show D.occH I hI y = D.occH I hI ⟨y.1, y.2⟩ from rfl] using hco k0
  have hchart : E.cL ((Charts83G.lexSumEmb83 φJ φW) (u.pos k0)) = B.tv s tk := by
    cases hx : ofLex (u.pos k0) with
    | inl z =>
      have hpos : u.pos k0 = toLex (Sum.inl z) := by rw [← toLex_ofLex (u.pos k0), hx]
      have hce : D.cJH I hI z = D.tH I hI s tk := by
        rw [hrealize, hpos, ofLex_toLex]
        rfl
      have hj := hm.1 s hs tk z hce
      have hem : (Charts83G.lexSumEmb83 φJ φW) (toLex (Sum.inl z)) =
          toLex (Sum.inl (φJ z)) := by
        simp [Charts83G.lexSumEmb83, OrderEmbedding.coe_ofStrictMono]
      rw [hpos, hem, E.cL_inl]
      exact hj
    | inr w =>
      have hpos : u.pos k0 = toLex (Sum.inr w) := by rw [← toLex_ofLex (u.pos k0), hx]
      have hce : D.cWH I hI w = D.tH I hI s tk := by
        rw [hrealize, hpos, ofLex_toLex]
        rfl
      have hw := hm.2 s hs tk w hce
      have hem : (Charts83G.lexSumEmb83 φJ φW) (toLex (Sum.inr w)) =
          toLex (Sum.inr (φW w)) := by
        simp [Charts83G.lexSumEmb83, OrderEmbedding.coe_ofStrictMono]
      rw [hpos, hem]
      exact hw
  have htv : B.tv s tk =
      Language.Structure.funMap (SL.coord 2 (k0 : ℕ)) ![E.occ ⟨y.1, ys⟩] := by
    have hmap : B.tv s tk =
        Language.Structure.funMap (SL.coord 2 (k0 : ℕ)) ![B.tv s t] := by
      simp only [BMSample83.tv, tk, Language.Term.realize_func]
      congr 1
      funext i
      fin_cases i
      simp [Matrix.cons_val_fin_one]
    rw [hmap, hys t ht]
  have hk : (k0 : ℕ) = k := by simp [k0, Fin.val_cast]
  rw [hk] at htv
  have hsample : B.tv s tk = E.cL (t'.pos k) := htv.trans (hco' k)
  exact (E.cL_inj (hchart.trans hsample)).symm

end
end AEC
end

/-! ### From infra_83_bm_elem_rep_host_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the J_H + W_H representation of an entry of Y_H.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3374): "the positions representing u in J_H + W_H."
`repLH` is that representation: a support term on `J_H + W_H` whose tag and coordinates are the
representation data of the entry, and whose realization is the preimage of `toLH y` under `genL`.
Piece of `infra_83_bm_elem_rep_general`. -/
theorem infra_83_bm_elem_rep_host_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) :
    ∃ u : SupportTerm (SL.fs.Lab y.1) (SL.fs.arity y.1) ((D.JH I hI).α ⊕ₗ (D.WH I hI).α),
      @Language.Structure.RelMap SL.L _ (D.lstr I hI) 1 (SL.repTag 2 y.1 u.label)
          ![D.occH I hI ⟨y.1, y.2⟩] ∧
        (∀ k : Fin (SL.fs.arity y.1 u.label),
          @Language.Structure.funMap SL.L _ (D.lstr I hI) 1 (SL.coord 2 k)
              ![D.occH I hI ⟨y.1, y.2⟩] =
            Sum.elim (D.cJH I hI) (D.cWH I hI) (ofLex (u.pos k))) ∧
        SL.fs.realize y.1 u = (D.genL I hI y.1).symm ((D.toLH I hI).onVertex y.1 y.2) := by
  exact D.repLH I hI y.1 y.2

end
end AEC
end

/-! ### From infra_83_bm_elem_term_exists_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: a supported entry is a term over the bundle of its support.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3378): "The specified positions match those representing an
actual tuple u_* ∈ Y." An entry of `Y_H` supported in `s` (`InSupp83`, and `2|s| ≤ N`) is a term
over the bundle of `s` (`occTerm`), read in the evaluation by `tH`.
Piece of `infra_83_bm_elem_term_general`. -/
theorem infra_83_bm_elem_term_exists_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (N : ℕ)
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I)
    (hs : 2 * s.card ≤ N) (hy : InSupp83 D.F I s (Sum.inr y.1) ((D.eY I hI y.1).symm y.2)) :
    ∃ t : SL.L.Term ({a // a ∈ s} × Fin SL.r), D.occH I hI y = D.tH I hI s t := by
  obtain ⟨t, ht⟩ := D.occTerm I hI y s hy
  exact ⟨t, by simpa [EvalCol83G.tH] using ht⟩

end
end AEC
end

/-! ### From infra_83_bm_elem_term_transfer_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: a formula over the bundle of s transfers from the evaluation to the sample.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3377-3378): "Take an actual sample homogeneous at these
arities, with a horizontal index set containing an order copy of H. The specified positions match
those representing an actual tuple u_* ∈ Y." Any formula over the bundle of `s` (`2|s| ≤ N`) holds
in the evaluation iff it holds in the sample at the `φ`-images (`BMSample83.transfer`). The vertex
sort of a term (`vtxH`, `ExpWit83.vtx`) and equality of two such terms are this fact.
Piece of `infra_83_bm_elem_term_general`. -/
theorem infra_83_bm_elem_term_transfer_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (s : Finset I) (hs0 : s.Nonempty) (hs : 2 * s.card ≤ N)
    (ψ : SL.L.Formula ({a // a ∈ s} × Fin SL.r)) :
    @Language.Formula.Realize SL.L _ (D.lstr I hI) _ ψ (fun p => D.seq I hI p.1.1 p.2) ↔
      ψ.Realize (fun p => B.base (B.φ p.1.1) p.2) := by
  have hc : s.card ≤ N := by omega
  exact B.transfer s hs0 hc ψ

end
end AEC
end

/-! ### From infra_83_bm_mark_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the matched mark is the sample mark.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3378, 3346, 3354): "The specified positions match those
representing an actual tuple u_* ∈ Y"; "Expand a sample by sorts for ... the mark"; "Designated
entries keep the necessary sorts nonempty". The mark entries of `Y_H` are the designated constants
(`Template83G.hmarkC`), so a matched entry of a mark entry is the corresponding entry of the
sample's mark (`ExpWit83.markC`, `ExpWit83.occ_inj`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_ba_match_general`. -/
theorem infra_83_bm_mark_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M) (hN : 2 ≤ N) :
    ∃ σ : D.bIdx I hI ≃ E.Sm.M.bIdx, ∀ k (s : Finset I), s.Nonempty → 2 * s.card ≤ N →
      ∀ ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj (D.b I hI k).1).carrier,
        (∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
          D.occH I hI (D.b I hI k) = D.tH I hI s t → E.occ ⟨(D.b I hI k).1, ys⟩ = B.tv s t) →
        E.Sm.M.b (σ k) = ⟨(D.b I hI k).1, ys⟩ := by
  classical
  obtain ⟨e, he⟩ := D.hmarkC I hI
  refine ⟨e.trans (E.Sm.M.realEq.trans (P.arity E.Sm.M.hμ E.Sm.M.X)).symm, ?_⟩
  intro k s hs hsN ys hys
  let t : SL.L.Term ({a // a ∈ s} × Fin SL.r) := Language.Term.func (SL.markC (e k)) Fin.elim0
  have h1 : D.occH I hI (D.b I hI k) = D.tH I hI s t := by
    rw [he k]
    show _ = @Language.Structure.funMap SL.L _ (D.lstr I hI) 0 (SL.markC (e k)) _
    congr 1
    funext i
    exact i.elim0
  have h2 := hys t h1
  apply E.occ_inj
  rw [h2]
  show E.occ _ = @Language.Structure.funMap SL.L _ B.str 0 (SL.markC (e k)) _
  rw [show (fun i : Fin 0 => (Fin.elim0 i : SL.L.Term ({a // a ∈ s} × Fin SL.r)).realize
      (fun p => B.base (B.φ p.1.1) p.2)) = ![] from funext fun i => i.elim0, E.markC (e k)]
  rfl

end
end AEC
end

/-! ### From infra_83_bm_ret_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the distinguished retraction indices of the matched sample.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3376-3378): "The positions representing r_i(u) in J_H, for the
λ distinguished retraction indices, require only the additional index i. ... The specified positions
match those representing an actual tuple u_* ∈ Y and its images under the corresponding actual
retractions." The retraction slot of the sample sequence at `φ(i)` is a retraction index `jdx i`
of the sample's Corollary 6.16 family (the slot formulas `slotθ` are in the colours, `Hulls83G.hθ`),
injectively (3348 "Distinct indices are retained as distinct indices").
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_ba_match_general`. -/
theorem infra_83_bm_ret_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (A : EvalCol83G SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 A I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M) (hN : 1 ≤ N) :
    ∃ jdx : I → E.AR.index, Function.Injective jdx ∧ ∀ i, E.ix (jdx i) = B.base (B.φ i) SL.retSlot := by
  classical
  have hret : ∀ i, Language.Structure.RelMap SL.isRet ![B.base (B.φ i) SL.retSlot] := by
    intro i
    have h1 : ({i} : Finset I).card = 1 := Finset.card_singleton i
    have hev := A.evaluates I hI 1 one_pos {i} h1
    have hθ := Hc.hθ 1 one_pos 0 SL.retSlot
    rw [← hev] at hθ
    have hE : @Language.Formula.Realize SL.L _ (A.lstr I hI) _ (SL.slotθ SL.retSlot)
        (fun _ => A.seq I hI i SL.retSlot) := by
      have := (@Language.Formula.realize_relabel SL.L _ (A.lstr I hI) _ _ _ _ _).1 hθ
      convert this using 2
      simp [Hull83.bundleOf, Finset.orderEmbOfFin_singleton]
    let ψ : SL.L.Formula ({a // a ∈ ({i} : Finset I)} × Fin SL.r) :=
      (SL.slotθ SL.retSlot).relabel (fun _ => (⟨i, Finset.mem_singleton_self i⟩, SL.retSlot))
    have hψ := (B.transfer {i} (Finset.singleton_nonempty i) (by rw [h1]; exact hN) ψ).1 (by
      show @Language.Formula.Realize SL.L _ (A.lstr I hI) _ ((SL.slotθ SL.retSlot).relabel _) _
      rw [@Language.Formula.realize_relabel SL.L _ (A.lstr I hI)]
      exact hE)
    have hM : (SL.slotθ SL.retSlot).Realize (fun _ => B.base (B.φ i) SL.retSlot) := by
      have := Language.Formula.realize_relabel.1 hψ
      exact this
    exact ((SL.toSampleLangData83G.realize_slotθ SL.retSlot _).1 hM).2.2.2 rfl
  choose jdx hjdx using fun i => (E.isRet _).1 (hret i)
  refine ⟨jdx, fun i j h => ?_, hjdx⟩
  have : B.base (B.φ i) SL.retSlot = B.base (B.φ j) SL.retSlot := by
    rw [← hjdx i, ← hjdx j, h]
  exact B.φ.injective (B.hinj SL.retSlot this)

end
end AEC
end

/-! ### From infra_83_bm_sample_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the actual homogeneous sample with an order copy of H.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A well-order embeds into any well-order of strictly larger cardinality.
interpretation (aec.tex 3377 "a horizontal index set containing an order copy of H"): the sample
index from `Hulls83G.hcW` is a well-order, taken larger than `#H`. -/
theorem infra_83_bm_ordinal_embed {I J : Type u} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder J] [WellFoundedLT J] (h : #I < #J) : Nonempty (I ↪o J) := by
  have hty : @Ordinal.type I (· < ·) _ < @Ordinal.type J (· < ·) _ := by
    refine lt_of_not_ge fun hle => ?_
    have hc := Ordinal.card_le_card hle
    simp only [Ordinal.card_type] at hc
    exact lt_irrefl _ (h.trans_le hc)
  obtain ⟨f⟩ := (Ordinal.type_le_iff' (r := (· < ·)) (s := (· < ·))).mp hty.le
  exact ⟨OrderEmbedding.ofStrictMono f fun a b hab => f.map_rel_iff.mpr hab⟩

/-- English (Lemma 8.3 proof, aec.tex 3377-3379): "Take an actual sample homogeneous at these arities,
with a horizontal index set containing an order copy of H. ... Choose the sample with order
saturation above λ." For every finite arity `N` and demand `κ` an admissible sample homogeneous
through `N` with saturation at least `κ` and an order embedding of `H` into its index order, so
that formulas over at most `N` indices of `H` transfer (`EvalCol83G.evaluates`, `Hulls83G.hcW`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): first piece of
`infra_83_ba_match_general`.
interpretation: aec.tex 3379 "Choose the sample with order saturation above λ" is the sample's
chart saturation `SL.sat`, already part of `Hulls83G.hcW`. -/
theorem infra_83_bm_sample_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (A : EvalCol83G SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) (N : ℕ)
    (κ : Cardinal.{u}) : Nonempty (BMSample83 A I hI N κ) := by
  let κ' : Cardinal.{u} := max κ (Order.succ #I)
  obtain ⟨Sm, hD, hbig, hwf, hhom⟩ := Hc.hcW N κ'
  haveI : WellFoundedLT Sm.α := hwf
  obtain ⟨M, inst, ⟨hAdm, hsz⟩, base, hinj, hcol⟩ := hD
  have hIα : #I < #Sm.α := (Order.lt_succ #I).trans_le ((le_max_right κ _).trans hbig)
  obtain ⟨φe⟩ := infra_83_bm_ordinal_embed hIα
  have transfer : ∀ (s : Finset I), s.Nonempty → s.card ≤ N →
      ∀ ψ : SL.L.Formula ({a // a ∈ s} × Fin SL.r),
        @Language.Formula.Realize SL.L _ (A.lstr I hI) _ ψ (fun p => A.seq I hI p.1.1 p.2) ↔
          @Language.Formula.Realize SL.L _ inst _ ψ (fun p => base (φe p.1.1) p.2) := by
    intro s hs hcard ψ
    letI : SL.L.Structure (A.EH I hI) := A.lstr I hI
    letI : SL.L.Structure M := inst
    have hm0 : 0 < s.card := Finset.card_pos.mpr hs
    have hs' : (s.map φe.toEmbedding).card = s.card := Finset.card_map _
    have hpos (a : I) (ha : a ∈ s) :
        s.orderEmbOfFin rfl ((s.orderIsoOfFin rfl).symm ⟨a, ha⟩) = a := by
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨a, ha⟩)
    let g : ({a // a ∈ s} × Fin SL.r) → Fin s.card × Fin SL.r :=
      Prod.map (⇑(s.orderIsoOfFin rfl).symm) id
    let φψ : SL.L.Formula (Fin s.card × Fin SL.r) := ψ.relabel g
    have hcompL : (fun p : {a // a ∈ s} × Fin SL.r => A.seq I hI p.1.1 p.2) =
        Hull83.bundleOf (A.seq I hI) s rfl ∘ g := by
      funext p
      rcases p with ⟨⟨a, ha⟩, j⟩
      change A.seq I hI a j =
        Hull83.bundleOf (A.seq I hI) s rfl ((s.orderIsoOfFin rfl).symm ⟨a, ha⟩, j)
      unfold Hull83.bundleOf
      rw [hpos a ha]
    have hcompR : (fun p : {a // a ∈ s} × Fin SL.r => base (φe p.1.1) p.2) =
        Hull83.bundleOf base (s.map φe.toEmbedding) hs' ∘ g := by
      funext p
      rcases p with ⟨⟨a, ha⟩, j⟩
      have hmap := Hull83.orderEmbOfFin_map φe s rfl hs'
      change base (φe a) j = Hull83.bundleOf base (s.map φe.toEmbedding) hs'
        ((s.orderIsoOfFin rfl).symm ⟨a, ha⟩, j)
      unfold Hull83.bundleOf
      rw [hmap, RelEmbedding.trans_apply, hpos a ha]
    have hL :=
      (@Language.Formula.realize_relabel SL.L _ (A.lstr I hI) _ _ ψ g
        (Hull83.bundleOf (A.seq I hI) s rfl)).symm
    have hR :=
      (@Language.Formula.realize_relabel SL.L _ inst _ _ ψ g
        (Hull83.bundleOf base (s.map φe.toEmbedding) hs')).symm
    have htpR : Hull83.tpCode (L := SL.L)
        (Hull83.bundleOf base (s.map φe.toEmbedding) hs') = Hc.c s.card hm0 := by
      rw [← hcol s.card (s.map φe.toEmbedding) hs', hhom s.card hm0 hcard _ hs']
    have hφ : φψ.Realize (Hull83.bundleOf (A.seq I hI) s rfl) ↔
        φψ.Realize (Hull83.bundleOf base (s.map φe.toEmbedding) hs') := by
      have heq := (A.evaluates I hI s.card hm0 s rfl).trans htpR.symm
      have hmem := Set.ext_iff.mp heq φψ
      unfold Hull83.tpCode at hmem
      rwa [Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hmem
    rw [hcompL, hcompR, hL, hR, hφ]
  exact ⟨{
    M := M
    str := inst
    α := Sm.α
    lo := inferInstance
    base := base
    φ := φe
    adm := hAdm
    hsat := (le_max_left κ (Order.succ #I)).trans (hbig.trans hsz)
    hinj := hinj
    transfer := transfer
  }⟩

end
end AEC
end

/-! ### From infra_83_bm_tr_arrow_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the host-order arrow induced by a chart embedding.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3382): "The host-order embedding identifies u with u_* and
embeds X_H into X." Substitution of positions along an order embedding of the chart
(aec.tex 2103 "Substitution of positions along an order embedding induces an arrow") is a system
arrow of the presentations `F(α) → F(β)`, read through the identifications `eX`, `eY` by
`conjugate83` (the same reading as `transport83`, for an arrow of shape `S`). One statement for
`X_H → X` (`φJ`, `genX`, `eJ`) and for `L_H → L` (`lexSumEmb83 φJ φW`, `genL`, `eL`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_bm_toA_general`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `hX` and `hY` say the identifications are
isomorphisms of systems (aec.tex 3364 "X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)"; aec.tex 3341
"choose a pair X = F(J)"; aec.tex 3343 "L = F(J + W)"), so they commute with the specified maps.
Discharged by `Template83G.genX_edge` / `genL_edge` and `Sample83G.eJ_edge` / `eL_edge`. -/
theorem infra_83_bm_tr_arrow_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    (X : W.Object μ hμ) (Y : W.Object ν hν)
    {α β : Type u} [LinearOrder α] [Nonempty α] [LinearOrder β] [Nonempty β] (φ : α ↪o β)
    (eX : ∀ v, ((W.template.present α).obj v).carrier ≃[K.τ]
      ((W.asSystem hμ X).obj v).carrier)
    (eY : ∀ v, ((W.template.present β).obj v).carrier ≃[K.τ]
      ((W.asSystem hν Y).obj v).carrier)
    (hX : ∀ i j (h : S.specified i j) (x : ((W.template.present α).obj i).carrier),
      (W.asSystem hμ X).edge h (eX i x) = eX j ((W.template.present α).edge h x))
    (hY : ∀ i j (h : S.specified i j) (x : ((W.template.present β).obj i).carrier),
      (W.asSystem hν Y).edge h (eY i x) = eY j ((W.template.present β).edge h x)) :
    ∃ f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y),
      ∀ v x, f.onVertex v (eX v x) =
        eY v ((W.template.onOrder φ).onVertex v x) :=
  ⟨conjugate83 (W.template.onOrder φ) eX eY hX hY,
    fun v x => conjugate83_apply (W.template.onOrder φ) eX eY hX hY v x⟩

end
end AEC
end

/-! ### From infra_83_bm_tr_comm_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the host-order arrows commute with the inclusions.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal Sum

/-- The chart embedding on `J_H` and the inclusion of `J` into `J + W` agree, on the left
summand, with the inclusion of `J_H` into `J_H + W_H` followed by `lexSumEmb83`. -/
theorem lexSumEmb83_left {A A' B B' : Type u}
    [LinearOrder A] [LinearOrder A'] [LinearOrder B] [LinearOrder B']
    (f : A ↪o A') (g : B ↪o B') :
    (sumLexEmbedLeftIncl A B).trans (Charts83G.lexSumEmb83 f g) =
      f.trans (sumLexEmbedLeftIncl A' B') := by
  refine RelEmbedding.ext fun a => ?_
  simp [sumLexEmbedLeftIncl, Charts83G.lexSumEmb83, OrderEmbedding.coe_ofStrictMono,
    RelEmbedding.trans_apply, ofLex_toLex]

/-- English (Lemma 8.3 proof, aec.tex 3382): "The host-order embedding identifies u with u_* and
embeds X_H into X." The two host-order arrows commute with `X_H → Y_H → L_H` and `X → Y → L`:
on generators this is `genXL` and `Sample83G.overX` together with naturality of substitution
along `φJ` and `lexSumEmb83 φJ φW`, and the presentations are bijective.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_bm_toA_general`. -/
theorem infra_83_bm_tr_comm_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    {M : Type u} [SL.L.Structure M] (E : ExpWit83 SL.toSampleLangData83G DD M)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α)
    (toA : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI))
      (W.asSystem E.Sm.M.hμ E.Sm.M.X))
    (G : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.LH I hI))
      (W.asSystem E.Sm.M.hμ E.Sm.L))
    (hA : ∀ v x, toA.onVertex v (D.genX I hI v x) =
      E.Sm.eJ v ((W.template.onOrder φJ).onVertex v x))
    (hG : ∀ v x, G.onVertex v (D.genL I hI v x) =
      E.Sm.eL v ((W.template.onOrder (Charts83G.lexSumEmb83 φJ φW)).onVertex v x)) :
    ∀ v x, G.onVertex v ((D.toLH I hI).onVertex v ((D.incl I hI).onVertex v x)) =
      E.Sm.toL.onVertex v (E.Sm.M.incl.onVertex v (toA.onVertex v x)) := by
  intro v x
  obtain ⟨z, rfl⟩ := (D.genX I hI v).surjective x
  rw [D.genXL I hI v z, hG, hA, E.Sm.overX]
  rw [← W.template.onOrder_comp (sumLexEmbedLeftIncl (D.JH I hI).α (D.WH I hI).α)
      (Charts83G.lexSumEmb83 φJ φW),
    ← W.template.onOrder_comp φJ (sumLexEmbedLeftIncl E.Sm.J.α E.Sm.Wo.α),
    lexSumEmb83_left φJ φW]

end
end AEC
end

/-! ### From infra_83_bm_tr_dd_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the host-order arrow preserves the distinguished data.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Definition 5.2(2), aec.tex 2103): "Fixed distinguished data are included in this
request." A fixed datum is a label on the empty list, so substitution along an order embedding
sends it to itself (`preserves_of_fixed`). The host-order arrow therefore preserves the
distinguished data.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `hSL : DDFixedAt` is the hypothesis of
`infra_83_evaluate_on_H_general`, threaded into `infra_83_bm_toA_general`. Without it the data of
an arbitrary scheme need not be the fixed terms of the presentation.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `hfixX` and `hfixY` say the data of the
two objects are those fixed terms through `eX` and `eY` (aec.tex 2103 "Fixed distinguished data
are included in this request"; aec.tex 3341 "choose a pair X = F(J)"; aec.tex 3343 "L = F(J + W)";
aec.tex 3364 "X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H)"). `preserves_of_fixed` needs the
objects to be the presentation itself; these clauses are the reading on `X_H`, `L_H`, `X`, and `L`. -/
theorem infra_83_bm_tr_dd_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R}
    (hSL : DDFixedAt DD SL.pres SL.ft)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν}
    {α β : Type u} [LinearOrder α] [Nonempty α] [LinearOrder β] [Nonempty β] (φ : α ↪o β)
    (eX : ∀ v, ((W.template.present α).obj v).carrier ≃[K.τ]
      ((W.asSystem hμ X).obj v).carrier)
    (eY : ∀ v, ((W.template.present β).obj v).carrier ≃[K.τ]
      ((W.asSystem hν Y).obj v).carrier)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    (hf : ∀ v x, f.onVertex v (eX v x) =
      eY v ((W.template.onOrder φ).onVertex v x))
    (hfixX : DDHostClause DD SL.ft hSL.choose X eX)
    (hfixY : DDHostClause DD SL.ft hSL.choose Y eY) :
    DD.Preserves f := by
  obtain ⟨σX, hX⟩ := hfixX
  obtain ⟨σY, hY⟩ := hfixY
  refine ⟨σX.trans σY.symm, fun i => ⟨?_, ?_⟩⟩
  · rw [Equiv.trans_apply, (hY (σY.symm (σX i))).1, Equiv.apply_symm_apply, (hX i).1]
  · have hmap := SL.fs.realize_map φ (SL.ft.vtx (σX i)) (SL.ft.term (σX i))
    have hsub : (⟨(SL.ft.term (σX i)).label,
        φ ∘ (SL.ft.term (σX i)).pos,
        φ.strictMono.comp (SL.ft.term (σX i)).increasing⟩ :
        SupportTerm (SL.fs.Lab (SL.ft.vtx (σX i))) (SL.fs.arity (SL.ft.vtx (σX i))) β) =
        SL.ft.term (σX i) :=
      SL.ft.eq_term (σX i) _ rfl
    rw [hsub] at hmap
    have hYd := (hY (σY.symm (σX i))).2
    rw [Equiv.apply_symm_apply] at hYd
    rw [(hX i).2, SystemArrow.mapOcc_mk, hf, hmap, ← hYd, Equiv.trans_apply]

end
end AEC
end

/-! ### From infra_83_bm_tr_strong_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the host-order arrow is componentwise strong.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3368-3370): "The vertex LS witnesses prove X_H → Y_H → L_H
componentwise strong over X_H → L_H. They also prove this for maps induced by order embeddings of
H, including mixed sizes. ... Since arrows of C are componentwise, these are underlying arrows."
The host-order arrow is a system arrow, hence componentwise strong (`SystemArrow.onVertex_strong`).
interpretation (Dec 9) of aec.tex 3368-3370: the vertex LS witnesses are the strongness of
`X_H → Y_H → L_H` and of the maps induced by order embeddings of `H`. This arrow is induced by an
order embedding of the chart, and its strongness is the system-arrow field. `hLS` is passed by the
assembly and is not consulted here.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_bm_toA_general`. -/
theorem infra_83_bm_tr_strong_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (hLS : D.VertexLS)
    {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y)) :
    ∀ v, K.Strong (f.onVertex v) :=
  f.onVertex_strong

end
end AEC
end

/-! ### From infra_83_charts_size_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the chart orders on H have the size of H and are padded.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The chart sorts are small: a hull of `k + 1` sample points is a quotient of the terms in
`(k + 1) · r` variables, so it has size at most `|L| + ℵ₀`. -/
theorem charts83_G_card_le {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (t : Fin 3) (k : ℕ) (κ : Cardinal.{u})
    (h0 : ℵ₀ ≤ κ) (hL : SL.L.card ≤ κ) : #(Charts83G.G Hc t k) ≤ κ := by
  refine (Cardinal.mk_subtype_le _).trans ?_
  refine (Cardinal.mk_le_of_surjective (Quotient.mk_surjective (s := Hull83.hullSetoid
    (L := SL.L) (Charts83G.wit Hc k).v))).trans ?_
  refine (Language.Term.card_le).trans (max_le h0 ?_)
  rw [Cardinal.mk_sum, Cardinal.lift_uzero]
  have hv : Cardinal.lift.{u} #(Fin (k + 1) × Fin SL.r) ≤ κ :=
    (Cardinal.lift_le_aleph0.2 (Cardinal.mk_le_aleph0 (α := Fin (k + 1) × Fin SL.r))).trans h0
  have hf : #(Σ i, SL.L.Functions i) ≤ κ := by
    refine le_trans ?_ hL
    rw [Language.card_eq_card_functions_add_card_relations, Cardinal.mk_sigma]
    simp only [Cardinal.lift_id]
    exact le_self_add
  exact (add_le_add hv hf).trans (Cardinal.add_eq_self h0).le

/-- The slot entries move along the transition maps (`hullMap` relabels variables). -/
theorem charts83_hG_slotEl {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (t : Fin 3) {k l : ℕ}
    (e : Fin (k + 1) ↪o Fin (l + 1)) (a : Fin (k + 1)) :
    Charts83G.hG Hc t e (Charts83G.slotEl Hc t k a) = Charts83G.slotEl Hc t l (e a) := rfl

/-- The slot entries are increasing (`Hc.hρ`, 3366). -/
theorem charts83_slotEl_mono {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (t : Fin 3) (k : ℕ) {a b : Fin (k + 1)}
    (hab : a < b) : Charts83G.slotEl Hc t k a < Charts83G.slotEl Hc t k b := by
  rw [Charts83G.lt_iff]
  have h := (SL.realize_slotρ (Charts83G.slot t) _ _).1
    (Hull83.witB_realize2 Hc.hJ Hc.hρ k hab (Charts83G.slot t))
  fin_cases t
  · exact h.1 rfl
  · exact h.2.1 rfl
  · exact h.2.2 rfl

/-- `I` embeds in each chart order through the slot entries of the singletons. -/
theorem charts83_coord_emb {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (t : Fin 3) (I : Type u) [LinearOrder I] :
    Nonempty (I ↪o Charts83G.Ch Hc t I) := by
  obtain ⟨g, -⟩ := OCol83.exists_coord_embedding (OCol83.phiH (Charts83G.hG Hc t) I)
    (OCol83.phiH_comp (Charts83G.hG Hc t) (Charts83G.hG_comp Hc t) I)
    (OCol83.phiH_id (Charts83G.hG Hc t) (Charts83G.hG_id Hc t) I)
    (fun s i hi => Charts83G.slotEl Hc t _ (OCol83.pos s i hi))
    (fun {s t'} hst i hi => by
      show Charts83G.hG Hc t (placeSucc hst s.2 t'.2) _ = _
      rw [charts83_hG_slotEl, OCol83.pos_place])
    (fun s i i' hi hi' hii' => charts83_slotEl_mono Hc t _ (OCol83.pos_strictMono s i i' hi hi' hii'))
  exact ⟨g⟩

/-- English (Lemma 8.3 proof, 3362-3366): "Let H be a well-order of a sufficiently closed input
size λ ... The increasing distinguished sequences pad the chart orders." On a well-order `I` with
`ℵ₀ ≤ |I|` and `|L| ≤ |I|` the chart orders `J_I, Z_I, W_I` and `J_I + W_I` have size `|I|` (at
most `|I|` finite subsets, each hull of size at most `|L| + ℵ₀`; at least `|I|` slot entries) and
are padded (the slot entries of the singletons form an increasing copy of `I`, by `Hc.hρ`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`. -/
theorem infra_83_charts_size_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (I : Type u) [LinearOrder I] [WellFoundedLT I]
    [Nonempty I] (h0 : ℵ₀ ≤ #I) (hL : SL.L.card ≤ #I) :
    (∀ t, #(Charts83G.Ch Hc t I) = #I ∧ IsPadded (Charts83G.Ch Hc t I)) ∧
    #(Charts83G.Ch Hc 0 I ⊕ₗ Charts83G.Ch Hc 2 I) = #I ∧
      IsPadded (Charts83G.Ch Hc 0 I ⊕ₗ Charts83G.Ch Hc 2 I) := by
  classical
  have hinf : Infinite I := Cardinal.infinite_iff.mpr h0
  have hpI : IsPadded I := ⟨⟨Set.univ, Cardinal.mk_univ, (Subrelation.wf (fun {a b} h => h)
    (InvImage.wf (fun x : (Set.univ : Set I) => x.1) wellFounded_lt))⟩⟩
  have hc : ∀ t, #(Charts83G.Ch Hc t I) = #I := by
    intro t
    refine le_antisymm ?_ (Cardinal.mk_le_of_injective (charts83_coord_emb Hc t I).some.injective)
    refine (OCol83.card_col_le (OCol83.phiH (Charts83G.hG Hc t) I)
      (OCol83.phiH_comp (Charts83G.hG Hc t) (Charts83G.hG_comp Hc t) I) #I (fun s => charts83_G_card_le Hc t _ _ h0 hL)).trans ?_
    refine (mul_le_mul_left (Cardinal.mk_subtype_le _) _).trans ?_
    rw [Cardinal.mk_finset_of_infinite]
    exact (Cardinal.mul_eq_self h0).le
  have hs : #(Charts83G.Ch Hc 0 I ⊕ₗ Charts83G.Ch Hc 2 I) = #I := by
    show #(Charts83G.Ch Hc 0 I ⊕ Charts83G.Ch Hc 2 I) = #I
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, hc, hc]
    exact Cardinal.add_eq_self h0
  refine ⟨fun t => ⟨hc t, General.isPadded_of_embedding hpI (charts83_coord_emb Hc t I).some (hc t)⟩, hs, ?_⟩
  exact General.isPadded_of_embedding hpI ((charts83_coord_emb Hc 0 I).some.trans
    (OrderEmbedding.ofStrictMono (fun x => toLex (Sum.inl x)) (fun a b h => Sum.Lex.inl_lt_inl_iff.2 h))) hs

/-- Chart orders retain the input cardinal and padding for any padded input order; well-foundedness
is needed only when padding must be obtained from the input itself. -/
theorem infra_83_charts_size_padded {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R} (Hc : Hulls83G SL) (I : Type u) [LinearOrder I]
    [Nonempty I] (hI : IsPadded I) (h0 : ℵ₀ ≤ #I) (hL : SL.L.card ≤ #I) :
    ∀ t, #(Charts83G.Ch Hc t I) = #I ∧ IsPadded (Charts83G.Ch Hc t I) := by
  classical
  have hinf : Infinite I := Cardinal.infinite_iff.mpr h0
  have hc : ∀ t, #(Charts83G.Ch Hc t I) = #I := by
    intro t
    refine le_antisymm ?_ (Cardinal.mk_le_of_injective (charts83_coord_emb Hc t I).some.injective)
    refine (OCol83.card_col_le (OCol83.phiH (Charts83G.hG Hc t) I)
      (OCol83.phiH_comp (Charts83G.hG Hc t) (Charts83G.hG_comp Hc t) I)
      #I (fun s => charts83_G_card_le Hc t _ _ h0 hL)).trans ?_
    refine (mul_le_mul_left (Cardinal.mk_subtype_le _) _).trans ?_
    rw [Cardinal.mk_finset_of_infinite]
    exact (Cardinal.mul_eq_self h0).le
  intro t
  exact ⟨hc t, General.isPadded_of_embedding hI (charts83_coord_emb Hc t I).some (hc t)⟩

end
end AEC
end

/-! ### From infra_83_insupp_incl_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: support on X_H passes along the inclusion to Y_H.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3376, 3383): "The positions representing r_i(u) in J_H ...
require only the additional index i"; "their representing positions were included in the partial
matching." `retSupp` places `r_i(y)` in the `X_H` presentation (`Sum.inl`). The inclusion
`X_H → Y_H` is the presentation's specified inclusion, so the same finite suborder supports
`(incl).onVertex` on the `Y_H` side (`Sum.inr`).
Piece of `infra_83_bm_img_general`. -/
theorem infra_83_insupp_incl_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (v : S.Vertex) (s : Finset I)
    (x : ((W.asSystem (D.hT.1 hI) (D.X I hI)).obj v).carrier)
    (hx : InSupp83 D.F I s (Sum.inl v) ((D.eX I hI v).symm x)) :
    InSupp83 D.F I s (Sum.inr v)
      ((D.eY I hI v).symm ((D.incl I hI).onVertex v x)) := by
  obtain ⟨hne, z, hz⟩ := hx
  let hspec : S.doubled.specified (Sum.inl v) (Sum.inr v) := by rfl
  refine ⟨hne, ((D.F.present {a // a ∈ s}).edge hspec) z, ?_⟩
  have hnat := DFunLike.congr_fun ((D.F.onOrder (OrderEmbedding.subtype (· ∈ s))).comm hspec) z
  simp only [Language.Embedding.comp_apply] at hnat
  rw [hz] at hnat
  have hpres := (D.hpres I hI).1 v ((D.eX I hI v).symm x)
  rw [Language.Equiv.apply_symm_apply] at hpres
  rw [← hnat] at hpres
  exact (D.eY I hI v).eq_symm_apply.2 hpres.symm

end
end AEC
end

/-! ### From infra_83_XY_natural_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the transports commute with the specified maps and the order maps.
-/


namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R}

section Helpers

variable (Hc : Hulls83G SL)

theorem RJZk_edge {k : ℕ} {i j : S.Vertex} (h : S.specified i j) ρ ρ' (hR : RJZk Hc k i ρ ρ') :
    RJZk Hc k j ((W.template.present (G Hc 0 k)).edge h ρ)
      ((W.template.present (G Hc 1 k)).edge h ρ') := by
  obtain ⟨θ, -, h1, h2, he⟩ := (level_emb Hc k).1
  have := h1 j ((W.template.present (G Hc 0 k)).edge h ρ)
  rwa [he, h2 i ρ ρ' hR] at this

theorem RZLk_edge {k : ℕ} {i j : S.Vertex} (h : S.specified i j) ρ σ (hR : RZLk Hc k i ρ σ) :
    RZLk Hc k j ((W.template.present (G Hc 1 k)).edge h ρ)
      ((W.template.present (GLk Hc k)).edge h σ) := by
  obtain ⟨θ, -, h1, h2, he⟩ := (level_emb Hc k).2
  have := h1 j ((W.template.present (G Hc 1 k)).edge h ρ)
  rwa [he, h2 i ρ σ hR] at this

theorem relJZ_of (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex) (u : OCol83.Idx I) ρ ρ'
    (hR : RJZk Hc u.1.card.pred v ρ ρ') :
    RelJZ Hc I v ((W.template.onOrder (chι Hc 0 I u)).onVertex v ρ)
      ((W.template.onOrder (chι Hc 1 I u)).onVertex v ρ') := by
  obtain ⟨l, g, hg, l', g', hg', rfl, rfl, he⟩ := hR
  exact ⟨u, l, g, hg, l', g', hg', (SL.fs.realize_map _ v ⟨l, g, hg⟩).symm,
    (SL.fs.realize_map _ v ⟨l', g', hg'⟩).symm, he⟩

theorem relJZ_to (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex) x y
    (hR : RelJZ Hc I v x y) : ∃ (u : OCol83.Idx I) (ρ : _) (ρ' : _), RJZk Hc u.1.card.pred v ρ ρ' ∧
      (W.template.onOrder (chι Hc 0 I u)).onVertex v ρ = x ∧
      (W.template.onOrder (chι Hc 1 I u)).onVertex v ρ' = y := by
  obtain ⟨u, l, g, hg, l', g', hg', rfl, rfl, he⟩ := hR
  exact ⟨u, _, _, ⟨l, g, hg, l', g', hg', rfl, rfl, he⟩, SL.fs.realize_map _ v ⟨l, g, hg⟩,
    SL.fs.realize_map _ v ⟨l', g', hg'⟩⟩

theorem relZL_of (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex) (u : OCol83.Idx I) ρ σ
    (hR : RZLk Hc u.1.card.pred v ρ σ) :
    RelZL Hc I v ((W.template.onOrder (chι Hc 1 I u)).onVertex v ρ)
      ((W.template.onOrder (lexSumEmb83 (chι Hc 0 I u) (chι Hc 2 I u))).onVertex v σ) := by
  obtain ⟨l', g', hg', l'', q, hq, rfl, rfl, htag, hco⟩ := hR
  exact ⟨u, l', g', hg', l'', q, hq, (SL.fs.realize_map _ v ⟨l', g', hg'⟩).symm,
    (SL.fs.realize_map _ v ⟨l'', q, hq⟩).symm, htag, hco⟩

theorem relZL_to (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex) y w
    (hR : RelZL Hc I v y w) : ∃ (u : OCol83.Idx I) (ρ : _) (σ : _), RZLk Hc u.1.card.pred v ρ σ ∧
      (W.template.onOrder (chι Hc 1 I u)).onVertex v ρ = y ∧
      (W.template.onOrder (lexSumEmb83 (chι Hc 0 I u) (chι Hc 2 I u))).onVertex v σ = w := by
  obtain ⟨u, l', g', hg', l'', q, hq, rfl, rfl, htag, hco⟩ := hR
  exact ⟨u, _, _, ⟨l', g', hg', l'', q, hq, rfl, rfl, htag, hco⟩,
    SL.fs.realize_map _ v ⟨l', g', hg'⟩, SL.fs.realize_map _ v ⟨l'', q, hq⟩⟩

end Helpers

/-- English (Lemma 8.3 proof, 3368-3369): "The vertex LS witnesses prove X_H → Y_H → L_H
componentwise strong over X_H → L_H. They also prove this for maps induced by order embeddings of
H, including mixed sizes." The transports are system arrows (they commute with the specified maps,
3369 "Since arrows of C are componentwise, these are underlying arrows") and are natural in `I`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_XY_transport_general`. -/
theorem infra_83_XY_natural_general (Hc : Hulls83G SL) (ι : XYιT Hc) (lam : XYlamT Hc)
    (hι : IsXYι Hc ι) (hlam : IsXYlam Hc lam) :
    (∀ (I : Type u) [LinearOrder I] [Nonempty I] {i j : S.Vertex} (h : S.specified i j),
      (ι I j).comp ((W.template.present (Ch Hc 0 I)).edge h) =
        ((W.template.present (Ch Hc 1 I)).edge h).comp (ι I i)) ∧
    (∀ (I : Type u) [LinearOrder I] [Nonempty I] {i j : S.Vertex} (h : S.specified i j),
      (lam I j).comp ((W.template.present (Ch Hc 1 I)).edge h) =
        ((W.template.present (Ch Hc 0 I ⊕ₗ Ch Hc 2 I)).edge h).comp (lam I i)) ∧
    ∀ (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J]
      (f : I ↪o J) v x,
      ι J v ((W.template.onOrder (chMap Hc 0 f)).onVertex v x) =
        (W.template.onOrder (chMap Hc 1 f)).onVertex v (ι I v x) := by
  obtain ⟨-, -, -, -, -, -, tot, totl⟩ := xy_glued Hc
  have comm1 : ∀ {A B : SystemObject K S} (f : SystemArrow K S A B) {i j : S.Vertex}
      (h : S.specified i j) x, f.onVertex j (A.edge h x) = B.edge h (f.onVertex i x) := by
    intro A B f i j h x; exact congrFun (congrArg DFunLike.coe (f.comm h)) x
  refine ⟨fun I _ _ i j h => ?_, fun I _ _ i j h => ?_, fun I J _ _ _ _ f v x => ?_⟩
  · ext x
    obtain ⟨y, hy⟩ := tot I i x
    show ι I j ((W.template.present (Ch Hc 0 I)).edge h x) =
      (W.template.present (Ch Hc 1 I)).edge h (ι I i x)
    rw [hι I i x y hy]
    obtain ⟨u, ρ, ρ', hR, rfl, rfl⟩ := relJZ_to Hc I i x y hy
    rw [← comm1, ← comm1]
    exact hι I j _ _ (relJZ_of Hc I j u _ _ (RJZk_edge Hc h ρ ρ' hR))
  · ext y
    obtain ⟨w, hw⟩ := totl I i y
    show lam I j ((W.template.present (Ch Hc 1 I)).edge h y) =
      (W.template.present (Ch Hc 0 I ⊕ₗ Ch Hc 2 I)).edge h (lam I i y)
    rw [hlam I i y w hw]
    obtain ⟨u, ρ, σ, hR, rfl, rfl⟩ := relZL_to Hc I i y w hw
    rw [← comm1, ← comm1]
    exact hlam I j _ _ (relZL_of Hc I j u _ _ (RZLk_edge Hc h ρ σ hR))
  · obtain ⟨y, hy⟩ := tot I v x
    rw [hι I v x y hy]
    obtain ⟨u, ρ, ρ', hR, rfl, rfl⟩ := relJZ_to Hc I v x y hy
    have hc : ∀ t : Fin 3, (chι Hc t I u).trans (chMap Hc t f) =
        (hG Hc t (indexCast f u)).trans (chι Hc t J (imageIndex f u)) := fun t =>
      RelEmbedding.ext fun z => rfl
    rw [← W.template.onOrder_comp, ← W.template.onOrder_comp, hc 0, hc 1, W.template.onOrder_comp,
      W.template.onOrder_comp]
    exact hι J v _ _ (relJZ_of Hc J v _ _ _ (RJZk_map Hc (indexCast f u) v ρ ρ' hR))


end Charts83G
end AEC
end

/-! ### From infra_83_XY_strong_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the transports are strong.
-/


namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R}

/-- English (Lemma 8.3 proof, 3368-3370): "The vertex LS witnesses prove X_H → Y_H → L_H
componentwise strong over X_H → L_H. ... Each witness model is an isomorphic copy of its sample
model, and the full component map is a directed union of these strong maps." The maps are the
glued ones of `xy_glued` (every point has a related image), whose finite levels are strong by
coherence over the strong sample maps `X → Y → L`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_XY_transport_general`. -/
theorem infra_83_XY_strong_general (Hc : Hulls83G SL) (ι : XYιT Hc) (lam : XYlamT Hc)
    (hι : IsXYι Hc ι) (hlam : IsXYlam Hc lam) :
    (∀ (I : Type u) [LinearOrder I] [Nonempty I] v, K.Strong (ι I v)) ∧
      ∀ (I : Type u) [LinearOrder I] [Nonempty I] v, K.Strong (lam I v) := by
  obtain ⟨ι', lam', hι', hlam', hs, hsl, tot, totl⟩ := xy_glued Hc
  refine ⟨fun I _ _ v => ?_, fun I _ _ v => ?_⟩
  · have e : ι I v = ι' I v := Language.Embedding.ext fun x => by
      obtain ⟨y, hy⟩ := tot I v x
      exact (hι I v x y hy).trans (hι' I v x y hy).symm
    rw [e]
    exact hs I v
  · have e : lam I v = lam' I v := Language.Embedding.ext fun y => by
      obtain ⟨w, hw⟩ := totl I v y
      exact (hlam I v y w hw).trans (hlam' I v y w hw).symm
    rw [e]
    exact hsl I v

end Charts83G
end AEC
end

/-! ### From infra_83_bm_chart_mono_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the partial chart match is an order embedding.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3376-3381): "Comparing two such positions requires at most
twice a fixed finite arity. ... The initial partial maps are order embeddings by the recorded
comparisons." The partial chart function is strictly monotone: the chart order of two term-named
positions is the formula `chartLt` on their terms, `BMSample83.transfer` moves it to the sample,
and `ExpWit83.lt0` / `lt2` read that as the sample order. Hence the domain order-embeds into the
sample chart. A closed term is read on a singleton, which is why the statement has `1 ≤ N`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): one statement for both chart orders. -/
theorem infra_83_bm_chart_mono_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    (N : ℕ) (hN : 1 ≤ N) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    {src : Type u} [LinearOrder src] (cH : src → D.EH I hI)
    {tgt : Type u} [LinearOrder tgt] (cS : tgt → B.M)
    (Dom : Set src) (f : Dom → tgt)
    (hmem : ∀ a, a ∈ Dom ↔ ∃ (s : Finset I) (_ : 2 * s.card ≤ N)
        (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)), cH a = D.tH I hI s t)
    (hagree : ∀ (z : Dom) (s : Finset I) (hs : 2 * s.card ≤ N)
        (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)),
        cH z.1 = D.tH I hI s t → cS (f z) = B.tv s t)
    (cLt : SL.L.Relations 2)
    (hord : ∀ a b, @Language.Structure.RelMap SL.L _ (D.lstr I hI) 2 cLt ![cH a, cH b] ↔ a < b)
    (hordS : ∀ a b, @Language.Structure.RelMap SL.L _ B.str 2 cLt ![cS a, cS b] ↔ a < b) :
    ∃ e : Dom ↪o tgt, ∀ z, e z = f z := by
  obtain ⟨i0⟩ := ‹Nonempty I›
  have hmono : StrictMono f := by
    intro z1 z2 hlt
    obtain ⟨s1, hs1, t1, ht1⟩ := (hmem z1.1).1 z1.2
    obtain ⟨s2, hs2, t2, ht2⟩ := (hmem z2.1).1 z2.2
    have hpair : ∃ u : Finset I, u.Nonempty ∧ u.card ≤ N ∧ s1 ⊆ u ∧ s2 ⊆ u := by
      by_cases hne : (s1 ∪ s2).Nonempty
      · exact ⟨s1 ∪ s2, hne, (Finset.card_union_le s1 s2).trans (by omega),
          Finset.subset_union_left, Finset.subset_union_right⟩
      · exact ⟨{i0}, Finset.singleton_nonempty i0, by simpa [Finset.card_singleton] using hN,
          fun x hx => (hne ⟨x, Finset.mem_union_left s2 hx⟩).elim,
          fun x hx => (hne ⟨x, Finset.mem_union_right s1 hx⟩).elim⟩
    obtain ⟨u, hne, hcard, h1u, h2u⟩ := hpair
    let t1' := t1.relabel (bundleIncl83 h1u)
    let t2' := t2.relabel (bundleIncl83 h2u)
    let ψ : SL.L.Formula ({a // a ∈ u} × Fin SL.r) := cLt.formula₂ t1' t2'
    letI : SL.L.Structure (D.EH I hI) := D.lstr I hI
    have hE : ψ.Realize (fun p => D.seq I hI p.1.1 p.2) := by
      simp only [ψ, Language.Formula.realize_rel₂]
      have e1 : Language.Term.realize (fun p => D.seq I hI p.1.1 p.2) t1' = cH z1.1 := by
        simpa [EvalCol83G.tH, t1'] using (chartDom83_tH_relabel D h1u t1).trans ht1.symm
      have e2 : Language.Term.realize (fun p => D.seq I hI p.1.1 p.2) t2' = cH z2.1 := by
        simpa [EvalCol83G.tH, t2'] using (chartDom83_tH_relabel D h2u t2).trans ht2.symm
      simpa [e1, e2] using (hord z1.1 z2.1).2 (Subtype.coe_lt_coe.mp hlt)
    have hM := (B.transfer u hne hcard ψ).1 hE
    simp only [ψ, Language.Formula.realize_rel₂] at hM
    have v1 : Language.Term.realize (fun p => B.base (B.φ p.1.1) p.2) t1' = cS (f z1) := by
      rw [hagree z1 s1 hs1 t1 ht1, ← chartDom83_tv_relabel D B h1u t1, BMSample83.tv]
    have v2 : Language.Term.realize (fun p => B.base (B.φ p.1.1) p.2) t2' = cS (f z2) := by
      rw [hagree z2 s2 hs2 t2 ht2, ← chartDom83_tv_relabel D B h2u t2, BMSample83.tv]
    rw [v1, v2] at hM
    exact (hordS (f z1) (f z2)).1 hM
  exact ⟨OrderEmbedding.ofStrictMono f hmono, fun _ => rfl⟩

end
end AEC
end

/-! ### From infra_83_bm_img_sample_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the sample retraction is the retFn term of the matched entry.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3376, 3383): "The positions representing r_i(u) in J_H ...
require only the additional index i"; "The images of u_* under the λ selected actual retractions
belong to the embedded X_H." The retraction of the entry, read in `Y_H`, is `retFn` at the new
index `i` applied to a term for the entry over `s`. In the sample that term is the actual
retraction `r_(jdx i)(y_*)`, by `hretEval`, `hjdx`, and `ExpWit83.retEval`.
Piece of `infra_83_bm_img_general`. -/
theorem infra_83_bm_img_sample_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (jdx : I → E.AR.index) (hjdx : ∀ i, E.ix (jdx i) = B.base (B.φ i) SL.retSlot)
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I) (hs0 : s.Nonempty)
    (hs : 2 * (s.card + 1) ≤ N) (hy : InSupp83 D.F I s (Sum.inr y.1) ((D.eY I hI y.1).symm y.2))
    (ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier)
    (hys : ∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
      D.occH I hI y = D.tH I hI s t → E.occ ⟨y.1, ys⟩ = B.tv s t)
    (i : I) :
    ∃ tr : SL.L.Term ({a // a ∈ insert i s} × Fin SL.r),
      D.occH I hI ⟨y.1, (D.incl I hI).onVertex y.1 (D.ret I hI i y.1 y.2)⟩ =
          D.tH I hI (insert i s) tr ∧
        B.tv (insert i s) tr =
          E.occ ⟨y.1, E.Sm.M.incl.onVertex y.1
            ((E.AR.retr (jdx i)).onVertex y.1 ys)⟩ := by
  letI : SL.L.Structure (D.EH I hI) := D.lstr I hI
  have hs1 : 2 * s.card ≤ N := by omega
  obtain ⟨t, ht⟩ := infra_83_bm_elem_term_exists_general D I hI N y s hs1 hy
  let g : ({a // a ∈ s} × Fin SL.r) → ({a // a ∈ insert i s} × Fin SL.r) :=
    fun p => (⟨p.1.1, Finset.mem_insert_of_mem p.1.2⟩, p.2)
  let ivar : {a // a ∈ insert i s} × Fin SL.r :=
    (⟨i, Finset.mem_insert_self i s⟩, SL.retSlot)
  let tr : SL.L.Term ({a // a ∈ insert i s} × Fin SL.r) :=
    Language.Term.func (SL.retFn y.1) ![Language.Term.var ivar, t.relabel g]
  refine ⟨tr, ?_, ?_⟩
  · have hargs : (fun j => Language.Term.realize (fun p => D.seq I hI p.1.1 p.2)
          (![Language.Term.var ivar, t.relabel g] j)) =
        ![D.seq I hI i SL.retSlot,
          Language.Term.realize (fun p => D.seq I hI p.1.1 p.2) t] := by
      funext j
      fin_cases j
      · simp [Language.Term.realize_var, ivar]
      · dsimp
        simp only [Language.Term.realize_relabel]
        apply congrArg (fun v => Language.Term.realize v t)
        funext p
        rfl
    have hret := D.hretEval I hI i y.1 y.2
    rw [show D.occH I hI ⟨y.1, y.2⟩ = D.occH I hI y from rfl, ht, EvalCol83G.tH] at hret
    simp only [EvalCol83G.tH, tr, Language.Term.realize_func, hargs, hret]
  · have hargs : (fun j => Language.Term.realize (fun p => B.base (B.φ p.1.1) p.2)
          (![Language.Term.var ivar, t.relabel g] j)) =
        ![E.ix (jdx i), E.occ ⟨y.1, ys⟩] := by
      funext j
      fin_cases j
      · simp [Language.Term.realize_var, ivar, hjdx]
      · dsimp
        simp only [Language.Term.realize_relabel]
        have : Language.Term.realize ((fun p => B.base (B.φ p.1.1) p.2) ∘ g) t = B.tv s t := by
          simp only [BMSample83.tv]
          apply congrArg (fun v => Language.Term.realize v t)
          funext p
          rfl
        rw [this]
        exact (hys t ht).symm
    simp only [BMSample83.tv, tr, Language.Term.realize_func, hargs]
    exact E.retEval (jdx i) y.1 ys

end
end AEC
end

/-! ### From infra_83_bm_elem_rep_label_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the representation label of the entry is the label of the sample occurrence.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3374, 3378): "the positions representing u in J_H + W_H";
"The specified positions match those representing an actual tuple u_* ∈ Y." The representation tag
of the entry (`repLH`, read on `occH y`) transfers along the term `t` to the sample, and the sample
representation has a unique label (`ExpWit83.repL`).
Piece of `infra_83_bm_elem_rep_image_general`. -/
theorem infra_83_bm_elem_rep_label_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I) (hs0 : s.Nonempty)
    (hs : 2 * s.card ≤ N)
    (ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier)
    (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)) (ht : D.occH I hI y = D.tH I hI s t)
    (hys : ∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
      D.occH I hI y = D.tH I hI s t → E.occ ⟨y.1, ys⟩ = B.tv s t)
    (u : SupportTerm (SL.fs.Lab y.1) (SL.fs.arity y.1) ((D.JH I hI).α ⊕ₗ (D.WH I hI).α))
    (htag : @Language.Structure.RelMap SL.L _ (D.lstr I hI) 1 (SL.repTag 2 y.1 u.label)
        ![D.occH I hI ⟨y.1, y.2⟩])
    (t' : SupportTerm (SL.fs.Lab y.1) (SL.fs.arity y.1) (E.Sm.J.α ⊕ₗ E.Sm.Wo.α))
    (huniq : ∀ l, Language.Structure.RelMap (SL.repTag 2 y.1 l) ![E.occ ⟨y.1, ys⟩] → l = t'.label) :
    u.label = t'.label := by
  have htr := infra_83_bm_elem_term_transfer_general D I hI N κ B s hs0 hs
    ((SL.repTag 2 y.1 u.label).formula₁ t)
  simp only [Language.Formula.realize_rel₁, EvalCol83G.tH] at htr
  have hSamp := htr.mp (by simpa [EvalCol83G.tH, ht] using htag)
  have htv : B.tv s t = Language.Term.realize (fun p => B.base (B.φ p.1.1) p.2) t := rfl
  rw [← htv, ← hys t ht] at hSamp
  exact huniq u.label hSamp

end
end AEC
end

/-! ### From infra_83_bm_elem_term_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: a supported entry is a term, and that term is an occurrence of the sample.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3378): "The specified positions match those representing an
actual tuple u_* ∈ Y." An entry of `Y_H` supported in `s` with `2|s| ≤ N` is a term over the
bundle of `s` (`occTerm`, read by `tH`), of vertex sort `vtxH`. The same term, read in the sample
(`B.tv`), is an occurrence of `Y` (`ExpWit83.vtx`).
Piece of `infra_83_bm_elem_general`. Proved from `infra_83_bm_elem_term_exists_general` and
`infra_83_bm_elem_term_transfer_general`: the vertex sort and equality of terms are the one
transfer of formulas over the bundle of `s`. -/
theorem infra_83_bm_elem_term_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I) (hs0 : s.Nonempty)
    (hs : 2 * s.card ≤ N) (hy : InSupp83 D.F I s (Sum.inr y.1) ((D.eY I hI y.1).symm y.2)) :
    ∃ ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier,
      (∃ t : SL.L.Term ({a // a ∈ s} × Fin SL.r), D.occH I hI y = D.tH I hI s t) ∧
        ∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
          D.occH I hI y = D.tH I hI s t → E.occ ⟨y.1, ys⟩ = B.tv s t := by
  obtain ⟨t, ht⟩ := infra_83_bm_elem_term_exists_general D I hI N y s hs hy
  have htr := infra_83_bm_elem_term_transfer_general D I hI N κ B s hs0 hs
  have hvtx : Language.Structure.RelMap (SL.vtx y.1) ![B.tv s t] := by
    have hψ := htr ((SL.vtx y.1).formula₁ t)
    simp only [Language.Formula.realize_rel₁, EvalCol83G.tH, BMSample83.tv] at hψ
    exact hψ.mp (by simpa [EvalCol83G.tH, ht] using D.vtxH I hI y.1 y.2)
  obtain ⟨ys, hys⟩ := (E.vtx y.1 (B.tv s t)).mp hvtx
  refine ⟨ys, ⟨t, ht⟩, fun t' ht' => ?_⟩
  have hEq := htr (t.equal t')
  simp only [Language.Formula.realize_equal, EvalCol83G.tH, BMSample83.tv] at hEq
  exact hys.symm.trans (hEq.mp (by simpa [EvalCol83G.tH] using ht.symm.trans ht'))

end
end AEC
end

/-! ### From infra_83_bm_toA_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the host-order arrows X_H → X and L_H → L of the matched sample.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3382, 3368): "The host-order embedding identifies u with u_* and
embeds X_H into X"; "They also prove this for maps induced by order embeddings of H, including mixed
sizes ... Since arrows of C are componentwise, these are underlying arrows." The chart embeddings
`φJ`, `φW` induce, through the presentations `X_H = F(J_H)`, `L_H = F(J_H + W_H)` and the sample's
`X = F(J)`, `L = F(J + W)`, arrows of `C` `toA : X_H → X` and `G : L_H → L` commuting with
`X_H → Y_H → L_H` and `X → Y → L` (`genXL`, `Sample83G.overX`). An arrow of `C` is a componentwise
strong system arrow preserving the distinguished data (aec.tex 3301; `Section8Arrows`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_ba_match_general`
(as `infra_83_toA_arrow` for one vertex; strongness and specified maps as in `transport83`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `hSL : DDFixedAt DD SL.pres SL.ft` is the
hypothesis of `infra_83_evaluate_on_H_general` (Definition 5.2(2), aec.tex 2103 "Fixed distinguished
data are included in this request").
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `hElab : E.lab = hSL.choose` is not a paper
hypothesis. `ExpWit83.ofExpands` is the only constructor of `E`, and it sets `lab := hSL.choose`. -/
theorem infra_83_bm_toA_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hcompIso : ComponentwiseIso W) {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (hLS : D.VertexLS)
    (hSL : DDFixedAt DD SL.pres SL.ft)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    {M : Type u} [SL.L.Structure M] (E : ExpWit83 SL.toSampleLangData83G DD M)
    (hElab : E.lab = hSL.choose)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α) :
    ∃ (toA : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI)) (W.asSystem E.Sm.M.hμ E.Sm.M.X))
      (htoA : W.permitted (X := D.X I hI) (Y := E.Sm.M.X) toA)
      (G : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.LH I hI)) (W.asSystem E.Sm.M.hμ E.Sm.L))
      (hG : W.permitted (X := D.LH I hI) (Y := E.Sm.L) G),
      (∀ v x, toA.onVertex v (D.genX I hI v x) =
        E.Sm.eJ v ((W.template.onOrder φJ).onVertex v x)) ∧
      (∀ v x, G.onVertex v (D.genL I hI v x) =
        E.Sm.eL v ((W.template.onOrder (Charts83G.lexSumEmb83 φJ φW)).onVertex v x)) ∧
      ∀ v x, G.onVertex v ((D.toLH I hI).onVertex v ((D.incl I hI).onVertex v x)) =
        E.Sm.toL.onVertex v (E.Sm.M.incl.onVertex v (toA.onVertex v x)) := by
  obtain ⟨toA, hA⟩ := infra_83_bm_tr_arrow_general W (D.X I hI) E.Sm.M.X φJ
    (D.genX I hI) E.Sm.eJ (D.genX_edge I hI) (fun i j h x => E.Sm.eJ_edge h x)
  have hsA := infra_83_bm_tr_strong_general D hLS toA
  have hdA := infra_83_bm_tr_dd_general W hSL φJ (D.genX I hI) E.Sm.eJ toA hA
    (D.ddGenX hSL I hI) (hElab ▸ E.ddX)
  obtain ⟨G, hGeq⟩ := infra_83_bm_tr_arrow_general W (D.LH I hI) E.Sm.L
    (Charts83G.lexSumEmb83 φJ φW) (D.genL I hI) E.Sm.eL
    (D.genL_edge I hI) (fun i j h x => E.Sm.eL_edge h x)
  have hsG := infra_83_bm_tr_strong_general D hLS G
  have hdG := infra_83_bm_tr_dd_general W hSL (Charts83G.lexSumEmb83 φJ φW)
    (D.genL I hI) E.Sm.eL G hGeq (D.ddGenL hSL I hI) (hElab ▸ E.ddL)
  have hcomm := infra_83_bm_tr_comm_general D I hI E φJ φW toA G hA hGeq
  exact ⟨toA, (harr _ _ toA).2 ⟨hsA, hdA⟩, G, (harr _ _ G).2 ⟨hsG, hdG⟩, hA, hGeq, hcomm⟩

end
end AEC
end

/-! ### From infra_83_XY_lam_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the composite X_H → Y_H → L_H is F of the inclusion J_H → J_H + W_H.
-/


namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R}

/-- English (Lemma 8.3 proof, 3364-3368): "L_H = F(J_H + W_H) ... X_H → Y_H → L_H componentwise
strong over X_H → L_H": the composite of the transports is `F(inl)` (in the samples,
`Sample83G.overX`): at each finite level, `λ_k ∘ ι_k = F(inl)` in the witness sample.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_XY_transport_general`. -/
theorem infra_83_XY_lam_general (Hc : Hulls83G SL) (ι : XYιT Hc) (lam : XYlamT Hc)
    (hι : IsXYι Hc ι) (hlam : IsXYlam Hc lam) :
    ∀ (I : Type u) [LinearOrder I] [Nonempty I] v x,
      lam I v (ι I v x) =
        (W.template.onOrder (sumLexEmbedLeftIncl (Ch Hc 0 I) (Ch Hc 2 I))).onVertex v x := by
  obtain ⟨-, -, -, -, -, -, tot, -⟩ := xy_glued Hc
  intro I _ _ v x
  obtain ⟨y, hy⟩ := tot I v x
  rw [hι I v x y hy]
  obtain ⟨u, ρ, ρ', hR, rfl, rfl⟩ := relJZ_to Hc I v x y hy
  obtain ⟨θ0, θ1, h0, h1, hc⟩ := level_emb2 Hc u.1.card.pred
  obtain rfl := (h0.2.2.1 v ρ ρ' hR).symm
  rw [hlam I v _ _ (relZL_of Hc I v u _ _ (h1.2.1 v (θ0 v ρ))), hc, ← W.template.onOrder_comp,
    ← W.template.onOrder_comp]
  rfl

end Charts83G
end AEC
end

/-! ### From infra_83_bm_charts_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: extending the partial chart matches to J_H and W_H.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A W-chart element of the sample is a value of `cL` on the `W` summand (aec.tex 3346 "sorts
for the orders and charts"; the `wSlot` test is chart 2 outside chart 0). -/
theorem infra_83_bm_w_range {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLangData83G W P R} {DD : DistinguishedData W} {M : Type u} [SL.L.Structure M]
    (E : ExpWit83 SL DD M) (x : M) :
    (Language.Structure.RelMap (SL.isChart 2) ![x] ∧
        ¬ Language.Structure.RelMap (SL.isChart 0) ![x]) ↔
      x ∈ Set.range (fun w : E.Sm.Wo.α => E.cL (toLex (Sum.inr w))) := by
  constructor
  · rintro ⟨h2, hn0⟩
    obtain ⟨p, hp⟩ := (E.chart2 x).1 h2
    cases hpL : ofLex p with
    | inl j =>
        have h0 : Language.Structure.RelMap (SL.isChart 0) ![x] := (E.chart0 x).2 ⟨j, by
          rw [← hp, ← toLex_ofLex p, hpL, E.cL_inl]⟩
        exact (hn0 h0).elim
    | inr w =>
        exact ⟨w, by rw [← hp, ← toLex_ofLex p, hpL]⟩
  · rintro ⟨w, hw⟩
    change E.cL (toLex (Sum.inr w)) = x at hw
    refine ⟨(E.chart2 x).2 ⟨toLex (Sum.inr w), hw⟩, ?_⟩
    intro h0
    obtain ⟨j, hj⟩ := (E.chart0 x).1 h0
    have hc : E.cL (toLex (Sum.inr w)) = E.cL (toLex (Sum.inl j)) := by
      rw [hw, ← hj, E.cL_inl]
    cases (show Sum.inr w = Sum.inl j by
      simpa [ofLex_toLex] using congrArg ofLex (E.cL_inj hc))

/-- English (Lemma 8.3 proof, aec.tex 3378-3381): "Choose the sample with order saturation above λ.
Extend the partial matches to embeddings of the entire orders J_H, W_H into the respective sample
orders. In a recursion of at most λ steps, each next position specifies an order pattern over at
most λ earlier positions, and sample order saturation realizes it. The initial partial maps are
order embeddings by the recorded comparisons. We are not extending a map of the entire expanded term
hull." The partial maps send a chart position that is a term over the bundle of `s` (`2|s| ≤ N`,
3376 "Comparing two such positions requires at most twice a fixed finite arity") to that term in
the sample; they are well defined and order preserving by the transfer, and extend by
`OrderSat83.extend_orderEmbedding_linear`.
interpretation: `1 ≤ N`, because a closed term is read on a singleton and `BMSample83.transfer` needs a
nonempty support (aec.tex 3376; the assembly uses `N = 2(q + 2)`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_ba_match_general`. -/
theorem infra_83_bm_charts_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    (N : ℕ) (hN : 1 ≤ N) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (hJ : #(D.JH I hI).α < κ) (hW : #(D.WH I hI).α < κ) :
    ∃ (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α),
      BMChartMatch83 D B E φJ φW := by
  let cW : E.Sm.Wo.α → B.M := fun w => E.cL (toLex (Sum.inr w))
  have hWinj : Function.Injective cW := by
    intro a b h
    have := E.cL_inj h
    exact Sum.inr_injective (congrArg ofLex this)
  have hEHJ : ∀ a, ChartTest83 (D.lstr I hI) (SL.isChart 0) none (D.cJH I hI a) :=
    fun a => ⟨(D.chartLink I hI).1 a, trivial⟩
  have hSJ : ∀ x, ChartTest83 B.str (SL.isChart 0) none x ↔ x ∈ Set.range E.cJ := by
    intro x
    rw [ChartTest83]
    simpa using E.chart0 x
  have hEHW : ∀ a, ChartTest83 (D.lstr I hI) (SL.isChart 2) (some (SL.isChart 0))
      (D.cWH I hI a) := by
    intro a
    obtain ⟨h2, h0⟩ := (D.chartLink I hI).2.1 a
    exact ⟨h2, h0⟩
  have hSW : ∀ x, ChartTest83 B.str (SL.isChart 2) (some (SL.isChart 0)) x ↔ x ∈ Set.range cW := by
    intro x
    rw [ChartTest83]
    exact infra_83_bm_w_range E x
  have hordW : ∀ a b, @Language.Structure.RelMap SL.L _ B.str 2 (SL.chartLt 2)
      ![cW a, cW b] ↔ a < b := by
    intro a b
    rw [E.lt2, Sum.Lex.inr_lt_inr_iff]
  obtain ⟨DomJ, fJ, hmemJ, hagJ⟩ :=
    infra_83_bm_chart_dom_general D I hI N hN κ B (D.cJH I hI) E.cJ E.cJ_inj
      (SL.isChart 0) none hEHJ hSJ
  obtain ⟨eJ, heJ⟩ :=
    infra_83_bm_chart_mono_general D I hI N hN κ B (D.cJH I hI) E.cJ DomJ fJ hmemJ hagJ
      (SL.chartLt 0) (D.chartLink I hI).2.2.1 E.lt0
  obtain ⟨φJ, hφJ⟩ :=
    OrderSat83.extend_orderEmbedding_linear (OrderSat83.OrderSaturated.mono B.hsat E.satJ) hJ DomJ eJ
  obtain ⟨DomW, fW, hmemW, hagW⟩ :=
    infra_83_bm_chart_dom_general D I hI N hN κ B (D.cWH I hI) cW hWinj
      (SL.isChart 2) (some (SL.isChart 0)) hEHW hSW
  obtain ⟨eW, heW⟩ :=
    infra_83_bm_chart_mono_general D I hI N hN κ B (D.cWH I hI) cW DomW fW hmemW hagW
      (SL.chartLt 2) (D.chartLink I hI).2.2.2 hordW
  obtain ⟨φW, hφW⟩ :=
    OrderSat83.extend_orderEmbedding_linear (OrderSat83.OrderSaturated.mono B.hsat E.satW) hW DomW eW
  refine ⟨φJ, φW, ?_, ?_⟩
  · intro s hs t z hz
    have hzD : z ∈ DomJ := (hmemJ z).2 ⟨s, hs, t, hz⟩
    have hval := hagJ ⟨z, hzD⟩ s hs t hz
    rw [← heJ ⟨z, hzD⟩, ← hφJ ⟨z, hzD⟩] at hval
    exact hval
  · intro s hs t z hz
    have hzD : z ∈ DomW := (hmemW z).2 ⟨s, hs, t, hz⟩
    have hval := hagW ⟨z, hzD⟩ s hs t hz
    rw [← heW ⟨z, hzD⟩, ← hφW ⟨z, hzD⟩] at hval
    exact hval

end
end AEC
end

/-! ### From infra_83_bm_elem_rep_image_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the chart embedding sends that representation to the sample occurrence.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3374, 3378, 3382): "the positions representing u in
J_H + W_H"; "The specified positions match those representing an actual tuple u_* ∈ Y"; "The
host-order embedding identifies u with u_*." The support term from `repLH` is sent by
`lexSumEmb83 φJ φW` to the `J + W` representation of the matching occurrence (`ExpWit83.repL`),
using `BMChartMatch83` and the identification `occH y = tH s t`, `E.occ ⟨y.1, ys⟩ = B.tv s t`.
Piece of `infra_83_bm_elem_rep_general`. Proved from `infra_83_bm_elem_rep_label_general` and
`infra_83_bm_elem_rep_coord_general`: the two make the pushed term equal to `ExpWit83.repL`. -/
theorem infra_83_bm_elem_rep_image_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α)
    (hm : BMChartMatch83 D B E φJ φW)
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I) (hs0 : s.Nonempty)
    (hs : 2 * s.card ≤ N) (hy : InSupp83 D.F I s (Sum.inr y.1) ((D.eY I hI y.1).symm y.2))
    (ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier)
    (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)) (ht : D.occH I hI y = D.tH I hI s t)
    (hys : ∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
      D.occH I hI y = D.tH I hI s t → E.occ ⟨y.1, ys⟩ = B.tv s t)
    (u : SupportTerm (SL.fs.Lab y.1) (SL.fs.arity y.1) ((D.JH I hI).α ⊕ₗ (D.WH I hI).α))
    (htag : @Language.Structure.RelMap SL.L _ (D.lstr I hI) 1 (SL.repTag 2 y.1 u.label)
        ![D.occH I hI ⟨y.1, y.2⟩])
    (hco : ∀ k : Fin (SL.fs.arity y.1 u.label),
      @Language.Structure.funMap SL.L _ (D.lstr I hI) 1 (SL.coord 2 k) ![D.occH I hI ⟨y.1, y.2⟩] =
        Sum.elim (D.cJH I hI) (D.cWH I hI) (ofLex (u.pos k)))
    (hH : SL.fs.realize y.1 u = (D.genL I hI y.1).symm ((D.toLH I hI).onVertex y.1 y.2)) :
    SL.fs.realize y.1 ⟨u.label, (Charts83G.lexSumEmb83 φJ φW) ∘ u.pos,
        (Charts83G.lexSumEmb83 φJ φW).strictMono.comp u.increasing⟩ =
      (E.Sm.eL y.1).symm (E.Sm.toL.onVertex y.1 ys) := by
  obtain ⟨t', -, huniq', hco', hreal'⟩ := E.repL y.1 ys
  have hlab := infra_83_bm_elem_rep_label_general D I hI N κ B E y s hs0 hs ys t ht hys u htag t'
    huniq'
  have hpos := infra_83_bm_elem_rep_coord_general D I hI N κ B E φJ φW hm y s hs0 hs ys t ht hys u
    hco t' hlab hco'
  have htEq : t' = ⟨u.label, (Charts83G.lexSumEmb83 φJ φW) ∘ u.pos,
      (Charts83G.lexSumEmb83 φJ φW).strictMono.comp u.increasing⟩ :=
    SupportTerm.ext_of_label_eq hlab.symm hpos
  rw [← htEq]
  exact hreal'

end
end AEC
end

/-! ### From infra_83_XY_transport_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the inclusions X_H → Y_H → L_H on the values of the old template.
-/


namespace AEC
namespace Charts83G

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {SL : SampleLang83G W P R}

/-- English (Lemma 8.3 proof, 3364-3368): "The evaluation and representation functions give both
directions of generation: X_H = F(J_H), Y_H ≃ F(Z_H), L_H = F(J_H + W_H). Representation equalities
concern fixed finite tuples of terms and therefore hold in actual homogeneous samples. ... The
vertex LS witnesses prove X_H → Y_H → L_H componentwise strong over X_H → L_H." The any-scheme
form of `infra_83_XY_incl_transport`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): leaf of `infra_83_eval_template_general`,
proved from the pieces (a) `infra_83_XY_embed_general`, (b) `infra_83_XY_strong_general`,
(c) `infra_83_XY_natural_general`, (d) `infra_83_XY_lam_general`.
interpretation: the transports are stated on every nonempty order (a template is defined on all
of them, Definition 5.2); they are term-defined, so the witness covers apply on any order.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the transports are stated together with
their defining relations (`IsXYι`, `IsXYlam`: 3364 "The evaluation and representation functions
give both directions of generation"), since the retraction, support and chart leaves of the
evaluation are statements about these term-defined maps, not about arbitrary ones. -/
theorem infra_83_XY_transport_general (Hc : Hulls83G SL) :
    ∃ XY : XYTrans83G Hc, IsXYι Hc XY.ι ∧ IsXYlam Hc XY.lam := by
  obtain ⟨ι, lam, hι, hlam⟩ := infra_83_XY_embed_general Hc
  obtain ⟨hsι, hsl⟩ := infra_83_XY_strong_general Hc ι lam hι hlam
  obtain ⟨heι, hel, hn⟩ := infra_83_XY_natural_general Hc ι lam hι hlam
  exact ⟨⟨ι, lam, hsι, hsl, heι, hel, hn, infra_83_XY_lam_general Hc ι lam hι hlam⟩, hι, hlam⟩

end Charts83G
end AEC
end

/-! ### From infra_83_bm_elem_rep_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the chart embedding sends the representation in J_H + W_H to the sample.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3374): "the positions representing u in J_H + W_H." The
`J_H + W_H` representation of the entry (`repLH`) is sent by `lexSumEmb83 φJ φW` to the
representation of the matching occurrence of `Y` (`ExpWit83.repL`, `BMChartMatch83`).
Piece of `infra_83_bm_elem_general`. Proved from `infra_83_bm_elem_rep_host_general` (`repLH`)
and `infra_83_bm_elem_rep_image_general` (that term sent by `lexSumEmb83 φJ φW`). -/
theorem infra_83_bm_elem_rep_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hI : #I ∈ D.T) (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α)
    (hm : BMChartMatch83 D B E φJ φW)
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I) (hs0 : s.Nonempty)
    (hs : 2 * s.card ≤ N) (hy : InSupp83 D.F I s (Sum.inr y.1) ((D.eY I hI y.1).symm y.2))
    (ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier)
    (t : SL.L.Term ({a // a ∈ s} × Fin SL.r)) (ht : D.occH I hI y = D.tH I hI s t)
    (hys : ∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
      D.occH I hI y = D.tH I hI s t → E.occ ⟨y.1, ys⟩ = B.tv s t) :
    ∃ u : SupportTerm (SL.fs.Lab y.1) (SL.fs.arity y.1) ((D.JH I hI).α ⊕ₗ (D.WH I hI).α),
      SL.fs.realize y.1 u =
        (D.genL I hI y.1).symm ((D.toLH I hI).onVertex y.1 y.2) ∧
      SL.fs.realize y.1 ⟨u.label, (Charts83G.lexSumEmb83 φJ φW) ∘ u.pos,
          (Charts83G.lexSumEmb83 φJ φW).strictMono.comp u.increasing⟩ =
        (E.Sm.eL y.1).symm (E.Sm.toL.onVertex y.1 ys) := by
  obtain ⟨u, htag, hco, hH⟩ := infra_83_bm_elem_rep_host_general D I hI y
  exact ⟨u, hH, infra_83_bm_elem_rep_image_general D I hI N κ B E φJ φW hm y s hs0 hs hy ys t ht
    hys u htag hco hH⟩

end
end AEC
end

/-! ### From infra_83_bm_elem_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: matching one entry with an actual sample element.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3374, 3378, 3382): "Coordinate functions and representations
preserve finite support. Thus the positions representing u in J_H + W_H use a fixed finite number of
indices per position. ... The specified positions match those representing an actual tuple
u_* ∈ Y ... The host-order embedding identifies u with u_*." An entry `y` of `Y_H` supported in `s`
(`2|s| ≤ N`) is a term over the bundle of `s` (`Template83G.occTerm`); the same term in the sample is
an occurrence `y_*` of the sample's `Y` (`vtxH`, `ExpWit83.vtx`), whose `J + W` representation is the
`φ`-image of that of `y` (`repLH`, `ExpWit83.repL`, `BMChartMatch83`), so `G` carries the image of
`y` in `L_H` to the image of `y_*` in `L`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_ba_match_general`.
Proved from `infra_83_bm_elem_term_general`, `infra_83_bm_elem_rep_general`, and
`infra_83_bm_elem_arrow_general`. -/
theorem infra_83_bm_elem_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α)
    (hm : BMChartMatch83 D B E φJ φW)
    (G : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.LH I hI)) (W.asSystem E.Sm.M.hμ E.Sm.L))
    (hGdef : ∀ v x, G.onVertex v (D.genL I hI v x) =
      E.Sm.eL v ((W.template.onOrder (Charts83G.lexSumEmb83 φJ φW)).onVertex v x))
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I) (hs0 : s.Nonempty)
    (hs : 2 * s.card ≤ N) (hy : InSupp83 D.F I s (Sum.inr y.1) ((D.eY I hI y.1).symm y.2)) :
    ∃ ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier,
      G.onVertex y.1 ((D.toLH I hI).onVertex y.1 y.2) = E.Sm.toL.onVertex y.1 ys ∧
      ∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
        D.occH I hI y = D.tH I hI s t → E.occ ⟨y.1, ys⟩ = B.tv s t := by
  obtain ⟨ys, ⟨t, ht⟩, htv⟩ :=
    infra_83_bm_elem_term_general D I hI N κ B E y s hs0 hs hy
  obtain ⟨u, hH, hS⟩ :=
    infra_83_bm_elem_rep_general D I hI N κ B E φJ φW hm y s hs0 hs hy ys t ht htv
  exact ⟨ys, infra_83_bm_elem_arrow_general D I hI E φJ φW G hGdef y ys u hH hS, htv⟩

end
end AEC
end

/-! ### From infra_83_ba_mark_locate_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: G sends each mark entry of Y_H to the sample mark.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3379, 3378): "The host-order embedding identifies u with
u_*"; "Extend the partial matches to embeddings of the entire orders J_H, W_H into the respective
sample orders." Each mark entry is the constant `markC` (`hmarkC`), supported on a singleton
(`markSupp`). `G` carries it to `toL` of the sample mark entry (`ExpWit83.markC`).
interpretation: the identification is `G : L_H → L`, not a map `Y_H → Y`. -/
theorem infra_83_ba_mark_locate_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (hLS : D.VertexLS)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    (N : ℕ) (hN : 2 ≤ N) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α)
    (hm : BMChartMatch83 D B E φJ φW)
    (G : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.LH I hI)) (W.asSystem E.Sm.M.hμ E.Sm.L))
    (hGdef : ∀ v x, G.onVertex v (D.genL I hI v x) =
      E.Sm.eL v ((W.template.onOrder (Charts83G.lexSumEmb83 φJ φW)).onVertex v x)) :
    ∃ σ : D.bIdx I hI ≃ E.Sm.M.bIdx, ∀ k,
      (⟨(D.b I hI k).1, G.onVertex (D.b I hI k).1
          ((D.toLH I hI).onVertex (D.b I hI k).1 (D.b I hI k).2)⟩ :
          Occurrence K S (W.asSystem E.Sm.M.hμ E.Sm.L)) =
        ⟨(E.Sm.M.b (σ k)).1, E.Sm.toL.onVertex (E.Sm.M.b (σ k)).1 (E.Sm.M.b (σ k)).2⟩ := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty I›
  obtain ⟨σ, hσ⟩ := infra_83_bm_mark_general D I hI N κ B E hN
  refine ⟨σ, fun k => ?_⟩
  have hs0 : ({i0} : Finset I).Nonempty := Finset.singleton_nonempty i0
  have hcard : 2 * ({i0} : Finset I).card ≤ N := by
    simp [Finset.card_singleton, hN]
  have hs := D.markSupp I hI k {i0} hs0
  obtain ⟨ys, hGys, htv⟩ := infra_83_bm_elem_general D I hI N κ B E φJ φW hm G hGdef
    (D.b I hI k) {i0} hs0 hcard hs
  have hb := hσ k {i0} hs0 hcard ys htv
  rw [hb]
  simpa [hGys]

end
end AEC
end

/-! ### From infra_83_bm_img_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the retraction images of a matched entry lie in the embedded X_H.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3383): "The images of u_* under the λ selected actual
retractions belong to the embedded X_H, because their representing positions were included in the
partial matching." For a matched entry `y_*` of `y` (supported in `s`, `2(|s| + 1) ≤ N`) and a
distinguished retraction index `i`, `r_(jdx i)(y_*)` is the `toA`-image of `r_i(y)`: the latter is
supported in `s ∪ {i}` (`Template83G.retSupp`), its evaluation is `retFn` at the `i`-th index
(`hretEval`, `ExpWit83.retEval`), and `infra_83_bm_elem_general` matches it through `G` with the
image of `toA(r_i(y))` (`hcomm`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_ba_match_general`.
Proved from `infra_83_insupp_incl_general` and `infra_83_bm_img_sample_general`. -/
theorem infra_83_bm_img_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    (N : ℕ) (κ : Cardinal.{u}) (B : BMSample83 D.toEvalCol83G I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M)
    (φJ : (D.JH I hI).α ↪o E.Sm.J.α) (φW : (D.WH I hI).α ↪o E.Sm.Wo.α)
    (hm : BMChartMatch83 D B E φJ φW)
    (G : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.LH I hI)) (W.asSystem E.Sm.M.hμ E.Sm.L))
    (hGdef : ∀ v x, G.onVertex v (D.genL I hI v x) =
      E.Sm.eL v ((W.template.onOrder (Charts83G.lexSumEmb83 φJ φW)).onVertex v x))
    (toA : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI)) (W.asSystem E.Sm.M.hμ E.Sm.M.X))
    (hcomm : ∀ v x, G.onVertex v ((D.toLH I hI).onVertex v ((D.incl I hI).onVertex v x)) =
      E.Sm.toL.onVertex v (E.Sm.M.incl.onVertex v (toA.onVertex v x)))
    (jdx : I → E.AR.index) (hjdx : ∀ i, E.ix (jdx i) = B.base (B.φ i) SL.retSlot)
    (y : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI))) (s : Finset I) (hs0 : s.Nonempty)
    (hs : 2 * (s.card + 1) ≤ N) (hy : InSupp83 D.F I s (Sum.inr y.1) ((D.eY I hI y.1).symm y.2))
    (ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj y.1).carrier)
    (hys : ∀ t : SL.L.Term ({a // a ∈ s} × Fin SL.r),
      D.occH I hI y = D.tH I hI s t → E.occ ⟨y.1, ys⟩ = B.tv s t) :
    ∀ i, ∃ x, toA.onVertex y.1 x = (E.AR.retr (jdx i)).onVertex y.1 ys := by
  intro i
  let s' : Finset I := insert i s
  have hs' : 2 * s'.card ≤ N := by
    have hle : s'.card ≤ s.card + 1 := Finset.card_insert_le i s
    omega
  have hs0' : s'.Nonempty := ⟨i, Finset.mem_insert_self i s⟩
  let xH := D.ret I hI i y.1 y.2
  let yH : Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI)) :=
    ⟨y.1, (D.incl I hI).onVertex y.1 xH⟩
  have hsuppY := infra_83_insupp_incl_general D I hI y.1 s' xH (D.retSupp I hI i y.1 y.2 s hy)
  obtain ⟨ys', hG, hmatch⟩ :=
    infra_83_bm_elem_general D I hI N κ B E φJ φW hm G hGdef yH s' hs0' hs' hsuppY
  obtain ⟨tr, hocc, htv⟩ :=
    infra_83_bm_img_sample_general D I hI N κ B E jdx hjdx y s hs0 hs hy ys hys i
  have hpair := E.occ_inj ((hmatch tr hocc).trans htv)
  have hys' : ys' = E.Sm.M.incl.onVertex y.1 ((E.AR.retr (jdx i)).onVertex y.1 ys) :=
    eq_of_heq (Sigma.mk.inj hpair).2
  have htoL : E.Sm.M.incl.onVertex y.1 (toA.onVertex y.1 xH) =
      E.Sm.M.incl.onVertex y.1 ((E.AR.retr (jdx i)).onVertex y.1 ys) :=
    (E.Sm.toL.onVertex y.1).injective (by
      rw [← hcomm y.1 xH, hG, hys'])
  exact ⟨xH, (E.Sm.M.incl.onVertex y.1).injective htoL⟩

end
end AEC
end

/-! ### From infra_83_ba_mark_transport_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the mark's type is unchanged along Y_H → L_H → L ← Y.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3379, 3378): "The host-order embedding identifies u with
u_*"; "Extend the partial matches to embeddings of the entire orders J_H, W_H".
`toLH`, `G`, and `toL` are permitted, and `hcomm` matches the base. With (the location of) the
mark, `tp(b / X_H)` equals `tp(u_* / toA(X_H))`.
interpretation: the arrows are `Y_H → L_H → L` and `Y → L`, not `Y_H → Y`. -/
theorem infra_83_ba_mark_transport_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (D : Template83G W P R DD SL Hc) (hLS : D.VertexLS)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    {M : Type u} [SL.L.Structure M] (E : ExpWit83 SL.toSampleLangData83G DD M)
    (toA : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI))
      (W.asSystem E.Sm.M.hμ E.Sm.M.X))
    (htoA : W.permitted (X := D.X I hI) (Y := E.Sm.M.X) toA)
    (G : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.LH I hI)) (W.asSystem E.Sm.M.hμ E.Sm.L))
    (hG : W.permitted (X := D.LH I hI) (Y := E.Sm.L) G)
    (hcomm : ∀ v x, G.onVertex v ((D.toLH I hI).onVertex v ((D.incl I hI).onVertex v x)) =
      E.Sm.toL.onVertex v (E.Sm.M.incl.onVertex v (toA.onVertex v x)))
    (σ : D.bIdx I hI ≃ E.Sm.M.bIdx)
    (hloc : ∀ k,
      (⟨(D.b I hI k).1, G.onVertex (D.b I hI k).1
          ((D.toLH I hI).onVertex (D.b I hI k).1 (D.b I hI k).2)⟩ :
          Occurrence K S (W.asSystem E.Sm.M.hμ E.Sm.L)) =
        ⟨(E.Sm.M.b (σ k)).1, E.Sm.toL.onVertex (E.Sm.M.b (σ k)).1 (E.Sm.M.b (σ k)).2⟩) :
    SameGaloisType (asTuple (D.incl I hI) (hLS.1 I hI).1 (D.b I hI))
      (((asTuple E.Sm.M.incl E.Sm.M.incl_arrow (fun k => E.Sm.M.b (σ k))).restrict toA htoA))
      (Equiv.refl _) (Equiv.refl _) := by
  -- One amalgam: `toLH` then `G` against `toL`. That is the composite of
  -- `infra_galois_transport_permitted` along those three arrows; the two
  -- intermediate tops are the identity, so the witnesses paste without a
  -- separate transitivity lemma. `hcomm` matches the base and `hloc` the mark.
  refine ⟨E.Sm.M.μ, E.Sm.M.hμ, E.Sm.L,
      SystemArrow.comp (D.toLH I hI) G, E.Sm.toL,
      W.comp (D.toLH I hI) G (hLS.1 I hI).2 hG, E.Sm.toL_arrow, fun v => ?_, fun i => ?_⟩
  · ext x
    simp only [SystemArrow.comp, Language.Embedding.comp_apply]
    exact hcomm v x
  · simp only [asTuple, TupleOver.restrict, Equiv.refl_symm, SystemArrow.comp,
      Language.Embedding.comp_apply]
    exact hloc i

end
end AEC
end

/-! ### From infra_83_ba_match_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Bounded horizontal arity: matching a bounded list with an actual sample tuple.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Matching a bounded list with an actual sample tuple** (proof of Lemma 8.3, aec.tex 3372-3383):
for a bounded list `u = (b, c)` of `Y_H` whose entries use at most `q` horizontal indices,
"Take an actual sample homogeneous at these arities, with a horizontal index set containing an order
copy of H. The specified positions match those representing an actual tuple u_* ∈ Y and its images
under the corresponding actual retractions. Choose the sample with order saturation above λ. Extend
the partial matches to embeddings of the entire orders J_H, W_H into the respective sample orders.
... The host-order embedding identifies u with u_* and embeds X_H into X. ... We next prove the
stronger assertion needed for isolation: tp(u_*/X) is the free extension of tp(u/X_H)" (here only
the identification `hExt`; (7) is derived in `infra_83_isolation_matched_general`). "The images of
u_* under the λ selected actual retractions belong to the embedded X_H" (`himg`); "The actual
sample pair is all-dominated" (`hIso`). The sample level is in `R` (`SL.expands`).
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): second piece of
`infra_83_bounded_arity_isolation_general`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): proved from the pieces
`infra_83_bm_sample_general` (the sample with an order copy of H, homogeneous through arity
`N = 2(q + 2)`: entries use `q` indices, the mark one, a retraction image one more, and comparisons
double this, 3376), `infra_83_bm_charts_general` (the extended chart matches),
`infra_83_bm_toA_general` (the host-order arrows `toA : X_H → X`, `G : L_H → L`),
`infra_83_bm_ret_general` (the distinguished retraction indices), `infra_83_bm_elem_general`
(`u_*`), `infra_83_bm_img_general` (`himg`) and `infra_83_bm_mark_general` (the matched mark is the
sample mark). The identification `hExt` is the common target `L` of `G ∘ (Y_H → L_H)` and
`Y → L` (Definition of `SameGaloisType`); `hIso` is the all-domination of the sample pair
(3385 "The actual sample pair is all-dominated"), reindexed along the mark matching
(`infra_82_isolated_reindex_mark_general`). -/
theorem infra_83_ba_match_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc)
    (hLS : D.VertexLS) (hSL : DDFixedAt DD SL.pres SL.ft)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T) (q : ℕ)
    (cIdx : Type u) (c : cIdx → Occurrence K S (W.asSystem (D.hT.1 hI) (D.Y I hI)))
    (hc : #cIdx < #I) (hq : ∀ k, D.HorizSupport I hI q (c k)) :
    ∃ l, ∃ hl : l ∈ W.eligible, l ∈ R ∧ #I ≤ l ∧
      ∃ (A U : W.Object l hl) (toA : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI))
          (W.asSystem hl A)) (htoA : W.permitted (X := D.X I hI) (Y := A) toA)
        (incl : SystemArrow K S (W.asSystem hl A) (W.asSystem hl U))
        (hincl : W.permitted (X := A) (Y := U) incl)
        (ι : Type u) (r : ι → SystemArrow K S (W.asSystem hl U) (W.asSystem hl A)),
        (∀ i, W.permitted (X := U) (Y := A) (r i)) ∧ #ι = #I ∧
        (∀ a : Occurrence K S (W.asSystem hl A),
          Finite {i : ι // (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2}) ∧
        ∃ dU : D.bIdx I hI ⊕ cIdx → Occurrence K S (W.asSystem hl U),
          #(D.bIdx I hI ⊕ cIdx) < #I ∧
          (∀ i s, ∃ y, toA.onVertex (dU s).1 y = (r i).onVertex (dU s).1 (dU s).2) ∧
          SameGaloisType (asTuple (D.incl I hI) (hLS.1 I hI).1 (seqJoint (D.b I hI) c))
            ((asTuple incl hincl dU).restrict toA htoA) (Equiv.refl _) (Equiv.refl _) ∧
          IsRelativelyIsolated (uIdx := D.bIdx I hI) (cIdx := cIdx) (asTuple incl hincl dU)
            (Equiv.refl _) := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty I›
  have hℵ : ℵ₀ < #I := (D.hTL _ hI).1
  let N := 2 * (q + 2)
  let m := max (max #(D.JH I hI).α #(D.WH I hI).α) #I
  have hJ : #(D.JH I hI).α < Order.succ m :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ m)
  have hW : #(D.WH I hI).α < Order.succ m :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ m)
  obtain ⟨B⟩ := infra_83_bm_sample_general D.toEvalCol83G I hI N (Order.succ m)
  obtain ⟨E, hElab⟩ := ExpWit83.ofExpands hSL harr B.adm
  obtain ⟨φJ, φW, hm⟩ := infra_83_bm_charts_general D I hI N (by omega) _ B E hJ hW
  obtain ⟨toA, htoA, G, hG, -, hGdef, hcomm⟩ :=
    infra_83_bm_toA_general W hpack harr hcompIso D hLS hSL I hI E hElab φJ φW
  obtain ⟨jdx, hjinj, hjdx⟩ := infra_83_bm_ret_general D.toEvalCol83G I hI N _ B E (by omega)
  obtain ⟨σ, hσ⟩ := infra_83_bm_mark_general D I hI N _ B E (by omega)
  have hcs : ∀ k, ∃ s : Finset I, s.Nonempty ∧ s.card ≤ q ∧
      InSupp83 D.F I s (Sum.inr (c k).1) ((D.eY I hI (c k).1).symm (c k).2) := by
    intro k
    obtain ⟨s, hne, hcard, x, hx⟩ := hq k
    refine ⟨s, ?_, hcard, hne, x, ?_⟩
    · obtain ⟨⟨a, ha⟩⟩ := hne
      exact ⟨a, ha⟩
    · rw [← hx]
      exact ((D.eY I hI _).symm_apply_apply _).symm
  have hcm : ∀ k, ∃ ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj (c k).1).carrier,
      G.onVertex (c k).1 ((D.toLH I hI).onVertex (c k).1 (c k).2) =
        E.Sm.toL.onVertex (c k).1 ys ∧
      ∀ i, ∃ x, toA.onVertex (c k).1 x = (E.AR.retr (jdx i)).onVertex (c k).1 ys := by
    intro k
    obtain ⟨s, hne, hcard, hs⟩ := hcs k
    obtain ⟨ys, h1, h2⟩ :=
      infra_83_bm_elem_general D I hI N _ B E φJ φW hm G hGdef (c k) s hne (by omega) hs
    exact ⟨ys, h1, infra_83_bm_img_general D I hI N _ B E φJ φW hm G hGdef toA hcomm jdx hjdx
      (c k) s hne (by omega) hs ys h2⟩
  have hbm : ∀ k, ∃ ys : ((W.asSystem E.Sm.M.hμ E.Sm.M.Y).obj (D.b I hI k).1).carrier,
      E.Sm.M.b (σ k) = ⟨(D.b I hI k).1, ys⟩ ∧
      G.onVertex (D.b I hI k).1 ((D.toLH I hI).onVertex (D.b I hI k).1 (D.b I hI k).2) =
        E.Sm.toL.onVertex (D.b I hI k).1 ys ∧
      ∀ i, ∃ x, toA.onVertex (D.b I hI k).1 x = (E.AR.retr (jdx i)).onVertex (D.b I hI k).1 ys := by
    intro k
    have hs := D.markSupp I hI k {i0} (Finset.singleton_nonempty i0)
    have h1c : ({i0} : Finset I).card = 1 := Finset.card_singleton i0
    obtain ⟨ys, h1, h2⟩ := infra_83_bm_elem_general D I hI N _ B E φJ φW hm G hGdef (D.b I hI k)
      {i0} (Finset.singleton_nonempty i0) (by omega) hs
    exact ⟨ys, hσ k {i0} (Finset.singleton_nonempty i0) (by omega) ys h2, h1,
      infra_83_bm_img_general D I hI N _ B E φJ φW hm G hGdef toA hcomm jdx hjdx (D.b I hI k) {i0}
        (Finset.singleton_nonempty i0) (by omega) hs ys h2⟩
  choose ys hys using hcm
  have hIl : #I ≤ E.Sm.M.μ := (Cardinal.mk_le_of_injective hjinj).trans E.AR.index_card.le
  refine ⟨E.Sm.M.μ, E.Sm.M.hμ, by rw [E.Sm.level]; exact E.hμR, hIl, E.Sm.M.X, E.Sm.M.Y, toA, htoA,
    E.Sm.M.incl, E.Sm.M.incl_arrow, I, fun i => E.AR.retr (jdx i), fun i => E.AR.retr_arrow _, rfl,
    fun a => ?_, seqJoint (fun k => E.Sm.M.b (σ k)) (fun k => ⟨(c k).1, ys k⟩), ?_, ?_, ?_, ?_⟩
  · have := E.AR.almost_id a
    exact Finite.of_injective
      (fun i => (⟨jdx i.1, i.2⟩ : {j : E.AR.index //
        (E.AR.retr j).onVertex a.1 (E.Sm.M.incl.onVertex a.1 a.2) ≠ a.2}))
      (fun x y h => Subtype.ext (hjinj (congrArg Subtype.val h)))
  · rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    refine Cardinal.add_lt_of_lt hℵ.le ?_ hc
    obtain ⟨e, -⟩ := D.hmarkC I hI
    have : Finite (D.bIdx I hI) := Finite.of_equiv _ e.symm
    exact (Cardinal.lt_aleph0_of_finite _).trans hℵ
  · rintro i (k | k)
    · obtain ⟨y, he, -, himg⟩ := hbm k
      show ∃ x, toA.onVertex (E.Sm.M.b (σ k)).1 x =
        (E.AR.retr (jdx i)).onVertex (E.Sm.M.b (σ k)).1 (E.Sm.M.b (σ k)).2
      rw [he]
      exact himg i
    · exact (hys k).2 i
  · refine ⟨_, E.Sm.M.hμ, E.Sm.L, SystemArrow.comp (D.toLH I hI) G, E.Sm.toL,
      W.comp _ _ (hLS.1 I hI).2 hG, E.Sm.toL_arrow, fun v => ?_, ?_⟩
    · apply Language.Embedding.ext
      intro x
      exact hcomm v x
    · rintro (k | k)
      · obtain ⟨y, he, h1, -⟩ := hbm k
        show (⟨(D.b I hI k).1, G.onVertex _ ((D.toLH I hI).onVertex _ (D.b I hI k).2)⟩ :
            Occurrence K S (W.asSystem E.Sm.M.hμ E.Sm.L)) =
          ⟨(E.Sm.M.b (σ k)).1, E.Sm.toL.onVertex _ (E.Sm.M.b (σ k)).2⟩
        rw [he, h1]
      · show (⟨(c k).1, G.onVertex _ ((D.toLH I hI).onVertex _ (c k).2)⟩ :
            Occurrence K S (W.asSystem E.Sm.M.hμ E.Sm.L)) = ⟨(c k).1, E.Sm.toL.onVertex _ (ys k)⟩
        rw [(hys k).1]
  · exact infra_82_isolated_reindex_mark_general E.Sm.M.incl E.Sm.M.incl_arrow σ E.Sm.M.b _
      (E.Sm.M.dominated cIdx _ (hc.trans_le hIl))

end
end AEC
end

/-! ### From infra_83_ba_mark_join_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the three Galois identifications compose.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- The mark in `Y_H`, the sample mark over `toA`, and `p_{X_H}` as the free extension of `p_X`
are one type. REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): amalgamation at the sample
level is `hamR`, from aec.tex 2643 "At sufficiently closed levels, C has amalgamation" and aec.tex
3339 "on a further class of sufficiently closed eligible levels". The identifying equivalence is
built from the located `σ`, not from `hmarkC`.
interpretation (aec.tex 3379, 3303). -/
theorem infra_83_ba_mark_join_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL}
    (hpack : IsWorkingPackage W)
    (hamR : ∀ μ (hμR : μ ∈ R) (hμ : μ ∈ W.eligible), General.AmalgamationAt W hμ)
    (D : Template83G W P R DD SL Hc) (hLS : D.VertexLS)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T)
    {M : Type u} [SL.L.Structure M] (E : ExpWit83 SL.toSampleLangData83G DD M)
    (toA : SystemArrow K S (W.asSystem (D.hT.1 hI) (D.X I hI))
      (W.asSystem E.Sm.M.hμ E.Sm.M.X))
    (htoA : W.permitted (X := D.X I hI) (Y := E.Sm.M.X) toA)
    (σ : D.bIdx I hI ≃ E.Sm.M.bIdx)
    (htr : SameGaloisType (asTuple (D.incl I hI) (hLS.1 I hI).1 (D.b I hI))
      (((asTuple E.Sm.M.incl E.Sm.M.incl_arrow (fun k => E.Sm.M.b (σ k))).restrict toA htoA))
      (Equiv.refl _) (Equiv.refl _))
    (hsam : SameGaloisType
      ((asTuple E.Sm.M.incl E.Sm.M.incl_arrow (fun k => E.Sm.M.b (σ k))).restrict toA htoA)
      ((P.assign E.Sm.M.hμ E.Sm.M.X).restrict toA htoA)
      (σ.trans E.Sm.M.realEq) (Equiv.refl _))
    (htie : SameGaloisType (P.assign (D.hT.1 hI) (D.X I hI))
      ((P.assign E.Sm.M.hμ E.Sm.M.X).restrict toA htoA)
      ((P.arity (D.hT.1 hI) (D.X I hI)).trans (P.arity E.Sm.M.hμ E.Sm.M.X).symm)
      (Equiv.refl _)) :
    ∃ realEq : D.bIdx I hI ≃ (P.assign (D.hT.1 hI) (D.X I hI)).idx,
      SameGaloisType (asTuple (D.incl I hI) (hLS.1 I hI).1 (D.b I hI))
        (P.assign (D.hT.1 hI) (D.X I hI)) realEq (Equiv.refl _) := by
  classical
  let tH := asTuple (D.incl I hI) (hLS.1 I hI).1 (D.b I hI)
  let tS := (asTuple E.Sm.M.incl E.Sm.M.incl_arrow (fun k => E.Sm.M.b (σ k))).restrict toA htoA
  let tA := (P.assign E.Sm.M.hμ E.Sm.M.X).restrict toA htoA
  let tX := P.assign (D.hT.1 hI) (D.X I hI)
  let g : D.bIdx I hI ≃ (P.assign E.Sm.M.hμ E.Sm.M.X).idx := σ.trans E.Sm.M.realEq
  let eTie := (P.arity (D.hT.1 hI) (D.X I hI)).trans (P.arity E.Sm.M.hμ E.Sm.M.X).symm
  let realEq : D.bIdx I hI ≃ (P.assign (D.hT.1 hI) (D.X I hI)).idx :=
    σ.trans ((E.Sm.M.realEq.trans (P.arity E.Sm.M.hμ E.Sm.M.X)).trans
      (P.arity (D.hT.1 hI) (D.X I hI)).symm)
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v⟩ := hv
    have hle : #I ≤ E.Sm.M.μ := by
      have h1 := W.vertex_card (D.hT.1 hI) (D.X I hI) v
      have h2 := W.vertex_card E.Sm.M.hμ E.Sm.M.X v
      exact h1.symm.le.trans
        ((Cardinal.mk_le_of_injective (toA.onVertex v).injective).trans h2.le)
    have hμR : E.Sm.M.μ ∈ R := by simpa [E.Sm.level] using E.hμR
    have hap : General.AmalgamationAt W E.Sm.M.hμ := hamR E.Sm.M.μ hμR E.Sm.M.hμ
    have htr' := infra_612s_sameGalois_trans_equiv htr g
    have hmid := infra_79s_trans_at (p := tH) (r1 := tS) (r2 := tA) (e0 := g) (e1 := g)
      (e2 := Equiv.refl _) hpack hap rfl hle
      (le_of_eq (P.assign_level E.Sm.M.hμ E.Sm.M.X)) htr' hsam
    have hjoin := infra_79s_trans_at (p := tH) (r1 := tA) (r2 := tX) (e0 := g)
      (e1 := Equiv.refl _) (e2 := eTie) hpack hap
      (P.assign_level E.Sm.M.hμ E.Sm.M.X) hle
      ((P.assign_level (D.hT.1 hI) (D.X I hI)).trans_le hle) hmid (SameGaloisType.symm htie)
    have hfold := infra_82_sgt_uncommon_general hjoin
    have hidx : g.trans eTie.symm = realEq := by
      simp only [g, eTie, realEq, Equiv.symm_trans, Equiv.symm_symm, Equiv.trans_assoc]
    exact ⟨realEq, hidx ▸ hfold⟩
  · have hS : SameGaloisType tH tX realEq (Equiv.refl _) := by
      suffices ∀ (q : TupleOver K S W (D.hT.1 hI) (D.X I hI)) (hνe : q.ν = #I)
          (hidx : q.idx = tX.idx),
          SameGaloisType tH q (realEq.trans (Equiv.cast hidx.symm)) (Equiv.refl q.idx) by
        simpa using this tX (P.assign_level (D.hT.1 hI) (D.X I hI)) rfl
      intro q hνe hidx
      obtain ⟨ν, hν, host, incl, hincl, idx, val⟩ := q
      have hνe' : ν = #I := by simpa using hνe
      subst hνe'
      have hsame : hν = D.hT.1 hI := proof_irrel _ _
      subst hsame
      have h0 : #(PEmpty.{u + 1}) < #I := by
        rw [Cardinal.mk_eq_zero]
        exact Cardinal.aleph0_pos.trans_le (W.eligible_infinite _ (D.hT.1 hI))
      obtain ⟨ψ, hψ, -⟩ :=
        (W.diagram_iso host (D.Y I hI) (fun i : PEmpty.{u + 1} => i.elim)
          (fun i : PEmpty.{u + 1} => i.elim) h0).1
          (W.diagram_empty host (D.Y I hI))
      refine ⟨#I, D.hT.1 hI, D.Y I hI, SystemArrow.refl _, ψ,
        W.structural_iso _ _ _ (W.isStructIso_refl _),
        W.structural_iso _ _ ψ hψ, ?_, ?_⟩
      · intro v
        exact (hv ⟨v⟩).elim
      · intro k
        exact (hv ⟨(val k).1⟩).elim
    exact ⟨realEq, hS⟩

end
end AEC
end

/-! ### From infra_83_ba_mark_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Bounded horizontal arity: the mark realizes the prescribed type.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **The mark realizes `p_{X_H}`** (proof of Lemma 8.3, aec.tex 3379): "The host-order embedding
identifies u with u_* and embeds X_H into X. The mixed stationary prescription first shows that the
mark in Y_H realizes p_{X_H}." REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): first
piece of `infra_83_bounded_arity_isolation_general`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the identification `realEq` is produced
here (3372 "The mixed stationary prescription first shows that the mark in Y_H realizes
p_{X_H}"), no longer a field of the evaluated template.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `hamR` is amalgamation on the sample
levels (aec.tex 2643 "At sufficiently closed levels, C has amalgamation"; aec.tex 3339 "on a
further class of sufficiently closed eligible levels"). `realEq` is read off the located `σ`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `hSL` is the fixed-data hypothesis of
`infra_83_bm_toA_general` (aec.tex 2103 "Fixed distinguished data are included in this request").
interpretation (not a repair of the English proof): 3379 "The host-order embedding identifies u
with u_*" is `G : L_H → L` from `infra_83_bm_toA_general` (3378 "Extend the partial matches to
embeddings of the entire orders J_H, W_H"). -/
theorem infra_83_ba_mark_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (hamR : ∀ μ (hμR : μ ∈ R) (hμ : μ ∈ W.eligible), General.AmalgamationAt W hμ)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc)
    (hLS : D.VertexLS) (hSL : DDFixedAt DD SL.pres SL.ft)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ D.T) :
    ∃ realEq : D.bIdx I hI ≃ (P.assign (D.hT.1 hI) (D.X I hI)).idx,
      SameGaloisType (asTuple (D.incl I hI) (hLS.1 I hI).1 (D.b I hI))
        (P.assign (D.hT.1 hI) (D.X I hI)) realEq (Equiv.refl _) := by
  classical
  let N : ℕ := 2
  let m := max (max #(D.JH I hI).α #(D.WH I hI).α) #I
  have hJ : #(D.JH I hI).α < Order.succ m :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ m)
  have hW : #(D.WH I hI).α < Order.succ m :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ m)
  obtain ⟨B⟩ := infra_83_bm_sample_general D.toEvalCol83G I hI N (Order.succ m)
  obtain ⟨E, hElab⟩ := ExpWit83.ofExpands hSL harr B.adm
  obtain ⟨φJ, φW, hm⟩ := infra_83_bm_charts_general D I hI N (by omega) _ B E hJ hW
  obtain ⟨toA, htoA, G, hG, -, hGdef, hcomm⟩ :=
    infra_83_bm_toA_general W hpack harr hcompIso D hLS hSL I hI E hElab φJ φW
  obtain ⟨σ, hloc⟩ :=
    infra_83_ba_mark_locate_general D hLS I hI N (by omega) _ B E φJ φW hm G hGdef
  have htr :=
    infra_83_ba_mark_transport_general D hLS I hI E toA htoA G hG hcomm σ hloc
  have hsam := infra_83_ba_mark_sample_general D I hI E toA htoA σ
  exact infra_83_ba_mark_join_general hpack hamR D hLS I hI E toA htoA σ htr hsam
    ((hTA (D.X I hI) E.Sm.M.X toA htoA).1)

end
end AEC
end

/-! ### From infra_83_bounded_arity_isolation_general -/
section
/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Bounded horizontal arity.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, "Bounded horizontal arity", 3372-3385): "The mixed stationary
prescription first shows that the mark in Y_H realizes p_{X_H}. ... It follows that tp(b, c/X_H) is
isolated relative to b." REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): restated from a trivially true support stub to a stage of the general `Template83G` (`Lemma83GeneralStages`).
REPAIR OF STUB DECOMPOSITION (Dec 8 night, stage-5 split; not of the paper): proved from the mark
piece `infra_83_ba_mark_general`, the matching piece `infra_83_ba_match_general` and the isolation
property `hmatch` of the levels of `R` (`MatchedIsolation83`, supplied in `infra_83_values_general`
by `infra_83_isolation_matched_general`; 3363 "Let H be a well-order of a sufficiently closed input
size λ", 3385 "its fragment bound is below λ by closure").
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): `hamR` is amalgamation at the levels of `R`
(aec.tex 2643 "At sufficiently closed levels, C has amalgamation"; aec.tex 3339 "on a further class
of sufficiently closed eligible levels"). -/
theorem infra_83_bounded_arity_isolation_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (hamR : ∀ μ (hμR : μ ∈ R) (hμ : μ ∈ W.eligible), General.AmalgamationAt W hμ)
    {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (D : Template83G W P R DD SL Hc)
    (hLS : D.VertexLS) (hSL : DDFixedAt DD SL.pres SL.ft)
    (hmatch : MatchedIsolation83 W R) : D.BoundedArity hLS := by
  intro I _ _ _ hI
  refine ⟨infra_83_ba_mark_general W P hpack harr hiso hTA hcompIso hElig R hR hamR D hLS hSL I hI,
    fun q cIdx c hc hq => ?_⟩
  obtain ⟨l, hl, hlR, hIl, A, U, toA, htoA, incl, hincl, ι, r, hr, hι, halm, dU, hd, himg, hExt,
    hIso⟩ := infra_83_ba_match_general W P hpack harr hiso hTA hcompIso hElig R hR D hLS hSL I hI q cIdx c
      hc hq
  exact hmatch #I l (D.hT.1 hI) hl (D.hTR hI) hlR hIl A U (D.X I hI) (D.Y I hI) toA htoA incl hincl
    (D.incl I hI) (hLS.1 I hI).1 r hr hι halm _ dU hd himg hExt hIso

end
end AEC
end
