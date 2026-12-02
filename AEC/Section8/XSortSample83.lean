module

public import AEC.Section8.Lemma83SampleLikeY

@[expose] public section

/-!
# Lemma 8.3: `X_H` as the `X`-sort of the `Y`-hull (sample and piece level)

English (Lemma 8.3 proof): "write the resulting chart orders as `J_H` … `X_H = F(J_H)`", both
directions of generation. In an `X`-sample-like structure the `Y`-language term hull of any
family meets the `X`-copy exactly in `F` of its own `X`-chart (`infra_83_XH_sort_sample`), and for
the template colors this holds in every witness sample of every piece (`infra_83_XH_sort_pieces`).
-/

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- **`X_H` as the `X`-sort of the `Y`-hull (sample level, proved).** English (Lemma 8.3 proof:
"write the resulting chart orders as `J_H` … `X_H = F(J_H)`", both directions of generation):
in an `X`-sample-like structure, the `Y`-language term hull of any family meets the `X`-copy
`F(emb)(J)` exactly in `F` of its own `X`-chart. So the `X`-sort part of the whole hull is
`F(J_H)` with `J_H` the `X`-chart points of the hull, and a `Y`-hull element in the `X` sort is
in this `X_H` by definition. -/
theorem infra_83_XH_sort_sample (E : OrderPresentation K) (n : ℕ) {N : Type u}
    [(LS83.pairLangM3 E n).Structure N] {J Jp : Type u} [LinearOrder J] [Nonempty J]
    [LinearOrder Jp] [Nonempty Jp] (emb : J ↪o Jp) (g : N ≃ (E.obj Jp).carrier)
    (hchart : ∀ (T : Set (E.obj Jp).carrier) [Nonempty (Lab83.chart emb T)],
      (∀ {k} (f : (LS83.pairLangR E).Functions k) (x : Fin k → N), (∀ i, g (x i) ∈ T) →
        g (xFun E n f x) ∈ T) →
      T ∩ Set.range (E.map emb) = Set.range (E.map (Lab83.chartEmb emb T)))
    {ι : Type} (v : ι → N)
    [Nonempty (Lab83.chart emb
      (g '' Set.range (@Hull83.hullVal _ _ ((psiM E n).reduct N) ι v)))] :
    g '' Set.range (@Hull83.hullVal _ _ ((psiM E n).reduct N) ι v) ∩ Set.range (E.map emb) =
      Set.range (E.map (Lab83.chartEmb emb
        (g '' Set.range (@Hull83.hullVal _ _ ((psiM E n).reduct N) ι v)))) := by
  letI := (psiM E n).reduct N
  set S := Set.range (Hull83.hullVal (L := LS83.pairLangM2 E n) v)
  have hS : S = Set.range fun t : (LS83.pairLangM2 E n).Term ι => t.realize v := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.out, (Hull83.hullVal_out v x).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Quotient.mk _ t, rfl⟩
  have hcl : ∀ {k} (f : (LS83.pairLangM2 E n).Functions k) (x : Fin k → N),
      (∀ i, x i ∈ S) → yFun E n f x ∈ S := by
    intro k f x hx
    rw [hS] at hx ⊢
    choose t ht using hx
    exact ⟨Term.func f t, by simp only [Term.realize, ht]⟩
  apply hchart
  intro k f x hx
  refine ⟨_, hcl ((chiM E n).onFunction f) x fun i => ?_, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hx i
  rwa [← g.injective hyx]


/-- **`X_H = F(J_H)` for the `X`-sort of every `Y`-piece of the template (proved).** For the
coherent colors of `infra_83_pairMS2_coherent_colors`, in each witness sample of piece `k`, the
`Y`-language hull of the `J`- and `Z`-coordinates meets the `X`-copy exactly in `F` of its own
`X`-chart, which is nonempty (it contains the `J`-coordinates). This is the paper's `X_H`: the
`X`-sort part of the whole hull. -/
theorem infra_83_XH_sort_pieces (P : SingleModelData K)
    (Pr : StationaryPrescription K oneVertexShape P.scheme) :
    ∃ (c : (m : ℕ) → 0 < m → Hull83.TpColorB (LS83.pairLangM3 P.E Pr.n) 3 m)
      (hc : ∀ (n : ℕ) (κ : Cardinal.{u}),
        Hull83.Joint (Hull83.TpSampleB (fun N _ => pairMAdmittedS2 P.E Pr.n N) 3) n c κ),
      (∀ {m m' : ℕ} (hm' : 0 < m') (hm : 0 < m) (f : Fin m' ↪o Fin m),
        c m' hm' = Hull83.tpResB 3 f (c m hm)) ∧
      ∀ k : ℕ, ∃ (J Jp : Type u) (_ : LinearOrder J) (_ : Nonempty J) (_ : LinearOrder Jp)
        (_ : Nonempty Jp) (emb : J ↪o Jp) (g : (Hull83.witB hc k).M ≃ (P.E.obj Jp).carrier)
        (_ : Nonempty (Lab83.chart emb (g '' Set.range (@Hull83.hullVal _ _
          ((psiM P.E Pr.n).reduct _) _ ((Hull83.witB hc k).v ∘
            Prod.map id (fun i : Fin 2 => i.castSucc)))))),
        g '' Set.range (@Hull83.hullVal _ _ ((psiM P.E Pr.n).reduct _) _
            ((Hull83.witB hc k).v ∘ Prod.map id (fun i : Fin 2 => i.castSucc))) ∩
            Set.range (P.E.map emb) =
          Set.range (P.E.map (Lab83.chartEmb emb (g '' Set.range (@Hull83.hullVal _ _
            ((psiM P.E Pr.n).reduct _) _ ((Hull83.witB hc k).v ∘
              Prod.map id (fun i : Fin 2 => i.castSucc)))))) := by
  obtain ⟨c, hc, hcoh, hθ, hρ, -⟩ := infra_83_pairMS2_coherent_colors P Pr
  refine ⟨c, hc, hcoh, fun k => ?_⟩
  obtain ⟨J, Jp, i1, i2, i3, i4, emb, g, hX, hch, hcx, -⟩ := (Hull83.witB hc k).mem.1.2
  obtain ⟨j, hj⟩ : ∃ j, P.E.skeleton (emb j) = g ((Hull83.witB hc k).v (0, 0)) :=
    (hcx _).1 ((thetaM_zero _ _ _).1 (Hull83.witB_realize hc hθ k 0 0))
  have hne : Nonempty (Lab83.chart emb (g '' Set.range (@Hull83.hullVal _ _
      ((psiM P.E Pr.n).reduct _) _ ((Hull83.witB hc k).v ∘
        Prod.map id (fun i : Fin 2 => i.castSucc))))) := by
    refine ⟨⟨j, ?_⟩⟩
    simp only [Lab83.chart, Set.mem_ofPred_eq]
    rw [hj]
    refine ⟨_, ⟨Quotient.mk _ (FirstOrder.Language.Term.var ((0 : Fin (k + 1)), (0 : Fin 2))),
      rfl⟩, ?_⟩
    rfl
  exact ⟨J, Jp, i1, i2, i3, i4, emb, g, hne,
    @infra_83_XH_sort_sample _ P.E Pr.n _ _ J Jp i1 i2 i3 i4 emb g (fun T _ hT => hch T hT) _ _ hne⟩

end AEC
