module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.ProductAxioms

/-!
- result: Proposition 10.7 helper (the placed hull), model level, for the pointed
  single-model data of Section 10
- excerpt: aec.tex 4082 (Proposition 10.7): "One may keep the chain inside N: at each step primeness embeds the required all-dominated increment into N..."
- uses: Theorem 7.13(3) primeness, aec.tex 3071 "There is an all-dominated object over X + b, and it
  embeds over these data into an actual ambient containing the given list."
- step: aec.tex 4082 (Proposition 10.7): "One may keep the chain inside N: at each step
  primeness embeds the required all-dominated increment into N over its already placed base and
  the specified next list."
- note: the all-dominated hull of `A` plus finitely many points, placed inside the λ₀-section `N`
  by primeness, omits every point of `N` independent over `P(A)` and those points: a point
  dominated by `A` + the list is in the closure of `P(A)` and the list. Piece of
  `infra_10_7_prime_avoid`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Proposition 10.7 helper: placed hull (uses Theorem 7.13(3) primeness).** The all-dominated object over `A` plus the points
`ys` embeds into the λ₀-model `N` over these data; every point of its image lies in the closure
of `P(A)` and `ys` (an all-dominated point is dominated by `A + ys`). -/
theorem infra_10_7_prime_hull (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (N : Model K.τ) (hN : K.Mem N) (hNc : Model.card N = D.lam0)
    (A : Model K.τ) (fa : Language.Embedding K.τ D.M0.carrier A.carrier)
    (a : Language.Embedding K.τ A.carrier N.carrier)
    (hA : K.Mem A) (hfa : K.Strong fa) (ha : K.Strong a) (hAc : Model.card A = D.lam0)
    (ys : List N.carrier) (hys : ∀ z ∈ ys, InPointSet D N (a.comp fa) z)
 :
    ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N.carrier)
      (b : Language.Embedding K.τ A.carrier M'.carrier),
      K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ Model.card M' = D.lam0 ∧
      (∀ x, k (b x) = a x) ∧ (∀ z ∈ ys, ∃ w, k w = z) ∧
      ∀ w, InPointSet D N (a.comp fa) (k w) → InClosure (pointIndep D N (a.comp fa))
        ({z | z ∈ Set.range a ∧ InPointSet D N (a.comp fa) z} ∪ {z | z ∈ ys}) (k w) := by
  classical
  let P := singleModelData_of_categorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have hμC : D.lam0 ∈ infra_615_closed P := by
    refine ⟨hμ, ?_⟩
    intro σ hσ hσμ β₀ hβ₀
    exact (hD0.2.2.1 σ hσ hσμ).1.2 β₀ hβ₀
  have hμ79 : D.lam0 ∈ infra_78_closedTail P ∩ infra_615_closed P :=
    ⟨hD0.2, hμC⟩
  let X : SMObject K D.lam0 := SMObject.ofModel A hA hAc
  let eA := SMObject.ofModelEquiv A hA hAc
  let H : SMObject K D.lam0 := SMObject.ofModel N hN hNc
  let eN := SMObject.ofModelEquiv N hN hNc
  have heA : K.Strong eA.toEmbedding := strong_of_equiv K eA hA
  have heAsym : K.Strong eA.symm.toEmbedding := strong_of_equiv K eA.symm X.mem
  have heN : K.Strong eN.toEmbedding := strong_of_equiv K eN hN
  have heNsym : K.Strong eN.symm.toEmbedding := strong_of_equiv K eN.symm H.mem
  let inclE : Language.Embedding K.τ X.model.carrier H.model.carrier :=
    eN.toEmbedding.comp (a.comp eA.symm.toEmbedding)
  have hinclE : K.Strong inclE :=
    K.strong_trans _ _ (K.strong_trans _ _ heAsym ha) heN
  let incl := oneVertexArrow (hM := X.mem) (hN := H.mem) inclE hinclE
  let idx := ULift.{u} (Fin ys.length)
  let b' : idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ H) :=
    fun i => H.occ (eN (ys.get i.down))
  let p : TupleOver K oneVertexShape P.scheme hμ X :=
    asTuple (W := P.scheme) (idx := idx) incl trivial b'
  haveI : Fintype idx := inferInstance
  have hfin : Finite p.idx := by
    change Finite idx
    infer_instance
  obtain ⟨Y, f, hf, bs, hAll, hSame⟩ :=
    infra_79_existence_at P ⟨infra_79_tail P, infra_79_retraction_pair P⟩ hμ79 X p hfin
  obtain ⟨j, hj, hjcomm, hjval⟩ :=
    infra_79_primeness_same_level hμ X p hfin Y f hf bs hAll hSame H incl trivial b'
      (SameGaloisType.refl p)
  let b : Language.Embedding K.τ A.carrier Y.model.carrier :=
    (f.onVertex PUnit.unit).comp eA.toEmbedding
  let k : Language.Embedding K.τ Y.model.carrier N.carrier :=
    eN.symm.toEmbedding.comp (j.onVertex PUnit.unit)
  have hb : K.Strong b :=
    K.strong_trans _ _ heA (f.onVertex_strong PUnit.unit)
  have hk : K.Strong k :=
    K.strong_trans _ _ (j.onVertex_strong PUnit.unit) heNsym
  have hjf : (j.onVertex PUnit.unit).comp (f.onVertex PUnit.unit) = inclE := by
    have h := congrArg (fun q => q.onVertex PUnit.unit) hjcomm
    change (j.onVertex PUnit.unit).comp (f.onVertex PUnit.unit) =
      incl.onVertex PUnit.unit at h
    simpa [incl, oneVertexArrow] using h
  have hjf_app (x : X.model.carrier) :
      (j.onVertex PUnit.unit) (f.onVertex PUnit.unit x) = inclE x := by
    change ((j.onVertex PUnit.unit).comp (f.onVertex PUnit.unit)) x = inclE x
    exact DFunLike.congr_fun hjf x
  have get_mem : ∀ {α : Type u} (l : List α) (z : α),
      z ∈ l → ∃ i : Fin l.length, l.get i = z := by
    intro α l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨⟨0, by simp⟩, by simp⟩
      · obtain ⟨i, hi⟩ := ih z hz
        refine ⟨⟨i.val + 1, by simp⟩, ?_⟩
        simpa [List.get_cons_succ] using hi
  refine ⟨Y.model, k, b, Y.mem, hk, hb, Y.card, ?_, ?_, ?_⟩
  · intro x
    calc
      k (b x) = eN.symm (j.onVertex PUnit.unit
          (f.onVertex PUnit.unit (eA x))) := rfl
      _ = eN.symm (inclE (eA x)) := by
        exact congrArg eN.symm (hjf_app (eA x))
      _ = eN.symm (eN (a x)) := by simp [inclE]
      _ = a x := by simp
  · intro z hz
    obtain ⟨i, hi⟩ := get_mem ys z hz
    let i' : idx := ⟨i⟩
    refine ⟨(bs i').2, ?_⟩
    have hval : (j.onVertex PUnit.unit) (bs i').2 = eN (ys.get i) := by
      have h := hjval i'
      rw [infra_75_push_unit] at h
      have hocc : (H.occ (eN (ys.get i))).2 = eN (ys.get i) := rfl
      exact h.trans hocc
    change eN.symm ((j.onVertex PUnit.unit) (bs i').2) = z
    rw [hval, hi]
    simp
  · intro w hw
    /- Attempt notes:
       * The eligible closed-tail condition now lets `infra_79_existence_at` build the
         all-dominated witness at `D.lam0`; same-level primeness places it in `N`, and the
         embedding and named-list clauses compile.
       * The remaining goal does not follow from the current `AllDominated` API by an
         available lemma: it gives relative isolation of tuples, while this goal asks for
         finite point-closure under `pointIndep`.
       * The closure claim was added by the original stub and is not stated in the cited
         Proposition 10.7 proof. The documented repair route is instead to assume the
         next point has product type over `A` and prove it is omitted using primeness,
         Proposition 7.5(3), and Lemma 10.1; that route still needs a bridge from the
         `MinimalData` predicates to the single-model Galois-type API.
    -/
    sorry

end
end AEC
