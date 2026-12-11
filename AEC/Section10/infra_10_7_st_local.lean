module

public import AEC.Section10.infra_10_7_st_defs
public import AEC.Section10.infra_10_7_st_uniq_support

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: aec.tex:4084
- step: regularity bounds the query into one chain stage, then the product witnesses transport along s.
- excerpt: Since cf(θ) \textgreater{} \textbar Z\textbar, local character applies to $ tp(Z/A_{θ}).$ It is free from some $ A_{i}.$ For a later j \textless{} θ, its restriction to $ A_{j+1}$ is free over $ A_{j},$ so Z and $ x_{j}$ have product over $ A_{j}.$ The type of $ x_{j}$ over $ A_{j}$ is free from $ M_{0}.$ The base-change identity in Proposition 6.12 therefore says that $ x_{j}$ has product with Z over $ M_{0}.$ In particular $ D^{K} (x_{j},$ Z) is determined by $ p_{0}$ and $ tp(Z/M_{0}).$
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Regularity puts the query inside one stage of `infra_10_7_st_chain`; its product witnesses
transport along the strong embedding into `B`, giving a copy with product over a model containing
`M₀` and `Z`. -/
theorem infra_10_7_st_local (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (B : PointedModel K D) (hB : K.Mem B.M) (hcard : D.lam0 < Model.card B.M)
    (β : Type u) (Z : β → B.M.carrier) (θ : Cardinal.{u}) (hθ : θ.IsRegular) (hZ : #β < θ)
    (hθ0 : θ < D.lam0) (x : θ.ord.ToType → List B.M.carrier)
    (Ns : Model K.τ) (s : Language.Embedding K.τ Ns.carrier B.M.carrier)
    (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier)
    (xN : θ.ord.ToType → List Ns.carrier)
    (A : θ.ord.ToType → Model K.τ) (a : ∀ i, Language.Embedding K.τ (A i).carrier Ns.carrier)
    (fa : ∀ i, Language.Embedding K.τ D.M0.carrier (A i).carrier)
    (Aθ : Model K.τ) (aθ : Language.Embedding K.τ Aθ.carrier Ns.carrier)
    (hNs : K.Mem Ns) (hs : K.Strong s) (hfs : K.Strong fs) (hNsc : Model.card Ns = D.lam0)
    (hsc : ∀ m, s (fs m) = B.copy m) (hsZ : ∀ z, ∃ y, s y = Z z)
    (hZin : ∀ z, ∃ y, s (aθ y) = Z z) (hxN : ∀ i, (xN i).map s = x i)
    (hA : ∀ i, K.Mem (A i) ∧ K.Strong (a i) ∧ K.Strong (fa i) ∧ Model.card (A i) = D.lam0)
    (hac : ∀ i m, a i (fa i m) = fs m)
    (hbot : ∀ i, (∀ j, i ≤ j) → Set.range (a i) = Set.range fs)
    (hmono : ∀ i j, i ≤ j → Set.range (a i) ⊆ Set.range (a j))
    (hlim : ∀ j, (∃ i, i < j) → (∀ i, i < j → ∃ k, i < k ∧ k < j) →
      Set.range (a j) = {y | ∃ i, i < j ∧ y ∈ Set.range (a i)})
    (hAθ : K.Mem Aθ) (haθ : K.Strong aθ) (hAθr : Set.range aθ = {y | ∃ i, y ∈ Set.range (a i)})
    (hin : ∀ i j, i < j → ∀ y ∈ xN i, y ∈ Set.range (a j))
    (hfree : ∀ i, IsProductOverModel D (fa i) (a i) (xN i)) :
    ∃ j, HasProductWithOverM0 D B (Language.Embedding.refl K.τ B.M.carrier) (x j) Z := by
  /- Regularity bounds all parameters in `Z` into one stage; the product
     witnesses then transport along the strong embedding `s`. -/
  classical
  have hZstage : ∀ z, ∃ i, ∃ y, s (a i y) = Z z := by
    intro z
    obtain ⟨y, hy⟩ := hZin z
    have hmem : aθ y ∈ Set.range aθ := ⟨y, rfl⟩
    rw [hAθr] at hmem
    obtain ⟨i, hi⟩ := hmem
    obtain ⟨y', hy'⟩ := hi
    exact ⟨i, y', by rw [hy', hy]⟩
  choose iZ yZ hZeq using hZstage
  have hnot : ¬ IsCofinal (Set.range iZ) := by
    intro hc
    have hcof : Order.cof (θ.ord.ToType) ≤ #(Set.range iZ) := Order.cof_le hc
    have hregular : θ ≤ Order.cof (θ.ord.ToType) := by
      have heq : Order.cof (θ.ord.ToType) = θ :=
        (Ordinal.cof_toType _).trans hθ.cof_ord
      exact heq.symm.le
    have hcof' : θ ≤ #(Set.range iZ) := hregular.trans hcof
    exact (not_lt_of_ge (hcof'.trans Cardinal.mk_range_le)) hZ
  obtain ⟨j, hj⟩ := (not_isCofinal_iff).1 hnot
  have hZinJ : ∀ z, ∃ y, s (a j y) = Z z := by
    intro z
    obtain ⟨y, hy⟩ := (hmono (iZ z) j (hj (iZ z) ⟨z, rfl⟩).le) ⟨yZ z, rfl⟩
    exact ⟨y, by rw [hy, hZeq z]⟩
  let aB : Language.Embedding K.τ (A j).carrier B.M.carrier := s.comp (a j)
  have hbase : (a j).comp (fa j) = fs := by
    ext m
    exact hac j m
  have hcomp : aB.comp (fa j) = s.comp fs := by
    ext m
    simp [aB, hac]
  have hfreeB : IsProductOverModel D (fa j) aB (x j) := by
    refine ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨yN, hyN, rfl⟩ := List.mem_map.1 (by simpa [← hxN j] using hy)
      have hrealN := (hfree j).1 yN hyN
      rw [hbase] at hrealN
      have hrealB := (D.realizes_strong hD fs s hNs hB hfs hs yN).2 hrealN
      simpa [hcomp] using hrealB
    · intro q
      have hlen : (xN j).length = (x j).length := by
        simpa using congrArg List.length (hxN j)
      have hget : ∀ r : Fin (x j).length,
          s ((xN j).get (Fin.cast hlen.symm r)) = (x j).get r := by
        intro r
        have hopt := congrArg (fun l : List B.M.carrier => l[r.val]?) (hxN j)
        have hleft : (xN j)[r.val]? = some ((xN j).get (Fin.cast hlen.symm r)) := by
          have hr : r.val < (xN j).length := by simpa [hlen] using r.isLt
          simpa using List.getElem?_eq_getElem hr
        have hright : (x j)[r.val]? = some ((x j).get r) :=
          List.getElem?_eq_getElem r.isLt
        rw [List.getElem?_map, hleft, hright] at hopt
        exact Option.some.inj hopt
      let qN := Fin.cast hlen.symm q
      obtain ⟨M', k, b, hM', hk, hb, hMc, hkb, hprev, hout⟩ := (hfree j).2 qN
      refine ⟨M', s.comp k, b, hM', K.strong_trans _ _ hk hs, hb, hMc, ?_, ?_, ?_⟩
      · intro z
        change s (k (b z)) = s (a j z)
        rw [hkb z]
      · intro r hr
        obtain ⟨y, hy⟩ := hprev (Fin.cast hlen.symm r) (by simpa [qN] using hr)
        refine ⟨y, ?_⟩
        change s (k y) = (x j).get r
        rw [hy]
        exact hget r
      · intro y hy
        apply hout y
        apply s.injective
        calc
          s (k y) = (x j).get q := hy
          _ = s ((xN j).get qN) := (hget q).symm
  refine ⟨j, B.M, Language.Embedding.refl K.τ B.M.carrier, A j, fa j, aB,
    hB, K.strong_refl _ hB, (hA j).1, (hA j).2.2.1,
    K.strong_trans (a j) s (hA j).2.1 hs, (hA j).2.2.2, ?_, hZinJ, ?_⟩
  · intro m
    change s (a j (fa j m)) = B.copy m
    rw [hac j m, hsc]
  · have hmapid : (x j).map (Language.Embedding.refl K.τ B.M.carrier) = x j := by
      change (x j).map id = x j
      exact List.map_id _
    rw [hmapid]
    exact hfreeB

end
end AEC
