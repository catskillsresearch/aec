module

public import AEC.Section10.ResultsSupport
public import AEC.Section10.Infra_10_4
public import AEC.Section10.Infra_10_5_a
public import AEC.Section2.FiniteHull
public import AEC.Section4.StableDiagramConstruction

@[expose] public section
/-! ### From infra_10_5_maximal_extend -/
section
/-!
Choose a maximal independent subset S of a finite F. Every y ∈ F \ S fails to independently extend S, so Lemma 10.4 says that every model containing S in the actual configuration must contain all of F. If x independently extends S, the avoiding dominated model from Lemma 10.4 can be adjoined while retaining F, x.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- If `F` forces `x` and `S` is a nonempty maximal independent subset of `F`,
then `x` does not independently extend `S`. The omitting model of `S` supplied
by Lemma 10.4 retains every point of `F` and still omits `x`. -/
theorem infra_10_5_maximal_extend (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0)
    (F : Set M.carrier) (hFin : F.Finite) (hFP : F ⊆ {x | InPointSet D M incl x})
    (x : M.carrier) (hx : InPointSet D M incl x) (hFor : Forces D M incl F x)
    (S : Set M.carrier) (hmax : MaximallyIndependent (pointIndep D M incl) F S)
    (hxF : x ∉ F) (hS : S ≠ ∅) :
    ¬ IndependentlyExtends (pointIndep D M incl) x S := by
  intro hext
  obtain ⟨ys, hI, hys⟩ := hmax.2.1
  have hSeq : S = {y | y ∈ ys} := by
    ext z
    change z ∈ S ↔ z ∈ ys
    exact hys z
  have hfor : ∀ y ∈ F, Forces D M incl {z | z ∈ ys} y := by
    intro y hy
    have hyP : InPointSet D M incl y := hFP hy
    have hnot : ¬ IndependentlyExtends (pointIndep D M incl) y {z | z ∈ ys} := by
      simpa [hSeq] using hmax.2.2 y hy
    exact Classical.not_not.mp
      ((infra_10_4_omit_to_indep K D hD M incl hM hstrong hcard ys y hI hyP).mt hnot)
  have hindep : IndependentlyExtends (pointIndep D M incl) x {y | y ∈ ys} := by
    simpa [hSeq] using hext
  exact infra_10_5_forced_retained K D hD M incl hM hstrong hcard hls0 ys x hI hx
    hindep F hFin hFP hxF hfor hFor

end
end AEC
end

/-! ### From infra_10_5_forces -/
section
/-!
# Hole tip `infra_10_5_forces`

Theorem 10.5(1): finite closure is the set of points forced by `F`.
The nonempty maximal-extension case is `infra_10_5_maximal_extend`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

private theorem forces_mono {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    {F G : Set M.carrier} {x : M.carrier} (hFG : F ⊆ G)
    (h : Forces D M incl F x) : Forces D M incl G x := by
  intro N g f0 b hN hg hf0 hcard hcomp hb hcov W f Dmod d0 dW hW hDm hf hdW hcardW hcardD hface hhit
  exact h N g f0 b hN hg hf0 hcard hcomp hb (fun a ha => hcov a (hFG ha))
    W f Dmod d0 dW hW hDm hf hdW hcardW hcardD hface
    (fun a ha c hc => hhit a (hFG ha) c hc)

private theorem finiteIndependent_nil {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier) :
    FiniteIndependent D M incl [] := by
  refine ⟨List.nodup_nil, fun _ h => by simp at h, ?_⟩
  intro N f _ ys _ _ _ _ _ hys
  have hnil : ys = [] := List.map_eq_nil_iff.mp hys
  simpa [hnil] using D.empty N f

theorem finiteIndependent_singleton {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (hM : K.Mem M)
    {x : M.carrier} (hx : InPointSet D M incl x) : FiniteIndependent D M incl [x] := by
  refine ⟨List.nodup_singleton x, fun a ha => by simp at ha; simpa [ha] using hx, ?_⟩
  intro N f g ys hN hf hg _ hcomp hys
  have hlen : ys.length = 1 := by simpa using congrArg List.length hys
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hb : g b = x := by simpa using hys
  obtain ⟨N0, f0, g0, b0, hN0, hf0, hg0, _, hcomp0, hb0, hr0⟩ := hx
  have hreal : D.realizes M incl x := by
    have hiff := hD.map_strong N0 M f0 g0 [b0] hN0 hM hf0 hg0
    have hleft : D.productCopies N0 f0 [b0] := (D.singleton N0 f0 b0).mpr hr0
    have hright : D.productCopies M (g0.comp f0) [g0 b0] := hiff.mp hleft
    simpa [hcomp0, hb0, D.singleton] using hright
  have hiff := hD.map_strong N M f g [b] hN hM hf hg
  have hright : D.productCopies M (g.comp f) [g b] := by
    simpa [hcomp, hb, D.singleton] using hreal
  exact hiff.mpr hright

/-- A point of `P(M)` lies outside the image of `M₀`, so the empty set does not force it. -/
private theorem not_forces_empty {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (hM : K.Mem M)
    {x : M.carrier} (hx : InPointSet D M incl x) : ¬ Forces D M incl ∅ x := by
  intro hFor
  obtain ⟨N, f0, g, b, hN, hf0, hg, hcard, hcomp, hb, hr⟩ := hx
  have hb_out : ∀ d, f0 d ≠ b := by
    intro d hd
    have hiff := hD.map_strong D.M0 N (Language.Embedding.refl K.τ D.M0.carrier) f0 [d]
      D.inM0 hN (K.strong_refl _ D.inM0) hf0
    have hright : D.productCopies N (f0.comp (Language.Embedding.refl K.τ D.M0.carrier)) [f0 d] := by
      simpa [hd, D.singleton] using hr
    have hleft : D.productCopies D.M0 (Language.Embedding.refl K.τ D.M0.carrier) [d] :=
      hiff.mpr (by simpa using hright)
    exact D.nonalgebraic d ((D.singleton _ _ d).mp (by simpa using hleft))
  have hcov : ∀ a ∈ (∅ : Set M.carrier), ∃ c, g c = a := fun _ h => by simp at h
  have hhit : ∀ a ∈ (∅ : Set M.carrier), ∀ c, g c = a →
      ∃ d, f0 d = (Language.Embedding.refl K.τ N.carrier) c := fun _ h => by simp at h
  have hface : (Language.Embedding.refl K.τ N.carrier).comp f0 =
      f0.comp (Language.Embedding.refl K.τ D.M0.carrier) := by
    ext a
    simp
  obtain ⟨d, hd⟩ := hFor N g f0 b hN hg hf0 hcard hcomp hb hcov N
    (Language.Embedding.refl K.τ N.carrier) D.M0 (Language.Embedding.refl K.τ D.M0.carrier) f0
    hN D.inM0 (K.strong_refl _ hN) hf0 hcard D.card_eq hface hhit
  exact hb_out d hd

private theorem pointIndep_empty {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier) :
    pointIndep D M incl (∅ : Set M.carrier) := by
  refine ⟨[], finiteIndependent_nil D M incl, ?_⟩
  intro z
  simp

/-- A finite set has an inclusion-maximal `pointIndep` subset. -/
theorem exists_maximal_independent {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (F : Set M.carrier) (hF : F.Finite) :
    ∃ S : Set M.carrier, MaximallyIndependent (pointIndep D M incl) F S := by
  classical
  let s := hF.toFinset
  have hs : (s : Set M.carrier) = F := hF.coe_toFinset
  have grow : ∀ n, ∀ t : Finset M.carrier, (s \ t).card = n → ↑t ⊆ (s : Set M.carrier) →
      pointIndep D M incl (↑t) →
      ∃ u : Finset M.carrier, t ⊆ u ∧ ↑u ⊆ (s : Set M.carrier) ∧
        pointIndep D M incl (↑u) ∧
        ∀ a ∈ s, ¬ IndependentlyExtends (pointIndep D M incl) a (↑u) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t hn hsub hI
      by_cases h : ∃ a ∈ s, IndependentlyExtends (pointIndep D M incl) a (↑t)
      · obtain ⟨a, ha, hext⟩ := h
        have hnotin : a ∉ t := by
          intro hat
          exact hext.1 (Finset.mem_coe.mpr hat)
        have hI' : pointIndep D M incl (↑(insert a t)) := by
          simpa [Finset.coe_insert] using hext.2
        have hsub' : ↑(insert a t) ⊆ (s : Set M.carrier) := by
          intro z hz
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
          rcases hz with rfl | hz
          · exact Finset.mem_coe.mpr ha
          · exact hsub hz
        have hlt : (s \ insert a t).card < n := by
          rw [← hn]
          refine Finset.card_lt_card ⟨?_, ?_⟩
          · intro z hz
            simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hz ⊢
            exact ⟨hz.1, hz.2.2⟩
          · intro hle
            have hmem : a ∈ s \ t := by simp [Finset.mem_sdiff, ha, hnotin]
            have hmem' := hle hmem
            simp [Finset.mem_sdiff, Finset.mem_insert] at hmem'
        have htin : ↑(insert a t) ⊆ (s : Set M.carrier) := hsub'
        obtain ⟨u, htu, hus, hIu, hmax⟩ := ih _ hlt (insert a t) rfl htin hI'
        exact ⟨u, (Finset.subset_insert a t).trans htu, hus, hIu, hmax⟩
      · exact ⟨t, fun _ ha => ha, hsub, hI, fun a ha hext => h ⟨a, ha, hext⟩⟩
  have h0 : pointIndep D M incl (↑(∅ : Finset M.carrier)) := by
    simpa using pointIndep_empty D M incl
  obtain ⟨u, -, hus, hIu, hmax⟩ := grow s.card ∅ (by simp) (by simp) h0
  refine ⟨↑u, ?_, hIu, ?_⟩
  · intro z hz
    exact hs ▸ hus hz
  · intro y hy
    have hy' : y ∈ s := Finset.mem_coe.mp (show y ∈ (s : Set M.carrier) from hs ▸ hy)
    exact hmax y hy'

theorem infra_10_5_forces (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    let P := {x | InPointSet D M incl x}
    let cl := pointClosure D M incl
    ∀ F : Set M.carrier, F.Finite → F ⊆ P → ∀ x, x ∈ P → (x ∈ cl F ↔ Forces D M incl F x) := by
  intro P cl F hFin hFP x hx
  constructor
  · intro hxcl
    have hcl : InClosure (pointIndep D M incl) F x := by
      have hxcl' : InPointSet D M incl x ∧ InClosure (pointIndep D M incl) F x := by
        simpa [cl, pointClosure] using hxcl
      exact hxcl'.2
    obtain ⟨F', hF'sub, _, hInf⟩ := hcl
    obtain ⟨S, hmax, hnot⟩ := hInf
    obtain ⟨ys, hI, hys⟩ := hmax.2.1
    have hSeq : S = {y | y ∈ ys} := by
      ext z
      change z ∈ S ↔ z ∈ ys
      exact hys z
    have hnot' : ¬ IndependentlyExtends (pointIndep D M incl) x {y | y ∈ ys} := by
      simpa [hSeq] using hnot
    have hxP : InPointSet D M incl x := by simpa [P] using hx
    have hForS : Forces D M incl {y | y ∈ ys} x :=
      Classical.not_not.mp
        ((infra_10_4_omit_to_indep K D hD M incl hM hstrong hcard ys x hI hxP).mt hnot')
    have hsub : {y | y ∈ ys} ⊆ F := by
      intro z hz
      exact hF'sub (hmax.1 ((hys z).mpr hz))
    exact forces_mono D M incl hsub hForS
  · intro hFor
    obtain ⟨S, hmax⟩ := exists_maximal_independent D M incl F hFin
    have hxP : InPointSet D M incl x := by simpa [P] using hx
    have hnot : ¬ IndependentlyExtends (pointIndep D M incl) x S := by
      intro hext
      by_cases hxF : x ∈ F
      · exact (hmax.2.2 x hxF) hext
      · by_cases hS0 : S = ∅
        · by_cases hFe : F.Nonempty
          · obtain ⟨y, hy⟩ := hFe
            have hyP : InPointSet D M incl y := hFP hy
            have hIy := finiteIndependent_singleton D hD M incl hM hyP
            have hyext : IndependentlyExtends (pointIndep D M incl) y ∅ := by
              refine ⟨by simp, [y], hIy, ?_⟩
              intro z
              simp [Set.mem_singleton_iff, List.mem_singleton]
            exact (hmax.2.2 y hy) (by simpa [hS0] using hyext)
          · have hF0 : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hFe
            exact not_forces_empty D hD M incl hM hxP (by simpa [hF0] using hFor)
        · exact infra_10_5_maximal_extend K D hD M incl hM hstrong hcard hls0 F hFin hFP x hxP
            hFor S hmax hxF hS0 hext
    have hmem : x ∈ pointClosure D M incl F :=
      ⟨hxP, ⟨F, subset_rfl, hFin, ⟨S, hmax, hnot⟩⟩⟩
    simpa [cl] using hmem

end
end AEC
end

/-! ### From infra_10_5_pregeom_idem -/
section
/-!
Idempotence for `cl_M`: `cl_M(cl_M(F)) ⊆ cl_M(F)` whenever `F ⊆ P(M)`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

private theorem closure_mono {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    {A B : Set M.carrier} (hAB : A ⊆ B) :
    pointClosure D M incl A ⊆ pointClosure D M incl B := by
  intro x hx
  have hx' : InPointSet D M incl x ∧ InClosure (pointIndep D M incl) A x := by
    simpa [pointClosure] using hx
  simpa [pointClosure] using And.intro hx'.1 (InClosure.mono hAB hx'.2)

private theorem forces_mono_pregeom_idem {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    {F G : Set M.carrier} {x : M.carrier} (hFG : F ⊆ G)
    (h : Forces D M incl F x) : Forces D M incl G x := by
  intro N g f0 b hN hg hf0 hcardN hcomp hb hcov W f Dmod d0 dW hW hDm hf hdW hcardW hcardD
    hface hhit
  exact h N g f0 b hN hg hf0 hcardN hcomp hb (fun a ha => hcov a (hFG ha))
    W f Dmod d0 dW hW hDm hf hdW hcardW hcardD hface
    (fun a ha c hc => hhit a (hFG ha) c hc)

private theorem closure_iff_forces (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    ∀ F : Set M.carrier, F.Finite → F ⊆ {x | InPointSet D M incl x} →
      ∀ x, x ∈ {x | InPointSet D M incl x} →
        (x ∈ pointClosure D M incl F ↔ Forces D M incl F x) := by
  simpa using infra_10_5_forces K D hD M incl hM hstrong hcard hls0

private theorem point_extends_empty {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (hM : K.Mem M)
    {x : M.carrier} (hx : InPointSet D M incl x) :
    IndependentlyExtends (pointIndep D M incl) x (∅ : Set M.carrier) := by
  refine ⟨by simp, ?_⟩
  refine ⟨[x], finiteIndependent_singleton D hD M incl hM hx, ?_⟩
  intro z
  simp [List.mem_singleton, Set.mem_singleton_iff]

private theorem point_not_closure_empty {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (hM : K.Mem M)
    {x : M.carrier} (hx : InPointSet D M incl x) :
    x ∉ pointClosure D M incl (∅ : Set M.carrier) := by
  intro hxcl
  have hx' : InPointSet D M incl x ∧ InClosure (pointIndep D M incl) (∅ : Set M.carrier) x := by
    simpa [pointClosure] using hxcl
  obtain ⟨F, hFsub, _, hInf⟩ := hx'.2
  have hF0 : F = ∅ := Set.subset_empty_iff.mp hFsub
  obtain ⟨S, hmax, hnot⟩ := hInf
  have hS0 : S = ∅ := Set.subset_empty_iff.mp (hF0 ▸ hmax.1)
  exact hnot (by simpa [hS0] using point_extends_empty D hD M incl hM hx)

theorem infra_10_5_pregeom_idem (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    ∀ F : Set M.carrier, F ⊆ {x | InPointSet D M incl x} →
      pointClosure D M incl (pointClosure D M incl F) ⊆ pointClosure D M incl F := by
  intro F hFP x hx
  have hxpair : InPointSet D M incl x ∧
      InClosure (pointIndep D M incl) (pointClosure D M incl F) x := by
    simpa [pointClosure] using hx
  obtain ⟨H, hHF, hHfin, hHinf⟩ := hxpair.2
  by_cases hxH : x ∈ H
  · exact hHF hxH
  by_cases hH0 : H = ∅
  · have hx0 : x ∈ pointClosure D M incl (∅ : Set M.carrier) := by simpa [hH0] using
      (by simpa [pointClosure] using And.intro hxpair.1 ⟨H, subset_rfl, hHfin, hHinf⟩ :
        x ∈ pointClosure D M incl H)
    exact absurd hx0 (point_not_closure_empty D hD M incl hM hxpair.1)
  classical
  let s := hHfin.toFinset
  have hs : (s : Set M.carrier) = H := hHfin.coe_toFinset
  have hwit : ∀ y ∈ s, ∃ Fy : Set M.carrier, Fy ⊆ F ∧ Fy.Finite ∧
      y ∈ pointClosure D M incl Fy := by
    intro y hy
    have hyF : y ∈ pointClosure D M incl F := hHF (hs ▸ Finset.mem_coe.mpr hy)
    have hypair : InPointSet D M incl y ∧ InClosure (pointIndep D M incl) F y := by
      simpa [pointClosure] using hyF
    obtain ⟨Fy, hsub, hfin, hinf⟩ := hypair.2
    refine ⟨Fy, hsub, hfin, ?_⟩
    simpa [pointClosure] using And.intro hypair.1 ⟨Fy, subset_rfl, hfin, hinf⟩
  have hch : ∀ y : s, ∃ Fy : Set M.carrier, Fy ⊆ F ∧ Fy.Finite ∧
      (y : M.carrier) ∈ pointClosure D M incl Fy := fun y => hwit y y.2
  choose Fy hsub hfin hmem using hch
  let U : Set M.carrier := ⋃ y : s, Fy y
  have hUF : U ⊆ F := by
    intro z hz
    simp only [U, Set.mem_iUnion] at hz
    obtain ⟨y, hz⟩ := hz
    exact hsub y hz
  have hUfin : U.Finite := Set.finite_iUnion (fun y => hfin y)
  have hUP : U ⊆ {z | InPointSet D M incl z} := hUF.trans hFP
  have hHP : H ⊆ {z | InPointSet D M incl z} := by
    intro y hy
    have : InPointSet D M incl y ∧ InClosure (pointIndep D M incl) F y := by
      simpa [pointClosure] using hHF hy
    exact this.1
  have hHu : ∀ y ∈ H, y ∈ pointClosure D M incl U := by
    intro y hy
    have hy' : y ∈ (s : Set M.carrier) := by simpa [hs] using hy
    let yt : s := ⟨y, Finset.mem_coe.mp hy'⟩
    have hFy : Fy yt ⊆ U := by
      intro z hz
      simp only [U, Set.mem_iUnion]
      exact ⟨yt, hz⟩
    exact closure_mono D M incl hFy (hmem yt)
  have hxclH : x ∈ pointClosure D M incl H := by
    simpa [pointClosure] using And.intro hxpair.1 ⟨H, subset_rfl, hHfin, hHinf⟩
  have hForH : Forces D M incl H x :=
    (closure_iff_forces K D hD M incl hM hstrong hcard hls0 H hHfin hHP x hxpair.1).mp hxclH
  obtain ⟨S, hmax⟩ := exists_maximal_independent D M incl U hUfin
  have hSne : S ≠ ∅ := by
    intro hS0
    have hU0 : U = ∅ := by
      ext z
      constructor
      · intro hz
        exact False.elim ((hmax.2.2 z hz)
          (by simpa [hS0] using point_extends_empty D hD M incl hM (hUP hz)))
      · intro hz
        simp at hz
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hH0
    have hy0 : y ∈ pointClosure D M incl (∅ : Set M.carrier) := by
      simpa [hU0] using hHu y hy
    have hyP : InPointSet D M incl y := hHP hy
    exact point_not_closure_empty D hD M incl hM hyP hy0
  obtain ⟨ys, hI, hys⟩ := hmax.2.1
  have hSeq : S = {y | y ∈ ys} := by
    ext z
    change z ∈ S ↔ z ∈ ys
    exact hys z
  have hfor : ∀ y ∈ H, Forces D M incl {z | z ∈ ys} y := by
    intro y hy
    have hyP : InPointSet D M incl y := hHP hy
    have hyU : y ∈ pointClosure D M incl U := hHu y hy
    have hForU : Forces D M incl U y :=
      (closure_iff_forces K D hD M incl hM hstrong hcard hls0 U hUfin hUP y hyP).mp hyU
    have hnot : ¬ IndependentlyExtends (pointIndep D M incl) y S := by
      by_cases hyUm : y ∈ U
      · exact hmax.2.2 y hyUm
      · exact infra_10_5_maximal_extend K D hD M incl hM hstrong hcard hls0 U hUfin hUP y hyP
          hForU S hmax hyUm hSne
    have hnot' : ¬ IndependentlyExtends (pointIndep D M incl) y {z | z ∈ ys} := by
      simpa [hSeq] using hnot
    exact Classical.not_not.mp
      ((infra_10_4_omit_to_indep K D hD M incl hM hstrong hcard ys y hI hyP).mt hnot')
  have hnotx : ¬ IndependentlyExtends (pointIndep D M incl) x S := by
    intro hext
    have hindep : IndependentlyExtends (pointIndep D M incl) x {y | y ∈ ys} := by
      simpa [hSeq] using hext
    have hnotFor : ¬ Forces D M incl (H ∪ {y | y ∈ ys}) x :=
      infra_10_5_omit_union K D hD M incl hM hstrong hcard hls0 ys x hI hxpair.1 hindep H hHfin hHP
        hxH hfor
    exact hnotFor (forces_mono_pregeom_idem D M incl Set.subset_union_left hForH)
  have hxU : x ∈ pointClosure D M incl U := by
    simpa [pointClosure] using And.intro hxpair.1
      ⟨U, subset_rfl, hUfin, ⟨S, hmax, hnotx⟩⟩
  exact closure_mono D M incl hUF hxU

end
end AEC
end

/-! ### From infra_10_5_rel_closed -/
section
/-!
`P(A)` is relatively closed in `P(M)`: a point of `M` in the closure of the image of `P(A)`
already lies in that image.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

private theorem closure_mono_rel_closed {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    {A B : Set M.carrier} (hAB : A ⊆ B) :
    pointClosure D M incl A ⊆ pointClosure D M incl B := by
  intro x hx
  have hx' : InPointSet D M incl x ∧ InClosure (pointIndep D M incl) A x := by
    simpa [pointClosure] using hx
  simpa [pointClosure] using And.intro hx'.1 (InClosure.mono hAB hx'.2)

private theorem closure_iff_forces_rel_closed (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    ∀ G : Set M.carrier, G.Finite → G ⊆ {z | InPointSet D M incl z} →
      ∀ z, InPointSet D M incl z →
        (z ∈ pointClosure D M incl G ↔ Forces D M incl G z) := by
  simpa using infra_10_5_forces K D hD M incl hM hstrong hcard hls0

private theorem realizes_of_point {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (hM : K.Mem M)
    {x : M.carrier} (hx : InPointSet D M incl x) : D.realizes M incl x := by
  obtain ⟨N0, f0, g0, b0, hN0, hf0, hg0, _, hcomp0, hb0, hr0⟩ := hx
  have hiff := hD.map_strong N0 M f0 g0 [b0] hN0 hM hf0 hg0
  have hleft : D.productCopies N0 f0 [b0] := (D.singleton N0 f0 b0).mpr hr0
  have hright : D.productCopies M (g0.comp f0) [g0 b0] := hiff.mp hleft
  simpa [hcomp0, hb0, D.singleton] using hright

theorem infra_10_5_rel_closed (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0)
    (A : Model K.τ) (fA : Language.Embedding K.τ D.M0.carrier A.carrier)
    (g : Language.Embedding K.τ A.carrier M.carrier)
    (hA : K.Mem A) (hfA : K.Strong fA) (hg : K.Strong g) (hcomp : g.comp fA = incl)
    (hAcard : D.lam0 ≤ Model.card A) {x : M.carrier}
    (hx : x ∈ pointClosure D M incl (g '' {a | InPointSet D A fA a})) :
    ∃ a, InPointSet D A fA a ∧ g a = x := by
  classical
  have hinf : ℵ₀ ≤ D.lam0 := (isLSBound_ls K).1.trans hls0
  have hxpair : InPointSet D M incl x ∧
      InClosure (pointIndep D M incl) (g '' {a | InPointSet D A fA a}) x := by
    simpa [pointClosure] using hx
  obtain ⟨H, hHsub, hHfin, hInf⟩ := hxpair.2
  let s := hHfin.toFinset
  have hs : (s : Set M.carrier) = H := hHfin.coe_toFinset
  have hpre : ∀ z : s, ∃ a, InPointSet D A fA a ∧ g a = (z : M.carrier) := by
    intro z
    have hz : (z : M.carrier) ∈ g '' {a | InPointSet D A fA a} := hHsub (hs ▸ (z.2))
    obtain ⟨a, ha, hga⟩ := hz
    exact ⟨a, ha, hga⟩
  choose pre hpreP hpreG using hpre
  let Fset : Set A.carrier := Set.range pre
  have hFfin : Fset.Finite := Set.finite_range pre
  have hHimg : H ⊆ g '' Fset := by
    intro z hz
    have hz' : z ∈ (s : Set M.carrier) := by simpa [hs] using hz
    let zt : s := ⟨z, Finset.mem_coe.mp hz'⟩
    refine ⟨pre zt, ⟨zt, rfl⟩, ?_⟩
    simpa using hpreG zt
  let base : Set A.carrier := Set.range (⇑fA) ∪ Fset
  have hbase : #base ≤ D.lam0 := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    refine Cardinal.add_le_of_le hinf ?_ ?_
    · calc
        #(Set.range (⇑fA)) ≤ #(D.M0.carrier) := Cardinal.mk_range_le
        _ = Model.card D.M0 := by simp [Model.card]
        _ = D.lam0 := D.card_eq
    · exact (le_of_lt (Set.Finite.lt_aleph0 hFfin)).trans hinf
  obtain ⟨D0, iA, hD0, hiA, hcardD0, hcovA⟩ :=
    exists_strong_hull_exact_card K D.lam0 hls0 hinf A hA hAcard base hbase
  have himgA : ∀ a, ∃ b, iA b = fA a := fun a => hcovA (fA a) (Or.inl ⟨a, rfl⟩)
  let fD := factorEmbedding (L := K.τ) fA iA himgA
  have hfDcomp : iA.comp fD = fA := factorEmbedding_comp (L := K.τ) fA iA himgA
  have hfD : K.Strong fD := K.coherence fD fA iA hfA hiA hfDcomp
  have hMcard : D.lam0 ≤ Model.card M := hAcard.trans (by
    simpa [Model.card] using (Cardinal.mk_le_of_injective g.injective))
  let pictured : Set M.carrier := g '' Set.range iA ∪ {x}
  have hpic : #pictured ≤ D.lam0 := by
    refine (Cardinal.mk_union_le _ _).trans ?_
    refine Cardinal.add_le_of_le hinf ?_ ?_
    · calc
        #(g '' Set.range iA) ≤ #(D0.carrier) := (Cardinal.mk_image_le).trans Cardinal.mk_range_le
        _ = Model.card D0 := by simp [Model.card]
        _ = D.lam0 := hcardD0
    · have : #({x} : Set M.carrier) ≤ ℵ₀ := le_of_lt (Set.Finite.lt_aleph0 (Set.finite_singleton x))
      exact this.trans hinf
  obtain ⟨E, e, hE, he, hcardE, hcovE⟩ :=
    exists_strong_hull_exact_card K D.lam0 hls0 hinf M hM hMcard pictured hpic
  have himgE : ∀ a, ∃ b, e b = (g.comp iA) a := fun a =>
    hcovE (g (iA a)) (Or.inl ⟨iA a, ⟨a, rfl⟩, rfl⟩)
  let k := factorEmbedding (L := K.τ) (g.comp iA) e himgE
  have hkcomp : e.comp k = g.comp iA := factorEmbedding_comp (L := K.τ) (g.comp iA) e himgE
  have hgiA : K.Strong (g.comp iA) := K.strong_trans iA g hiA hg
  have hk : K.Strong k := K.coherence k (g.comp iA) e hgiA he hkcomp
  let fE := k.comp fD
  have hfE : K.Strong fE := K.strong_trans fD k hfD hk
  have hface : e.comp fE = incl := by
    ext a
    change (e.comp k) (fD a) = incl a
    rw [hkcomp]
    have h1 : iA (fD a) = fA a := congrFun (congrArg DFunLike.coe hfDcomp) a
    have h2 : g (fA a) = incl a := congrFun (congrArg DFunLike.coe hcomp) a
    change g (iA (fD a)) = incl a
    rw [h1, h2]
  have hxE : ∃ b, e b = x := hcovE x (Or.inr rfl)
  obtain ⟨b, hb⟩ := hxE
  have hGP : g '' Fset ⊆ {z | InPointSet D M incl z} := by
    intro z hz
    obtain ⟨a, ⟨zt, rfl⟩, rfl⟩ := hz
    obtain ⟨N0, f0, g0, b0, hN0, hf0, hg0, hcard0, hcomp0, hb0, hr0⟩ := hpreP zt
    refine ⟨N0, f0, g.comp g0, b0, hN0, hf0, K.strong_trans g0 g hg0 hg, hcard0, ?_, ?_, hr0⟩
    · rw [show (g.comp g0).comp f0 = g.comp (g0.comp f0) from rfl, hcomp0, hcomp]
    · simp [hb0, hpreG]
  have hGfin : (g '' Fset).Finite := hFfin.image g
  have hxclG : x ∈ pointClosure D M incl (g '' Fset) := by
    have hxH : x ∈ pointClosure D M incl H := by
      simpa [pointClosure] using And.intro hxpair.1 ⟨H, Set.Subset.rfl, hHfin, hInf⟩
    exact closure_mono_rel_closed D M incl hHimg hxH
  have hFor : Forces D M incl (g '' Fset) x :=
    (closure_iff_forces_rel_closed K D hD M incl hM hstrong hcard hls0 (g '' Fset) hGfin hGP x hxpair.1).mp hxclG
  have hFin : Fset ⊆ Set.range iA := fun a ha => hcovA a (Or.inr ha)
  have hhit : ∀ a ∈ g '' Fset, ∀ c, e c = a → ∃ d, k d = c := by
    intro a ha c hc
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨d0, hd0⟩ := hFin hp
    have heq : e (k d0) = e c := by
      rw [hc]
      have hk0 : e (k d0) = g (iA d0) := congrFun (congrArg DFunLike.coe hkcomp) d0
      simpa [hd0] using hk0
    exact ⟨d0, e.injective heq⟩
  have hcovG : ∀ a ∈ g '' Fset, ∃ c, e c = a := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨d0, hd0⟩ := hFin hp
    refine ⟨k d0, ?_⟩
    simpa [hd0] using congrFun (congrArg DFunLike.coe hkcomp) d0
  have hface2 : (Language.Embedding.refl K.τ E.carrier).comp fE = k.comp fD := by
    ext a
    simp [fE]
  obtain ⟨d, hd⟩ := hFor E e fE b hE he hfE hcardE hface hb hcovG E
    (Language.Embedding.refl K.τ E.carrier) D0 fD k hE hD0 (K.strong_refl _ hE) hk
    hcardE hcardD0 hface2 hhit
  have hrealE : D.realizes E fE (k d) := by
    have hiff := hD.map_strong E M fE e [k d] hE hM hfE he
    have hright : D.productCopies M (e.comp fE) [e (k d)] := by
      have hxreal := realizes_of_point D hD M incl hM hxpair.1
      have hb' : e (k d) = x := by rw [hd]; exact hb
      simpa [hface, hb', D.singleton] using hxreal
    have hleft : D.productCopies E fE [k d] := hiff.mpr hright
    simpa [D.singleton] using hleft
  have hrealD : D.realizes D0 fD d := by
    have hiff := hD.map_strong D0 E fD k [d] hD0 hE hfD hk
    have hright : D.productCopies E (k.comp fD) [k d] := by
      simpa [D.singleton] using hrealE
    have hleft : D.productCopies D0 fD [d] := hiff.mpr hright
    simpa [D.singleton] using hleft
  refine ⟨iA d, ?_, ?_⟩
  · exact ⟨D0, fD, iA, d, hD0, hfD, hiA, hcardD0, hfDcomp, rfl, hrealD⟩
  · have hgx : g (iA d) = e (k d) := by
      rw [show g (iA d) = (g.comp iA) d from rfl, show e (k d) = (e.comp k) d from rfl]
      exact (congrFun (congrArg DFunLike.coe hkcomp) d).symm
    rw [hgx, hd]
    simpa using hb

end
end AEC
end

/-! ### From infra_10_5_exch_finite -/
section
/-!
Exchange for a finite set of points: if `x` lies in the closure of `F ∪ {y}` but not of `F`,
then `y` lies in the closure of `F ∪ {x}`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

private theorem closure_mono_exch_finite {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    {A B : Set M.carrier} (hAB : A ⊆ B) :
    pointClosure D M incl A ⊆ pointClosure D M incl B := by
  intro z hz
  have hz' : InPointSet D M incl z ∧ InClosure (pointIndep D M incl) A z := by
    simpa [pointClosure] using hz
  simpa [pointClosure] using And.intro hz'.1 (InClosure.mono hAB hz'.2)

private theorem in_closure_of_finite {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    {A : Set M.carrier} {z : M.carrier} (hz : InPointSet D M incl z)
    {H : Set M.carrier} (hH : H ⊆ A) (hfin : H.Finite)
    (hInf : InFiniteClosure (pointIndep D M incl) H z) :
    z ∈ pointClosure D M incl A := by
  simpa [pointClosure] using And.intro hz ⟨H, hH, hfin, hInf⟩

private theorem closure_iff_forces_exch_finite (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    ∀ G : Set M.carrier, G.Finite → G ⊆ {z | InPointSet D M incl z} →
      ∀ z, InPointSet D M incl z →
        (z ∈ pointClosure D M incl G ↔ Forces D M incl G z) := by
  simpa using infra_10_5_forces K D hD M incl hM hstrong hcard hls0

theorem infra_10_5_exch_finite (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0)
    (F : Set M.carrier) (hFin : F.Finite) (hFP : F ⊆ {z | InPointSet D M incl z})
    (x y : M.carrier) (hx : InPointSet D M incl x) (hy : InPointSet D M incl y)
    (hyF : y ∉ F) (hxcl : x ∈ pointClosure D M incl (insert y F))
    (hnot : x ∉ pointClosure D M incl F) :
    y ∈ pointClosure D M incl (insert x F) := by
  by_cases hxy : x = y
  · subst hxy
    have hins : insert x F ⊆ {z | InPointSet D M incl z} := by
      intro z hz
      simp only [Set.mem_insert_iff] at hz
      rcases hz with rfl | hz
      · exact hx
      · exact hFP hz
    exact infra_10_5_pregeom_ext K D hD M incl hM hstrong hcard (insert x F) hins
      (Set.mem_insert x F)
  have hxF : x ∉ F := fun h =>
    hnot (infra_10_5_pregeom_ext K D hD M incl hM hstrong hcard F hFP h)
  have hyCl : y ∉ pointClosure D M incl F := by
    intro hycl
    have hsub : insert y F ⊆ pointClosure D M incl F := by
      intro z hz
      simp only [Set.mem_insert_iff] at hz
      rcases hz with rfl | hz
      · exact hycl
      · exact infra_10_5_pregeom_ext K D hD M incl hM hstrong hcard F hFP hz
    exact hnot ((infra_10_5_pregeom_idem K D hD M incl hM hstrong hcard hls0 F hFP)
      (closure_mono_exch_finite D M incl hsub hxcl))
  obtain ⟨S, hmax⟩ := exists_maximal_independent D M incl F hFin
  have hySmem : y ∉ S := fun h => hyF (hmax.1 h)
  have hxSmem : x ∉ S := fun h => hxF (hmax.1 h)
  have hSx : pointIndep D M incl (insert x S) := by
    by_contra hnd
    exact hnot (in_closure_of_finite D M incl hx subset_rfl hFin
      ⟨S, hmax, fun hext => hnd hext.2⟩)
  have hSy : pointIndep D M incl (insert y S) := by
    by_contra hnd
    exact hyCl (in_closure_of_finite D M incl hy subset_rfl hFin
      ⟨S, hmax, fun hext => hnd hext.2⟩)
  have hmaxx : MaximallyIndependent (pointIndep D M incl) (insert x F) (insert x S) := by
    refine ⟨Set.insert_subset_insert hmax.1, hSx, ?_⟩
    intro z hz hext
    simp only [Set.mem_insert_iff] at hz
    rcases hz with hzx | hzF
    · apply hext.1
      simpa [hzx] using (Set.mem_insert z S)
    · have hzS : z ∉ S := fun h => hext.1 (Set.mem_insert_of_mem x h)
      exact hmax.2.2 z hzF ⟨hzS,
        infra_10_5_indep_subset K D hD M incl hM hstrong hcard hls0
          (Set.insert_subset_insert (Set.subset_insert x S)) hext.2⟩
  have hmaxy : MaximallyIndependent (pointIndep D M incl) (insert y F) (insert y S) := by
    refine ⟨Set.insert_subset_insert hmax.1, hSy, ?_⟩
    intro z hz hext
    simp only [Set.mem_insert_iff] at hz
    rcases hz with hzy | hzF
    · apply hext.1
      simpa [hzy] using (Set.mem_insert z S)
    · have hzS : z ∉ S := fun h => hext.1 (Set.mem_insert_of_mem y h)
      exact hmax.2.2 z hzF ⟨hzS,
        infra_10_5_indep_subset K D hD M incl hM hstrong hcard hls0
          (Set.insert_subset_insert (Set.subset_insert y S)) hext.2⟩
  have hinsP : insert y F ⊆ {z | InPointSet D M incl z} := by
    intro z hz
    simp only [Set.mem_insert_iff] at hz
    rcases hz with rfl | hz
    · exact hy
    · exact hFP hz
  have hFor : Forces D M incl (insert y F) x :=
    (closure_iff_forces_exch_finite K D hD M incl hM hstrong hcard hls0 (insert y F) (hFin.insert y) hinsP x hx).mp
      hxcl
  have hxIns : x ∉ insert y F := by
    intro hxmem
    simp only [Set.mem_insert_iff] at hxmem
    rcases hxmem with rfl | hxF'
    · exact hxy rfl
    · exact hxF hxF'
  have hSne : insert y S ≠ ∅ := by
    intro h
    have : y ∈ (∅ : Set M.carrier) := by simpa [h] using (Set.mem_insert y S)
    simp at this
  have hnotx : ¬ IndependentlyExtends (pointIndep D M incl) x (insert y S) :=
    infra_10_5_maximal_extend K D hD M incl hM hstrong hcard hls0 (insert y F) (hFin.insert y) hinsP
      x hx hFor (insert y S) hmaxy hxIns hSne
  have hdep : ¬ pointIndep D M incl (insert x (insert y S)) := by
    intro hI
    apply hnotx
    refine ⟨?_, hI⟩
    intro hxmem
    simp only [Set.mem_insert_iff] at hxmem
    rcases hxmem with rfl | hxS
    · exact hxy rfl
    · exact hxSmem hxS
  have hnoty : ¬ IndependentlyExtends (pointIndep D M incl) y (insert x S) := by
    intro hext
    apply hdep
    have hset : insert y (insert x S) = insert x (insert y S) := by
      ext w
      simp only [Set.mem_insert_iff]
      tauto
    simpa [hset] using hext.2
  exact in_closure_of_finite D M incl hy (Set.insert_subset_insert (Set.Subset.refl F))
    (hFin.insert x) ⟨insert x S, hmaxx, hnoty⟩

end
end AEC
end

/-! ### From infra_10_5_pregeom -/
section
/-!
On P(M), for every M₀ ≤_K M of size at least λ₀, the preceding finite independence is the independence relation of a finitary pregeometry.

Monotonicity is proved here. Extensivity, idempotence, and exchange are separate tips.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_5_pregeom_mono (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M) :
    ∀ F G : Set M.carrier, F ⊆ G → pointClosure D M incl F ⊆ pointClosure D M incl G := by
  intro F G hFG x hx
  have hx' : InPointSet D M incl x ∧ InClosure (pointIndep D M incl) F x := by
    simpa [pointClosure] using hx
  have hcl : InClosure (pointIndep D M incl) G x := InClosure.mono hFG hx'.2
  simpa [pointClosure] using And.intro hx'.1 hcl


end
end AEC
end
