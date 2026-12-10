module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.infra_84_embed_general
public import AEC.Section8.infra_84_cor67_general
public import AEC.Section5.EligibleSubclass
public import AEC.Section6.infra_67s_strip_embed
public import AEC.Section8.infra_84_strip_iso

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3407
- step: Embed V into A_{H'} over A, and A_{H'} into C over V.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Transport a universal-strip square across presentation isomorphisms without losing its
commutation with the chosen template arrow. -/
theorem infra84_embed_triangle_transport {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {N N' M A A' V : SystemObject K S}
    (p : SystemArrow K S N M) (hp : ∀ v, Function.Surjective (p.onVertex v))
    (q : SystemArrow K S M A) (step : SystemArrow K S A A')
    (k₀ : SystemArrow K S N A) (k₁ : SystemArrow K S N' A')
    (u : SystemArrow K S N N')
    (hpk₀ : SystemArrow.comp p q = k₀)
    (hstep : SystemArrow.comp k₀ step = SystemArrow.comp u k₁)
    (iAV : SystemArrow K S M V) (g : SystemArrow K S V N')
    (hstrip : SystemArrow.comp (SystemArrow.comp p iAV) g = u) :
    SystemArrow.comp iAV (SystemArrow.comp g k₁) =
      SystemArrow.comp q step := by
  have hcancel : SystemArrow.comp p (SystemArrow.comp iAV (SystemArrow.comp g k₁)) =
      SystemArrow.comp p (SystemArrow.comp q step) := by
    apply SystemArrow.ext
    intro v
    ext x
    have hstripV := congrArg (fun a => a.onVertex v x) hstrip
    have hstepV := congrArg (fun a => a.onVertex v x) hstep
    have hpk₀V := congrArg (fun a => a.onVertex v x) hpk₀
    change k₁.onVertex v (g.onVertex v (iAV.onVertex v (p.onVertex v x))) =
      step.onVertex v (q.onVertex v (p.onVertex v x))
    have hstripV' : g.onVertex v (iAV.onVertex v (p.onVertex v x)) =
        u.onVertex v x := by
      simpa [SystemArrow.comp, Language.Embedding.comp_apply] using hstripV
    have hstepV' : step.onVertex v (k₀.onVertex v x) =
        k₁.onVertex v (u.onVertex v x) := by
      simpa [SystemArrow.comp, Language.Embedding.comp_apply] using hstepV
    have hpk₀V' : q.onVertex v (p.onVertex v x) = k₀.onVertex v x := by
      simpa [SystemArrow.comp, Language.Embedding.comp_apply] using hpk₀V
    calc
      _ = k₁.onVertex v (u.onVertex v x) := congrArg (k₁.onVertex v) hstripV'
      _ = step.onVertex v (k₀.onVertex v x) := hstepV'.symm
      _ = step.onVertex v (q.onVertex v (p.onVertex v x)) :=
        congrArg (step.onVertex v) hpk₀V'.symm
  apply SystemArrow.ext
  intro v
  ext x
  obtain ⟨y, hy⟩ := hp v x
  have hx := congrArg (fun a => a.onVertex v y) hcancel
  simpa [SystemArrow.comp, Language.Embedding.comp_apply, hy] using hx

/-- Apply Proposition 6.15 to a presentation isomorphic to the chosen base, then transport its
embedding along a target presentation map that commutes with the chosen template step. -/
theorem infra84_built_embed_aligned {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackageCore W)
    {R : Set Cardinal.{u}} (TT : Infra72TestingTail W R)
    {ν : Cardinal.{u}} (hνT : ν ∈ TT.T)
    (hν : ν ∈ W.eligible) (J : Type u) [LinearOrder J] [Nonempty J] [WellFoundedLT J]
    (hJ : #J = ν) (hJp : #(stripAppend J (RetFiber ν)) = ν)
    (M V : W.Object ν hν)
    {νA νA' : Cardinal.{u}} {hA : νA ∈ W.eligible} {hA' : νA' ∈ W.eligible}
    (A : W.Object νA hA) (A' : W.Object νA' hA')
    (p : SystemArrow K S (W.asSystem hν (TT.N.pres hν J hJ)) (W.asSystem hν M))
    (hp : ∀ v, Function.Bijective (p.onVertex v))
    (hpPerm : W.permitted (X := TT.N.pres hν J hJ) (Y := M) p)
    (q : SystemArrow K S (W.asSystem hν M) (W.asSystem hA A))
    (step : SystemArrow K S (W.asSystem hA A) (W.asSystem hA' A'))
    (k₀ : SystemArrow K S (W.asSystem hν (TT.N.pres hν J hJ)) (W.asSystem hA A))
    (k₁ : SystemArrow K S
      (W.asSystem hν (TT.N.pres hν (stripAppend J (RetFiber ν)) hJp))
      (W.asSystem hA' A'))
    (hk₁ : W.permitted
      (X := TT.N.pres hν (stripAppend J (RetFiber ν)) hJp) (Y := A') k₁)
    (u : SystemArrow K S
      (W.asSystem hν (TT.N.pres hν J hJ))
      (W.asSystem hν (TT.N.pres hν (stripAppend J (RetFiber ν)) hJp)))
    (hu : W.permitted
      (X := TT.N.pres hν J hJ)
      (Y := TT.N.pres hν (stripAppend J (RetFiber ν)) hJp) u)
    (huN : ∀ v x, u.onVertex v ((TT.N.e hν J hJ v) x) =
      (TT.N.e hν (stripAppend J (RetFiber ν)) hJp v)
        ((W.template.onOrder (stripInl J (RetFiber ν))).onVertex v x))
    (hpk₀ : SystemArrow.comp p q = k₀)
    (hstep : SystemArrow.comp k₀ step = SystemArrow.comp u k₁)
    (iAV : SystemArrow K S (W.asSystem hν M) (W.asSystem hν V))
    (hiAV : W.permitted (X := M) (Y := V) iAV) :
    ∃ emb : SystemArrow K S (W.asSystem hν V) (W.asSystem hA' A'),
      W.permitted (X := V) (Y := A') emb ∧
      SystemArrow.comp iAV emb = SystemArrow.comp q step := by
  let f := SystemArrow.comp p iAV
  have hf : W.permitted (X := TT.N.pres hν J hJ) (Y := V) f :=
    W.comp p iAV hpPerm hiAV
  obtain ⟨g, hg, hgN⟩ := infra_67s_strip_embed_core hW TT hνT hν J hJ hJp V f hf
  have hstrip : SystemArrow.comp f g = u := by
    apply SystemArrow.ext
    intro v
    ext y
    obtain ⟨x, hx⟩ := (TT.N.e hν J hJ v).surjective y
    have h1 := hgN v x
    have h2 := huN v x
    rw [← hx]
    change g.onVertex v (f.onVertex v ((TT.N.e hν J hJ v) x)) =
      u.onVertex v ((TT.N.e hν J hJ v) x)
    rw [h1, h2]
  let emb := SystemArrow.comp g k₁
  have hemb : W.permitted (X := V) (Y := A') emb := W.comp g k₁ hg hk₁
  have htriangle := infra84_embed_triangle_transport p (fun v => (hp v).2)
    q step k₀ k₁ u hpk₀ hstep
    iAV g hstrip
  exact ⟨emb, hemb, htriangle⟩

/-- English (aec.tex 3407): "The presentation-invariant universal-strip result embeds V over A
into A_{H'}. Corollary 6.7 then embeds A_{H'} into C over this copy of V."
REPAIR OF STUB DECOMPOSITION (not of the paper): `A` is `G(J)` and `A_{H'}` is `G(J)` with the
universal strip. `f ≫ emb` is the presentation arrow of `J ↪o J ⊕ strip`, and `emb ≫ jAH` is
the given arrow `V → C`. -/
theorem infra_84_built_embed_pres {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ (TT : Infra72TestingTail W W.eligible) (T : Set Cardinal.{u}) (_hT : Tail W.eligible T),
      T ⊆ TT.T ∧
      ∀ {ν μ : Cardinal.{u}} (hνT : ν ∈ T) (hμT : μ ∈ T), ν < μ →
        ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible)
          (J : Type u) [LinearOrder J] [Nonempty J] [WellFoundedLT J] (hJ : #J = ν)
          (hJp : #(stripAppend J (RetFiber ν)) = ν)
          (V : W.Object ν hν)
          (f : SystemArrow K S (W.asSystem hν (TT.N.pres hν J hJ)) (W.asSystem hν V))
          (hf : W.permitted (X := TT.N.pres hν J hJ) (Y := V) f)
          (C : W.Object μ hμ)
          (jVC : SystemArrow K S (W.asSystem hν V) (W.asSystem hμ C))
          (hjVC : W.permitted (X := V) (Y := C) jVC),
          ∃ (emb : SystemArrow K S (W.asSystem hν V)
                (W.asSystem hν (TT.N.pres hν (stripAppend J (RetFiber ν)) hJp)))
            (aAH : SystemArrow K S (W.asSystem hν (TT.N.pres hν J hJ))
                (W.asSystem hν (TT.N.pres hν (stripAppend J (RetFiber ν)) hJp)))
            (jAH : SystemArrow K S
                (W.asSystem hν (TT.N.pres hν (stripAppend J (RetFiber ν)) hJp))
                (W.asSystem hμ C)),
            W.permitted (X := V) (Y := TT.N.pres hν (stripAppend J (RetFiber ν)) hJp) emb ∧
            W.permitted (X := TT.N.pres hν J hJ)
              (Y := TT.N.pres hν (stripAppend J (RetFiber ν)) hJp) aAH ∧
            W.permitted (X := TT.N.pres hν (stripAppend J (RetFiber ν)) hJp) (Y := C) jAH ∧
            SystemArrow.comp f emb = aAH ∧
            SystemArrow.comp emb jAH = jVC := by
  obtain ⟨TT, hem⟩ := infra_84_embed_general W hW W.eligible hElig
  obtain ⟨T67, hE67, h67⟩ := infra_84_cor67_general W hW TT.T TT.subclass
  refine ⟨TT, T67, ⟨fun μ hμ => TT.subclass.1 (hE67.1 hμ), hE67.2.1⟩, hE67.1, ?_⟩
  intro ν μ hνT hμT hνμ hν hμ J _ _ _ hJ hJp V f hf C jVC hjVC
  haveI : Fact (IsPadded J) := infra_67s_padded_of_wf J
  obtain ⟨emb, hemb, hemp⟩ := hem (hE67.1 hνT) hν J hJ hJp V f hf
  obtain ⟨aAH, haAH, haeq⟩ :=
    TT.N.arrow hν hν J (stripAppend J (RetFiber ν)) (stripInl J (RetFiber ν)) hJ hJp
  have hcomp : SystemArrow.comp f emb = aAH := by
    apply SystemArrow.ext
    intro v
    ext y
    obtain ⟨x, hx⟩ := (TT.N.e hν J hJ v).surjective y
    have h1 := hemp v x
    have h2 := haeq v x
    change ((emb.onVertex v).comp (f.onVertex v)) y = aAH.onVertex v y
    rw [← hx, Language.Embedding.comp_apply, h1, ← h2]
  obtain ⟨jAH, hjAH, htri⟩ := h67 ν μ hνT hμT hν hμ hνμ V
    (TT.N.pres hν (stripAppend J (RetFiber ν)) hJp) C emb jVC hemb hjVC
  exact ⟨emb, aAH, jAH, hemb, haAH, hjAH, hcomp, htri⟩

/-- English (aec.tex 3407): the universal-strip embedding lands in `A_{H'}`, and Corollary 6.7
sends `A_{H'}` into `C` over `V`.
REPAIR OF STUB DECOMPOSITION (not of the paper): `A_{H'}` is `(D.val (J ⊕ strip)).X`. The arrows
are `infra_84_built_embed_pres` post-composed with `infra_84_strip_iso`. -/
theorem infra_84_built_embed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (hElig : EligibleSubclass W.eligible W.eligible) (hord : IsOrdinaryScheme W)
    {P : StationaryPrescription K S W} (D : Lemma83Data W P) :
    ∃ (TT : Infra72TestingTail W W.eligible) (T : Set Cardinal.{u}) (_hT : Tail W.eligible T),
      T ⊆ TT.T ∧
      ∀ {ν μ : Cardinal.{u}} (hνT : ν ∈ T) (hμT : μ ∈ T), ν < μ →
        ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible)
          (J : Type u) [LinearOrder J] [Nonempty J] [WellFoundedLT J] (hJ : #J = ν)
          (hJp : #(stripAppend J (RetFiber ν)) = ν)
          (hJs : #(stripAppend J (RetFiber ν)) ∈ D.T)
          (hlev : (D.val (stripAppend J (RetFiber ν)) hJs).μ = ν)
          (V : W.Object ν hν)
          (f : SystemArrow K S (W.asSystem hν (TT.N.pres hν J hJ)) (W.asSystem hν V))
          (hf : W.permitted (X := TT.N.pres hν J hJ) (Y := V) f)
          (C : W.Object μ hμ)
          (jVC : SystemArrow K S (W.asSystem hν V) (W.asSystem hμ C))
          (hjVC : W.permitted (X := V) (Y := C) jVC),
          let AH := (D.val (stripAppend J (RetFiber ν)) hJs).X
          ∃ (emb : SystemArrow K S (W.asSystem hν V)
                (W.asSystem (D.val (stripAppend J (RetFiber ν)) hJs).hμ AH))
            (aAH : SystemArrow K S (W.asSystem hν (TT.N.pres hν J hJ))
                (W.asSystem (D.val (stripAppend J (RetFiber ν)) hJs).hμ AH))
            (jAH : SystemArrow K S
                (W.asSystem (D.val (stripAppend J (RetFiber ν)) hJs).hμ AH)
                (W.asSystem hμ C)),
            W.permitted (X := V) (Y := AH) emb ∧
            W.permitted (X := TT.N.pres hν J hJ) (Y := AH) aAH ∧
            W.permitted (X := AH) (Y := C) jAH ∧
            SystemArrow.comp f emb = aAH ∧
            SystemArrow.comp emb jAH = jVC := by
  obtain ⟨TT, hem⟩ := infra_84_embed_general W hW W.eligible hElig
  obtain ⟨T67, hE67, h67⟩ := infra_84_cor67_general W hW TT.T TT.subclass
  refine ⟨TT, T67, ⟨fun μ hμ => TT.subclass.1 (hE67.1 hμ), hE67.2.1⟩,
    hE67.1, ?_⟩
  intro ν μ hνT hμT hνμ hν hμ J _ _ _ hJ hJp hJs hlev V f hf C jVC hjVC
  have finish {ν μ : Cardinal.{u}} (hνT : ν ∈ T67) (hμT : μ ∈ T67)
      (hνμ : ν < μ) (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible)
      (J : Type u) [LinearOrder J] [WellFoundedLT J] [Nonempty J] (hJ : #J = ν)
      (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
      (hI : #I ∈ D.T) (hIν : #I = ν) (hlevI : (D.val I hI).μ = ν)
      (V : W.Object ν hν)
      (f : SystemArrow K S (W.asSystem hν (TT.N.pres hν J hJ)) (W.asSystem hν V))
      (hf : W.permitted (X := TT.N.pres hν J hJ) (Y := V) f)
      (C : W.Object μ hμ)
      (jVC : SystemArrow K S (W.asSystem hν V) (W.asSystem hμ C))
      (hjVC : W.permitted (X := V) (Y := C) jVC)
      (emb0 : SystemArrow K S (W.asSystem hν V)
        (W.asSystem hν (TT.N.pres hν I hIν)))
      (hemb0 : W.permitted (X := V) (Y := TT.N.pres hν I hIν) emb0) :
      ∃ (emb : SystemArrow K S (W.asSystem hν V)
            (W.asSystem (D.val I hI).hμ (D.val I hI).X))
        (aAH : SystemArrow K S (W.asSystem hν (TT.N.pres hν J hJ))
            (W.asSystem (D.val I hI).hμ (D.val I hI).X))
        (jAH : SystemArrow K S (W.asSystem (D.val I hI).hμ (D.val I hI).X)
            (W.asSystem hμ C)),
        W.permitted (X := V) (Y := D.val I hI |>.X) emb ∧
        W.permitted (X := TT.N.pres hν J hJ) (Y := D.val I hI |>.X) aAH ∧
        W.permitted (X := D.val I hI |>.X) (Y := C) jAH ∧
        SystemArrow.comp f emb = aAH ∧ SystemArrow.comp emb jAH = jVC := by
    cases hlevI
    let AH := (D.val I hI).X
    let AHpres := TT.N.pres hν I hIν
    have h0 : #PEmpty.{u + 1} < (D.val I hI).μ := by
      rw [Cardinal.mk_eq_zero]
      exact Cardinal.aleph0_pos.trans_le (W.eligible_infinite _ hν)
    obtain ⟨k, hkstruct, -⟩ :=
      (W.diagram_iso AHpres AH (fun i : PEmpty.{u + 1} => i.elim)
        (fun i => i.elim) h0).1 (W.diagram_empty AHpres AH)
    have hk : W.permitted (X := AHpres) (Y := AH) k :=
      W.structural_iso AHpres AH k hkstruct
    let emb := SystemArrow.comp emb0 k
    have hemb : W.permitted (X := V) (Y := AH) emb := W.comp emb0 k hemb0 hk
    let aAH := SystemArrow.comp f emb
    have haAH : W.permitted (X := TT.N.pres hν J hJ) (Y := AH) aAH :=
      W.comp f emb hf hemb
    obtain ⟨jAH, hjAH, htri⟩ :=
      h67 (D.val I hI).μ μ hνT hμT hν hμ hνμ V AH C emb jVC hemb hjVC
    exact ⟨emb, aAH, jAH, hemb, haAH, hjAH, rfl, htri⟩
  haveI : Fact (IsPadded J) := infra_67s_padded_of_wf J
  obtain ⟨emb0, hemb0, _⟩ := hem (hE67.1 hνT) hν J hJ hJp V f hf
  exact finish hνT hμT hνμ hν hμ J hJ (stripAppend J (RetFiber ν)) hJs hJp hlev
    V f hf C jVC hjVC emb0 hemb0

end
end AEC
