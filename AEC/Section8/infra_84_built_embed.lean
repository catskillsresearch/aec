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
