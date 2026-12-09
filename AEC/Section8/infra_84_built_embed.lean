module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.infra_84_embed_general
public import AEC.Section8.infra_84_cor67_general
public import AEC.Section5.EligibleSubclass
public import AEC.Section6.infra_67s_strip_embed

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
theorem infra_84_built_embed {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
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

end
end AEC
