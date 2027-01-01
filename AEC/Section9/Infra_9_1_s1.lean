module

public import AEC.Section9.ResultsSupport
public import AEC.Section9.ProjectionProducts
public import AEC.Section9.ProjectionSurjectivity
public import AEC.Section9.ProjectionOffLevel
public import AEC.Section9.ProjectionBranches
public import AEC.Section9.infra_9_1_forward

@[expose] public section
/-! ### From infra_9_1_above -/
section
/-!
- result: Proposition 9.1 (Type correspondence under projection)
- source: source/openai-tex/build/sections/09-marked-boundaries.tex:42-53
- step: At sufficiently closed levels, restriction induces a bijection on types of bounded tuples in any fixed list of retained sorts, given by
- excerpt: At sufficiently closed levels, restriction induces a bijection on types of bounded tuples in any fixed list of retained sorts, given by $ tp_{C} $ (v/X) $\mapsto$$ tp_{D} $ (v/P X). The parameters on the left are all of X, including its forgotten components. The bijection commutes with restriction and isomorphisms, and with free lifting along arrows, including mixed arrows when the tuple arities and the required testing bounds lie below the smaller level. It also takes witnessed free products to their projected witnessed free products.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_9_1_remaining -/
section
/-!
# Hole tip `infra_9_1_remaining`

Proposition 9.1 on the tail of eligible levels above its threshold. The forward half of clause (1)
is `infra_9_1_forward` (every level); the rest is the open hole `infra_9_1_above`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_1_remaining {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K] {S S' : SystemShape.{u}}
    (C : WorkingScheme K S) (D : WorkingScheme K S')
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D)
    (P : SchemeProjection C D) (hP : P.Comparison)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧ ∃ hT : Tail C.eligible T,
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx), p.ν = μ → #q.idx < μ →
        (SameGaloisType p.toFull q.toFull e (Equiv.refl _) ↔
          SameGaloisType p.toProj q.toProj e (Equiv.refl _))) ∧
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (q : GaloisTypeRep K S' D (P.levels (Tail.mem hT hμ)) (P.obj X)), #q.idx < μ →
        ∃ (p : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx),
          SameGaloisType p.toProj q e (Equiv.refl _)) ∧
      (∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T)
        (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
        (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
        (hf : C.permitted (X := X) (Y := Y) f)
        (p : P.RetainedOver (Tail.mem hT hμ) X) (q : P.RetainedOver (Tail.mem hT hν) Y)
        (e : p.idx ≃ q.idx), p.ν = μ → #q.idx < μ →
        (SameGaloisType p.toFull (q.toFull.restrict f hf) e (Equiv.refl _) ↔
          SameGaloisType p.toProj
            (GaloisTypeRep.restrict (P.arr X Y f hf) (P.arr_permitted X Y f hf) q.toProj)
            e (Equiv.refl _))) ∧
      (∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T), μ ≤ ν →
        ∀ (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
          (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
          (hf : C.permitted (X := X) (Y := Y) f)
          (p : P.RetainedOver (Tail.mem hT hμ) X) (q : P.RetainedOver (Tail.mem hT hν) Y)
          (e : p.idx ≃ q.idx), p.ν = μ → q.ν = ν → #p.idx < μ →
          (General.IsTiedFreeMixed f p.toFull q.toFull e ↔
            General.IsTiedFreeMixed (P.arr X Y f hf) p.toProj q.toProj e)) ∧
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q joint : P.RetainedOver (Tail.mem hT hμ) X)
        (e : p.idx ⊕ q.idx ≃ joint.idx), p.ν = μ → q.ν = μ → joint.ν = μ →
        #p.idx < μ → #q.idx < μ →
        (General.IsProductTied p.toFull q.toFull joint.toFull e ↔
          General.IsProductTied p.toProj q.toProj joint.toProj e)) := by
  have infra_9_1_above {K : AbstractElementaryClass.{u}} [CategoricalInUnboundedlyMany K] {S S' : SystemShape.{u}}
      (C : WorkingScheme K S) (D : WorkingScheme K S')
      (hC : IsWorkingPackage C) (hD : IsWorkingPackage D)
      (P : SchemeProjection C D) (hP : P.Comparison)
      (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5) :
      ∃ T, EligibleSubclass T5 T ∧ ∃ hT : Tail C.eligible T,
        (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
          (p q : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx), p.ν = μ → #q.idx < μ →
          SameGaloisType p.toProj q.toProj e (Equiv.refl _) →
            SameGaloisType p.toFull q.toFull e (Equiv.refl _)) ∧
        (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
          (q : GaloisTypeRep K S' D (P.levels (Tail.mem hT hμ)) (P.obj X)), #q.idx < μ →
          ∃ (p : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx),
            SameGaloisType p.toProj q e (Equiv.refl _)) ∧
        (∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T), μ ≤ ν →
          ∀ (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
            (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
            (hf : C.permitted (X := X) (Y := Y) f)
            (p : P.RetainedOver (Tail.mem hT hμ) X) (q : P.RetainedOver (Tail.mem hT hν) Y)
            (e : p.idx ≃ q.idx), p.ν = μ → q.ν = ν → #p.idx < μ →
            (General.IsTiedFreeMixed f p.toFull q.toFull e ↔
              General.IsTiedFreeMixed (P.arr X Y f hf) p.toProj q.toProj e)) ∧
        (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
          (p q joint : P.RetainedOver (Tail.mem hT hμ) X)
          (e : p.idx ⊕ q.idx ≃ joint.idx), p.ν = μ → q.ν = μ → joint.ν = μ →
          #p.idx < μ → #q.idx < μ →
          (General.IsProductTied p.toFull q.toFull joint.toFull e ↔
            General.IsProductTied p.toProj q.toProj joint.toProj e)) := by
    /- Same-level injectivity (`reflects_sameLevel`): the orbit-counting contradiction of
       `sameLevel_of_binaryBranches`, with binary branches given by continuous chains of 6.10 free
       lifts of the prescribed full types inside a larger ambient object; their projections are
       `D`-witnessing chains with equal marginals, hence equal whole types by bounded Lemma 7.12
       uniqueness. An off-level `q` is reduced to this case by `reflects_offLevel`. -/
    obtain ⟨U, hU, inj⟩ := P.reflects_sameLevel hC hD hP T5 hT5
    obtain ⟨O, hO, off⟩ := P.reflects_offLevel hC hD hP T5 hT5
    obtain ⟨V, hV, onto⟩ := P.surjectiveOnTypes hC hD T5 hT5
    obtain ⟨W, hW, free, prod⟩ := P.compatOnTypes hC hD hP T5 hT5
    have hT := (hU.inter hO).inter (hV.inter hW)
    have ht : Tail C.eligible ((U ∩ O) ∩ (V ∩ W)) := ⟨fun _ h => hT5.1 (hT.1 h), hT.2.1⟩
    refine ⟨_, hT, ht, fun μ m => off μ m.1.2 (inj μ m.1.1) _, ?_, ?_, ?_⟩
    · intro μ m X q hq
      obtain ⟨p, e, -, h⟩ := onto μ m.2.1 _ X q hq
      exact ⟨p, e, h⟩
    · intro μ m ν n hle X Y f hf p q e hp hq hi
      exact free μ ν m.2.2 n.2.2 _ _ hle X Y f hf p q e hp hq hi (inj ν n.1.1)
    · intro μ m X p q j e hp hq hj hi hqidx
      obtain ⟨fw, rev⟩ := prod μ m.2.2 _ X p q j e hp hq hj hi hqidx
      exact ⟨fw, rev (inj μ m.1.1)⟩
  obtain ⟨T, hE, hT, h1, h2, h3, h4⟩ :=
    infra_9_1_above C D hC hD P hP T5 hT5
  have hType :
      ∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx), p.ν = μ → #q.idx < μ →
        (SameGaloisType p.toFull q.toFull e (Equiv.refl _) ↔
          SameGaloisType p.toProj q.toProj e (Equiv.refl _)) :=
    fun μ hμ X p q e hp hq =>
      ⟨infra_9_1_forward P hP X p q e, h1 μ hμ X p q e hp hq⟩
  have hRestriction :
      ∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T)
        (X : C.Object μ (Tail.mem hT hμ)) (Y : C.Object ν (Tail.mem hT hν))
        (f : SystemArrow K S (C.asSystem _ X) (C.asSystem _ Y))
        (hf : C.permitted (X := X) (Y := Y) f)
        (p : P.RetainedOver (Tail.mem hT hμ) X) (q : P.RetainedOver (Tail.mem hT hν) Y)
        (e : p.idx ≃ q.idx), p.ν = μ → #q.idx < μ →
        (SameGaloisType p.toFull (q.toFull.restrict f hf) e (Equiv.refl _) ↔
          SameGaloisType p.toProj
            (GaloisTypeRep.restrict (P.arr X Y f hf) (P.arr_permitted X Y f hf) q.toProj)
            e (Equiv.refl _)) := by
    intro μ hμ ν hν X Y f hf p q e hp hq
    have hType' :=
      hType μ hμ X p (SchemeProjection.RetainedOver.restrict P f hf q) e hp hq
    have hFull := P.sameGaloisType_toFull_restrict
      (f := f) (hf := hf) (q := q) (t := p.toFull) (idx := q.idx) e (Equiv.refl q.idx)
    have hProj := P.sameGaloisType_toProj_restrict
      (f := f) (hf := hf) (q := q) (t := p.toProj) (idx := q.idx) e (Equiv.refl q.idx)
    exact hFull.symm.trans (hType'.trans hProj)
  exact ⟨T, hE, hT, hType, h2, hRestriction, h3, h4⟩

end
end AEC
end
