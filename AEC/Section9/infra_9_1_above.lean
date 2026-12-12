module

public import AEC.Section9.ResultsSupport
public import AEC.Section9.ProjectionProducts
public import AEC.Section9.ProjectionSurjectivity

/-!
- result: Proposition 9.1 (Type correspondence under projection)
- source: AEC/Section9/text.md:14-18
- step: At sufficiently closed levels, restriction induces a bijection on types of bounded tuples in any fixed list of retained sorts, given by
- excerpt: At sufficiently closed levels, restriction induces a bijection on types of bounded tuples in any fixed list of retained sorts, given by $ tp_{C} $ (v/X) $\mapsto$$ tp_{D} $ (v/P X). The parameters on the left are all of X, including its forgotten components. The bijection commutes with restriction and isomorphisms, and with free lifting along arrows, including mixed arrows when the tuple arities and the required testing bounds lie below the smaller level. It also takes witnessed free products to their projected witnessed free products.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_9_1_above {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S S' : SystemShape.{u}}
    (C : WorkingScheme K S) (D : WorkingScheme K S')
    (hC : IsWorkingPackage C) (hD : IsWorkingPackage D)
    (P : SchemeProjection C D) (hP : P.Comparison)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass C.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧ ∃ hT : Tail C.eligible T,
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (p q : P.RetainedOver (Tail.mem hT hμ) X) (e : p.idx ≃ q.idx), #q.idx < μ →
        SameGaloisType p.toProj q.toProj e (Equiv.refl _) →
          SameGaloisType p.toFull q.toFull e (Equiv.refl _)) ∧
      (∀ μ (hμ : μ ∈ T) (X : C.Object μ (Tail.mem hT hμ))
        (q : TupleOver K S' D (P.levels (Tail.mem hT hμ)) (P.obj X)), #q.idx < μ →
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
  have reflect : ∃ U, EligibleSubclass T5 U ∧ ∀ μ ∈ U, P.ReflectsTypesAt μ := by
    /- `SchemeProjection.sameLevel_of_binaryBranches` in `ProjectionOrbit.lean`
       proves the counting contradiction, including choice of χ and
       testing against forgotten parameters. Its outstanding input is a branch family with
       the assigned full marginals and equal *whole* projected diagrams at limit lengths.
       A candidate common chain uses one fresh `RetFiber μ` after each stage. The
       `infra_67s_strip_embed` factorization embeds either 6.10 lift over that stage in the
       same successor strip. At limits every term has finite support. Compare the projected
       witnessing chains using `infra_713s_wu_good`: the public `infra_713s_witness_unique`
       asks for finite entries, whereas that recursion only needs the total cardinal bound.

       Both hosts in `ReflectsTypesAt` can be off level. `infra_79s_id_testing` handles only
       one such host. Cutting both down identifies the small representatives, but does not
       give a common object receiving the original hosts. `infra_79s_trans_at` needs the
       middle host to bound both ends. This last transport must not be inferred simply from
       same-level injectivity or from surjectivity. -/
    sorry
  obtain ⟨U, hU, inj⟩ := reflect
  obtain ⟨V, hV, onto⟩ := P.surjectiveOnTypes hC hD T5 hT5
  obtain ⟨W, hW, free, prod⟩ := P.compatOnTypes hC hD hP T5 hT5
  have hT := hU.inter (hV.inter hW)
  have ht : Tail C.eligible (U ∩ (V ∩ W)) := ⟨fun _ h => hT5.1 (hT.1 h), hT.2.1⟩
  refine ⟨_, hT, ht, fun μ m => inj μ m.1 _, ?_, ?_, ?_⟩
  · intro μ m X q hq
    obtain ⟨p, e, -, h⟩ := onto μ m.2.1 _ X q hq
    exact ⟨p, e, h⟩
  · intro μ m ν n hle X Y f hf p q e hp hq hi
    exact free μ ν m.2.2 n.2.2 _ _ hle X Y f hf p q e hp hq hi (inj ν n.1)
  · intro μ m X p q j e hp hq hj hi hqidx
    obtain ⟨fw, rev⟩ := prod μ m.2.2 _ X p q j e hp hq hj hi hqidx
    exact ⟨fw, rev (inj μ m.1)⟩

end
end AEC
