module

public import AEC.Section10.ResultsSupport
public import AEC.Section2.DirectedLimit

/-!
# Hole tip `infra_10_9_iso_preserves_points`

An isomorphism of pointed models over the copy of `M₀` preserves the cardinality of `P`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_10_9_iso_preserves_points (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (pN pM : PointedModel K D)
    (e : pN.M.carrier ≃[K.τ] pM.M.carrier)
    (hS : K.Strong e.toEmbedding) (hcopy : e.toEmbedding.comp pN.copy = pM.copy) :
    #{x | InPointSet D pN.M pN.copy x} = #{x | InPointSet D pM.M pM.copy x} := by
  have hSsymm : K.Strong e.symm.toEmbedding :=
    strong_of_equiv K e.symm (K.strong_mem_cod pM.copy pM.copy_strong)
  have hcopySymm : e.symm.toEmbedding.comp pM.copy = pN.copy := by
    ext a
    simp only [Language.Embedding.comp_apply]
    have h := congrFun (congrArg DFunLike.coe hcopy) a
    rw [← h]
    exact e.symm_apply_apply (pN.copy a)
  let toM : {x // InPointSet D pN.M pN.copy x} → {y // InPointSet D pM.M pM.copy y} :=
    fun x => ⟨e x.1, by
      obtain ⟨S, f0, g, b, hmem, hf0, hg, hcard, hcomp, hb, hreal⟩ := x.2
      refine ⟨S, f0, e.toEmbedding.comp g, b, hmem, hf0,
        K.strong_trans g e.toEmbedding hg hS, hcard, ?_, ?_, hreal⟩
      · rw [Language.Embedding.comp_assoc, hcomp, hcopy]
      · rw [Language.Embedding.comp_apply, hb]
        simp [Language.Equiv.coe_toEmbedding]⟩
  let toN : {y // InPointSet D pM.M pM.copy y} → {x // InPointSet D pN.M pN.copy x} :=
    fun y => ⟨e.symm y.1, by
      obtain ⟨S, f0, g, b, hmem, hf0, hg, hcard, hcomp, hb, hreal⟩ := y.2
      refine ⟨S, f0, e.symm.toEmbedding.comp g, b, hmem, hf0,
        K.strong_trans g e.symm.toEmbedding hg hSsymm, hcard, ?_, ?_, hreal⟩
      · rw [Language.Embedding.comp_assoc, hcomp, hcopySymm]
      · rw [Language.Embedding.comp_apply, hb]
        simp [Language.Equiv.coe_toEmbedding]⟩
  apply Cardinal.mk_congr
  exact
    { toFun := toM
      invFun := toN
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }

end
end AEC
