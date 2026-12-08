module

public import AEC.Section10.Results

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes, transport along an isomorphism
- source: aec.tex:4486
- step: Types in the pointed scheme over a whole pointed base are the underlying K-types
- excerpt: Types in the pointed scheme over a whole pointed base are the underlying K-types
- reading: independence of a finite list of points is invariant under a τ-isomorphism carrying
  the copy of `M₀` along (used to move `X_∅` onto an object of the pointed scheme).
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_10_zk_transport (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (M M' : Model K.τ) (hM : K.Mem M) (e : M.carrier ≃[K.τ] M'.carrier)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
    (he : e.toEmbedding.comp incl = incl') (F : List M.carrier) :
    FiniteIndependent D M incl F → FiniteIndependent D M' incl' (F.map e) := by
  intro hF
  have hes : K.Strong e.toEmbedding := strong_of_equiv K e hM
  have hM' : K.Mem M' := K.strong_mem_cod _ hes
  have hes' : K.Strong e.symm.toEmbedding := strong_of_equiv K e.symm hM'
  refine ⟨hF.nodup.map e.injective, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨N, f, g, b, hN, hf, hg, hc, hgf, hgb, hr⟩ := hF.inP x hx
    refine ⟨N, f, e.toEmbedding.comp g, b, hN, hf, K.strong_trans _ _ hg hes, hc, ?_, ?_, hr⟩
    · rw [← he, ← hgf]; rfl
    · show e (g b) = e x
      rw [hgb]
  · intro N f g ys hN hf hg hc hgf hys
    refine hF.product N f (e.symm.toEmbedding.comp g) ys hN hf (K.strong_trans _ _ hg hes') hc ?_ ?_
    · ext a
      have := congrArg (fun h => h a) hgf
      simp only [Language.Embedding.comp_apply] at this ⊢
      rw [this, ← he]
      simp
    · have hm : ∀ l : List N.carrier, l.map (e.symm.toEmbedding.comp g) = (l.map g).map e.symm :=
        fun l => by
          induction l with
          | nil => rfl
          | cons a l ih => exact congrArg _ ih
      rw [hm, hys, List.map_map, show (⇑e.symm ∘ ⇑e) = id from funext e.symm_apply_apply,
        List.map_id]

end
end AEC
