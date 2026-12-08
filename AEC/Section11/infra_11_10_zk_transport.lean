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
  sorry

end
end AEC
