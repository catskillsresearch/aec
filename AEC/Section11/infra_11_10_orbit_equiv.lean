module

public import AEC.Section11.Claim1110

/-!
# Hole tip `infra_11_10_orbit_equiv`

Pointed automorphisms of one geometric system, fixing a parameter tuple, are closed under
inverses and composition. Reflexivity is `SameOrbit.refl`.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_10_orbit_equiv (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (U : GeometricSystem K n L)
    (PU : U.IsPointed D) {ι : Type u} (c : ParamTuple U ι) (len : ℕ)
    (label : Fin len → Finset (Fin n)) :
    (∀ a b, SameOrbit PU c len label a b → SameOrbit PU c len label b a) ∧
      (∀ a b m, SameOrbit PU c len label a b → SameOrbit PU c len label b m →
        SameOrbit PU c len label a m) := by
  constructor
  · intro a b h
    obtain ⟨g, hgP, hbij, hpiece, hfix, hmark⟩ := h
    refine ⟨g.symm hbij hpiece, GeometricArrow.symm_isPointed hgP hbij hpiece,
      GeometricArrow.symm_bijective hbij hpiece, GeometricArrow.symm_piece hbij hpiece, ?_, ?_⟩
    · intro i
      have h := GeometricArrow.apply_symm_apply g hbij hpiece (c.label i) (c.val i)
      rwa [hfix i] at h
    · intro i
      have h := GeometricArrow.apply_symm_apply g hbij hpiece (label i) (a.val i)
      rwa [hmark i] at h
  · intro a b m hab hbm
    obtain ⟨g, hgP, hgbij, hgpiece, hgfix, hgmark⟩ := hab
    obtain ⟨h, hhP, hhbij, hhpiece, hhfix, hhmark⟩ := hbm
    refine ⟨g.comp h, GeometricArrow.comp_isPointed hgP hhP,
      GeometricArrow.comp_bijective hgbij hhbij, GeometricArrow.comp_piece hgpiece hhpiece, ?_, ?_⟩
    · intro i
      simp only [GeometricArrow.comp, Language.Embedding.comp_apply, hgfix i, hhfix i]
    · intro i
      simp only [GeometricArrow.comp, Language.Embedding.comp_apply, hgmark i, hhmark i]

end
end AEC
