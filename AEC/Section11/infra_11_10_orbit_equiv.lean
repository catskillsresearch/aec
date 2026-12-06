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
  sorry

end
end AEC
