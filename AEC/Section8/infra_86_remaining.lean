module

public import AEC.Section8.infra_86_correspond

/-!
# Hole tip `infra_86_remaining`

Theorem 8.6: the doubled scheme, and the correspondence of its objects and arrows with
marked pairs.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_86_remaining {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (P : StationaryPrescription K S W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    Theorem86Conclusion W P R := by
  obtain ⟨W', hpack, hsub, harr, hne'⟩ := infra_86_scheme W hW hne P R hR
  obtain ⟨hobj, hpair, harr2⟩ := infra_86_correspond W P (R := R) W' hpack hsub harr hne'
  exact ⟨W', hpack, hsub, harr, hne', hobj, hpair, harr2⟩

end
end AEC
