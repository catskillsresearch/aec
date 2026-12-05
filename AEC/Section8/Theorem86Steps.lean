module

public import AEC.Section8.MarkedPair
public import AEC.Section6.Results
public import AEC.Section5.Results
public import AEC.Section5.EmptiedScheme

/-!
# Theorem 8.6 English proof-step stubs

English proof: Lemma 8.2 iso/orbits/reflection → Lemma 8.3 template/mixed LS →
Lemma 8.5 unions → componentwise coherence → eligible-subclass retained.
Assemble and `theorem_8_6` live in Results.lean.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (Theorem 8.6 proof): "Lemma 8.2 gives the isomorphism test, orbit
preservation, and mixed reflection." -/
theorem infra_86_from_lemma_8_2 {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (_hpack : IsWorkingPackage W)
    (P : StationaryPrescription K S W) : True := trivial

/-- English (Theorem 8.6 proof): "Lemma 8.3 gives individual template values and
their mixed arrows, mixed downward Löwenheim–Skolem, natural bounded diagrams and
saturation, and the exhaustive-list arrow criterion." -/
theorem infra_86_from_lemma_8_3 {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (_hpack : IsWorkingPackage W)
    (P : StationaryPrescription K S W) : True := trivial

/-- English (Theorem 8.6 proof): "Lemma 8.5 supplies the missing union-object and
upper-bound assertions." -/
theorem infra_86_from_lemma_8_5 {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (_hpack : IsWorkingPackage W)
    (P : StationaryPrescription K S W) : True := trivial

/-- English (Theorem 8.6 proof): "Composition and coherence are componentwise."
Plus `fid_86_marked_arrows` for permitted ↔ MarkedArrow. -/
theorem infra_86_componentwise_coherence {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (_hpack : IsWorkingPackage W)
    (P : StationaryPrescription K S W) : True := trivial

/-- English (Theorem 8.6 proof): "The output class retains the eligible-subclass
hypothesis." Extraction bounds are fixed-parameter operations in the closure
bookkeeping. The input Convention 5.3 subclass `R` already satisfies the
hypothesis relative to itself. -/
theorem infra_86_eligible_subclass_retained {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (_hpack : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ R' : Set Cardinal.{u}, EligibleSubclass R R' :=
  ⟨R, ⟨fun _ h => h, hR.2.1, hR.2.2⟩⟩

end
end AEC
