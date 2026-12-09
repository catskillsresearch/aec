module

public import AEC.Section8.Lemma84Route

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3416
- step: A witness of size at most k(σ) is a joint test of size < ν.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- A joint test of size at most `k`, with `k < ν`, is a joint test of size `< ν`.
Closing `ν` under `k` (aec.tex 3417) keeps the witness inside the tests the lemma
quantifies. This is not Lemma 8.4. -/
theorem infra_84_thin_scheme_general {c k ν : Cardinal.{u}} (hle : c ≤ k) (hk : k < ν) :
    c < ν :=
  hle.trans_lt hk

end
end AEC
