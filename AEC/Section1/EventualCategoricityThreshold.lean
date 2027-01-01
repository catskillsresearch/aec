module

public import AEC.Section1.LoewenheimSkolem
public import AEC.Section1.Categorical

@[expose] public section

namespace AEC
section

universe u

open Cardinal

/-- A cardinal function `μ` is a **uniform eventual categoricity threshold** (Shelah's
Eventual Categoricity Conjecture, Grossberg Conjecture 1.1) when, for every infinite cardinal
`lam` and every AEC `K` with Löwenheim–Skolem–Tarski number `LS(K) ≤ lam`, categoricity in
some cardinal `κ ≥ μ(lam)` implies categoricity in every cardinal `κ' ≥ μ(lam)`.
This is the property established by Theorem 1.2. -/
class IsEventualCategoricityThreshold (μ : Cardinal.{u} → Cardinal.{u}) : Prop where
  threshold : ∀ lam : Cardinal.{u}, aleph0 ≤ lam → lam ≤ μ lam ∧
    ∀ K : AbstractElementaryClass.{u}, HasLSTBound K lam →
      (∃ κ : Cardinal.{u}, μ lam ≤ κ ∧ Categorical K κ) →
        ∀ κ' : Cardinal.{u}, μ lam ≤ κ' → Categorical K κ'

end
end AEC
