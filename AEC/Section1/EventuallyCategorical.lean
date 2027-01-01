module

public import AEC.Section1.Categorical

@[expose] public section

namespace AEC
section

universe u

open Cardinal

/-- An abstract elementary class `K` is **eventually categorical** (Shelah, Grossberg,
Baldwin) when there is a cardinal `μ` such that `K` is categorical in every cardinal
`κ ≥ μ`. (The source preprint calls this being categorical on a tail of the cardinals.) -/
class EventuallyCategorical (K : AbstractElementaryClass.{u}) : Prop where
  tail : ∃ μ : Cardinal.{u}, ∀ κ : Cardinal.{u}, μ ≤ κ → Categorical K κ

end
end AEC
