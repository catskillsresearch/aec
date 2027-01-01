module

public import Mathlib.ModelTheory.Basic

@[expose] public section

namespace AEC
section

universe u

/-- A set-sized finitary first-order vocabulary `τ = τ(K)` (Shelah, Grossberg, Baldwin),
represented by Mathlib's `FirstOrder.Language`. -/
abbrev Vocabulary := FirstOrder.Language.{u, u}

/-- The cardinality `|τ|` of the set of symbols of `τ`. -/
def languageCard (τ : Vocabulary.{u}) : Cardinal.{u} := τ.card

end
end AEC
