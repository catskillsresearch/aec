module

public import AEC.Section8.infra_86_scheme

/-!
- result: Definition 8.1 (A stationary prescription and its marked pairs)
- source: aec.tex:3301, 3305
- step: An arrow is a commuting pair of componentwise strong embeddings taking the mark to the mark.
- excerpt: Throughout this Section, C is a working scheme whose arrows are precisely the componentwise strong embeddings preserving its specified maps and distinguished data. ... The inclusions and the mark are part of the structure. An arrow is a commuting pair of componentwise strong embeddings taking the mark to the mark.

The arrows of `C^b` are exactly the componentwise strong embeddings preserving its distinguished
data (the mark and `C`'s data on both copies), from `permitted_iff` and `C`'s own convention.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_86_arrows {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (W' : MarkedPairScheme W P) :
    Section8Arrows W'.scheme (W'.data DD) := by
  sorry

end
end AEC
