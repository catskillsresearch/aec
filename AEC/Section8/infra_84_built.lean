module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.infra_84_built_V
public import AEC.Section8.infra_84_built_strip
public import AEC.Section8.infra_84_built_embed
public import AEC.Section8.infra_84_built_marg

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3407
- step: Assemble V, the strip, the embeddings, and the marginal into the layout.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- Assemble aec.tex 3407: `V ≤ C`, the strip value `(A_{H'}, U_{H'}, b_{H'})`, `V → A_{H'}`
over `A`, `A_{H'} → C` over `V`, and layout (8). The result is one `Infra84Built`, together
with the `T` and `T'` marginals. It does not compare joint types of tuples from `U`.
REPAIR OF STUB DECOMPOSITION (not of the paper): the layout is claimed on a tail contained in
the Lemma 8.3 tail (aec.tex 3399 "sufficiently closed levels where Lemma 8.3 holds"). -/
theorem infra_84_built {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (hpres : Lemma83Conclusion W P) (hsub : Infra84Subobject W)
    (hstrip : Infra84Strip) (hembed : Infra84Embed W) (h67 : Infra84Cor67 W)
    (hTA : P.TiedAlongGeneral) :
    ∃ D : Lemma83Data W P, ∃ T, ∃ _hT : Tail W.eligible T, T ⊆ D.T ∧
      ∀ (F : Infra84Frame W P), F.ν ∈ T → F.μ ∈ T →
        ∃ B : Infra84Built F, Infra84Marg B := by
  sorry

end
end AEC
