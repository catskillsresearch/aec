module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.infra_84_built_V
public import AEC.Section8.infra_84_built_strip
public import AEC.Section8.infra_84_built_embed
public import AEC.Section8.infra_84_built_marg
public import AEC.Section7.infra_79s_galois_trans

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

/-- Assemble aec.tex 3407: `V ≤ C`, the Lemma 8.3 value `(A_{H'}, U_{H'}, b_{H'}) = D.val H'`,
the presentation isomorphism `(A, U, b) ≅ D.val H`, the strip arrow `D.val H → D.val H'`,
`V → A_{H'}` over `A`, and `A_{H'} → C` over `V`. The result is one `Infra84Built`, together
with the `T` and `T'` marginals. It does not compare joint types of tuples from `U`.
REPAIR OF STUB DECOMPOSITION (not of the paper): the layout is claimed on a tail contained in
the Lemma 8.3 tail (aec.tex 3399 "sufficiently closed levels where Lemma 8.3 holds") and in an
amalgamation subclass (aec.tex 2643 "At sufficiently closed levels, C has amalgamation"), the
same cut `infra_83_values_general` takes from `infra_79s_amalgam_subclass`. -/
theorem infra_84_built {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) (hpres : Lemma83Conclusion W P) (hsub : Infra84Subobject W)
    (hstrip : Infra84Strip) (hembed : Infra84Embed W) (h67 : Infra84Cor67 W)
    (hTA : P.TiedAlongGeneral) :
    ∃ D : Lemma83Data W P, ∃ T, ∃ _hT : Tail W.eligible T, T ⊆ D.T ∧
      (∀ μ, μ ∈ T → ∀ hμ : μ ∈ W.eligible, General.AmalgamationAt W hμ) ∧
      ∀ (F : Infra84Frame W P), F.ν ∈ T → F.μ ∈ T →
        ∃ B : Infra84Built F, Infra84Marg B := by
  sorry

end
end AEC
