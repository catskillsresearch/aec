module

public import AEC.Section8.Lemma84Layout
public import AEC.Section8.infra_83_vertex_ls_general

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: aec.tex:3407
- step: The base presentation of the pair template is the scheme object A_{H'}.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- English (aec.tex 3407): "The base presentation of the pair template is a natural term
presentation into the already working scheme C."
REPAIR OF STUB DECOMPOSITION (not of the paper). `D.eX` is a vertexwise `τ`-isomorphism from the
base copy of `D.template.present J` to `(D.val J).X`. The `X`-edge clause of `D.values` says it
commutes with the specified edges, so it is a bijective system arrow. When a scheme object `G`
has those same carriers, the arrow is an arrow of `C` from `G` to `(D.val J).X`. The same
statement applies to `J` followed by the universal strip. -/
theorem infra_84_strip_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (D : Lemma83Data W P) (hord : IsOrdinaryScheme W)
    {ν : Cardinal.{u}} (hν : ν ∈ W.eligible)
    (J : Type u) [LinearOrder J] [WellFoundedLT J] [Nonempty J]
    (hJ : #J ∈ D.T) (hlev : (D.val J hJ).μ = ν)
    (G : W.Object ν hν)
    (eG : ∀ v, ((D.template.present J).obj (Sum.inl v)).carrier ≃[K.τ]
      ((W.asSystem hν G).obj v).carrier)
    (heG : ∀ i j (h : S.specified i j) (x : ((D.template.present J).obj (Sum.inl i)).carrier),
      (W.asSystem hν G).edge h (eG i x) =
        eG j ((D.template.present J).edge
          (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x)) :
    ∃ iso : SystemArrow K S (W.asSystem hν G)
        (W.asSystem (D.val J hJ).hμ (D.val J hJ).X),
      (∀ v, Function.Bijective (iso.onVertex v)) ∧
      (∀ v x, iso.onVertex v (eG v x) = (D.eX J hJ v) x) ∧
      W.permitted (X := G) (Y := D.val J hJ |>.X) iso := by
  subst hlev
  let M := D.val J hJ
  let hs : ∀ {i j : S.Vertex}, S.specified i j → S.doubled.specified (Sum.inl i) (Sum.inl j) :=
    fun h => h
  let A := restrictSide83 Sum.inl hs (D.template.present J)
  let g : SystemArrow K S A A := SystemArrow.refl A
  have hB : ∀ i j (h : S.specified i j)
      (x : ((D.template.present J).obj (Sum.inl i)).carrier),
      (W.asSystem M.hμ M.X).edge h (D.eX J hJ i x) =
        D.eX J hJ j ((D.template.present J).edge
          (show S.doubled.specified (Sum.inl i) (Sum.inl j) from h) x) :=
    (D.values J hJ).2.2.1
  let iso := conjugate83 g eG (D.eX J hJ) heG hB
  have hpt : ∀ v x, iso.onVertex v (eG v x) = D.eX J hJ v x := by
    intro v x
    have h := conjugate83_apply g eG (D.eX J hJ) heG hB v x
    rw [show g.onVertex v x = x from Language.Embedding.refl_apply x] at h
    exact h
  have hbij : ∀ v, Function.Bijective (iso.onVertex v) := by
    intro v
    refine ⟨?_, ?_⟩
    · intro a b hab
      obtain ⟨x, rfl⟩ := (eG v).surjective a
      obtain ⟨y, rfl⟩ := (eG v).surjective b
      have hx := hpt v x
      have hy := hpt v y
      rw [hx, hy] at hab
      exact congrArg (eG v) ((D.eX J hJ v).injective hab)
    · intro z
      obtain ⟨x, hx⟩ := (D.eX J hJ v).surjective z
      exact ⟨eG v x, (hpt v x).trans hx⟩
  refine ⟨iso, hbij, hpt, ?_⟩
  have hIso : W.IsStructIso (X := G) (Y := M.X) iso := (hord G M.X iso).2 hbij
  exact W.structural_iso G M.X iso hIso

end
end AEC
