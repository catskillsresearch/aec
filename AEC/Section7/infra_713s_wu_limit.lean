module

public import AEC.Section7.GeneralPackage

/-!
- result: Lemma 7.12(2) (uniqueness), arbitrary working scheme
- step: the limit step of the common objects `N_i`
- excerpt: aec.tex 3058 "At limits, coherent unions give the required arrows."
- note: piece of `infra_713s_wu_common`; general-scheme port of `infra_712u_packed_limit`
  (with `infra_712u_factor_continuous`). At a limit stage `k` of the two witnessing chains
  (continuous there, Definition 7.10 "A witnessing chain is a continuous chain"), a coherent
  system of common objects `N_i` (`i < k`) receiving both chains compatibly has a union
  (Definition 5.2 chain unions) receiving both stages `M_k`, `M'_k`. The bound
  `#(Set.Iio k) ≤ μ` is the "total cardinality µ" clause of the chain-union axiom
  (aec.tex 2101 "For an increasing nonempty chain of objects at level µ, whose union has total cardinality µ, the union is an object at that level"); long chains are handled in `infra_713s_wu_common`. Interpretation, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

/-- **Lemma 7.12(2), limit of the common objects (arbitrary scheme).** -/
theorem infra_713s_wu_limit {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {L L' : TupleList W hμ A} [LinearOrder L.δ] [LinearOrder L'.δ]
    (C : General.TiedListWitnessingChain L) (C' : General.TiedListWitnessingChain L')
    (E : WithTop L.δ ≃o WithTop L'.δ) (k : WithTop L.δ) (hs : ∀ i, ¬ i ⋖ k) (hne : ∃ i, i < k)
    (hcard : #(Set.Iio k) ≤ μ)
    (N : Set.Iio k → W.Object μ hμ)
    (n : ∀ i j : Set.Iio k, i ≤ j → SystemArrow K S (W.asSystem hμ (N i)) (W.asSystem hμ (N j)))
    (hn : ∀ i j h, W.permitted (X := N i) (Y := N j) (n i j h))
    (hid : ∀ i, n i i le_rfl = SystemArrow.refl _)
    (hcomp : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l),
      SystemArrow.comp (n i j hij) (n j l hjl) = n i l (hij.trans hjl))
    (G : ∀ i : Set.Iio k, SystemArrow K S (W.asSystem hμ (C.stage i)) (W.asSystem hμ (N i)))
    (G' : ∀ i : Set.Iio k, SystemArrow K S (W.asSystem hμ (C'.stage (E i))) (W.asSystem hμ (N i)))
    (hG : ∀ i : Set.Iio k, W.permitted (X := C.stage i) (Y := N i) (G i))
    (hG' : ∀ i : Set.Iio k, W.permitted (X := C'.stage (E i)) (Y := N i) (G' i))
    (hnG : ∀ i j (h : i ≤ j), SystemArrow.comp (G i) (n i j h) =
      SystemArrow.comp (C.step (show i.1 ≤ j.1 from h)) (G j))
    (hnG' : ∀ i j (h : i ≤ j), SystemArrow.comp (G' i) (n i j h) =
      SystemArrow.comp (C'.step (E.monotone (show i.1 ≤ j.1 from h))) (G' j)) :
    ∃ (U : W.Object μ hμ)
      (l : ∀ i : Set.Iio k, SystemArrow K S (W.asSystem hμ (N i)) (W.asSystem hμ U))
      (Gk : SystemArrow K S (W.asSystem hμ (C.stage k)) (W.asSystem hμ U))
      (Gk' : SystemArrow K S (W.asSystem hμ (C'.stage (E k))) (W.asSystem hμ U)),
      (∀ i, W.permitted (X := N i) (Y := U) (l i)) ∧
      W.permitted (X := C.stage k) (Y := U) Gk ∧ W.permitted (X := C'.stage (E k)) (Y := U) Gk' ∧
      (∀ i j (h : i ≤ j), SystemArrow.comp (n i j h) (l j) = l i) ∧
      (∀ i : Set.Iio k, SystemArrow.comp (C.step (le_of_lt i.2)) Gk = SystemArrow.comp (G i) (l i)) ∧
      (∀ i : Set.Iio k, SystemArrow.comp (C'.step (E.monotone (le_of_lt i.2))) Gk' =
        SystemArrow.comp (G' i) (l i)) := by
  sorry

end
end AEC
