module

public import AEC.Section11.infra_11_11_fresh_pi
public import AEC.Section11.infra_11_11_fresh_one
public import AEC.Section7.GeneralTheorem713Scheme
public import AEC.Section7.GeneralPackage
public import AEC.Section7.infra_74_alldom_reindex

/-!
- result: Claim 11.11 (Free lifts preserve freshness)
- source: AEC/Section11/text.md:200
- step: A bounded jointly fresh list is consequently product-independent in the sense of Theorem 7.13.
- excerpt: A bounded jointly fresh list is consequently product-independent in the sense of Theorem 7.13. That theorem gives its unique whole type and its witnessing free chains; its all-dominated-hull conclusion gives existence over the list.

Theorem 7.13 holds "at a sufficiently closed eligible level" (aec.tex 3270), so the bounded clause
is asserted on an eligible subclass `T'` of the tail `T` (the levels of Theorem 7.13 and of the
uniqueness of fresh singleton types, aec.tex 4504). Proof: the list is product-independent
(`infra_11_11_fresh_pi`); its singletons have the types fixed by their labels
(`infra_11_11_fresh_one`); Theorem 7.13 (1) gives the unique whole type and 7.13 (3) the
all-dominated hull.
-/

@[expose] public section

namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_11_11_dominated (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T)
    (hT : Tail W.eligible T)
    (hprod : FiniteFreshProduct K S W (n := n) (L := L) T hT) :
    ∃ T', T' ⊆ T ∧ ∃ hT' : Tail W.eligible T',
      BoundedFreshHull K S W (n := n) (L := L) T' hT' := by
  obtain ⟨Cl⟩ := general_levelClosure W hpack T hTe
  obtain ⟨T13, h13, H13⟩ := general_theorem_7_13_scheme W hpack T hTe Cl
  obtain ⟨T1, h1, H1⟩ := infra_11_11_fresh_one K S W hpack (n := n) (L := L)
  have hE : EligibleSubclass W.eligible (T13 ∩ T1) := (h13.trans hTe).inter h1
  obtain ⟨hE1, hE2, -⟩ := hE
  refine ⟨T13 ∩ T1, fun μ h => h13.1 h.1, ⟨hE1, hE2⟩, ?_⟩
  intro μ hμ X Y0 Y1 ι sf0 hf0 sf1 hf1 GX GY0 GY1 g0 g1 FX FY0 FY1 labs hlabs b0 b1
    hcard hX hY0 hY1 hface0 hface1 hfr0 hfr1
  have hμT : μ ∈ T := h13.1 hμ.1
  have hPI0 := infra_11_11_fresh_pi K S W T hT hprod μ hμT X Y0 sf0 hf0 GX GY0 g0 FX FY0
    labs hlabs b0 hX hY0 hface0 hfr0
  have hPI1 := infra_11_11_fresh_pi K S W T hT hprod μ hμT X Y1 sf1 hf1 GX GY1 g1 FX FY1
    labs hlabs b1 hX hY1 hface1 hfr1
  obtain ⟨lo, hwf⟩ := exists_wellFoundedLT (α := ι)
  letI : LinearOrder (freshList sf0 hf0 FY0 labs hlabs b0).δ := lo
  haveI : WellFoundedLT (freshList sf0 hf0 FY0 labs hlabs b0).δ := hwf
  have hcard' : #(Σ i, (freshList sf0 hf0 FY0 labs hlabs b0).indexAt i) < μ := by
    show #(Σ _ : ι, PUnit.{u+1}) < μ
    rw [Cardinal.mk_congr (Equiv.sigmaPUnit ι)]
    exact hcard
  obtain ⟨h1a, -, -, h3⟩ := H13 μ hμ.1 (Tail.mem hT hμT) X
    (freshList sf0 hf0 FY0 labs hlabs b0) hPI0 hcard'
  refine ⟨?_, ?_⟩
  · have hone : ∀ i : ι, SameGaloisType ((freshList sf0 hf0 FY0 labs hlabs b0).one i)
        ((freshList sf1 hf1 FY1 labs hlabs b1).one ((Equiv.refl ι) i))
        (Equiv.refl _) (Equiv.refl _) := fun i =>
      H1 μ hμ.2 (Tail.mem hT hμT) X Y0 Y1 sf0 hf0 sf1 hf1 GX GY0 GY1 g0 g1 FX FY0 FY1
        (labs i) (hlabs i) (b0 i) (b1 i) hX hY0 hY1 hface0 hface1
        (hfr0.comp (fun _ : PUnit.{u+1} => i) (fun _ _ _ => rfl))
        (hfr1.comp (fun _ : PUnit.{u+1} => i) (fun _ _ _ => rfl))
    obtain ⟨ρ, hρ, top, f1, f2, p1, p2, hc, hv⟩ :=
      h1a (freshList sf1 hf1 FY1 labs hlabs b1) (Equiv.refl ι) (fun _ => Equiv.refl _) hPI1 hone
    exact ⟨ρ, hρ, top, f1, f2, p1, p2, hc, fun i => hv ⟨i, PUnit.unit⟩⟩
  · obtain ⟨Z, f, hf, c, hAll, hgal, -⟩ := h3
    refine ⟨Z, f, hf, fun i => c ⟨i, PUnit.unit⟩,
      infra_74_alldom_reindex f hf c (Equiv.sigmaPUnit ι).symm hAll, ?_⟩
    obtain ⟨ρ, hρ, top, f1, f2, p1, p2, hc, hv⟩ := hgal
    exact ⟨ρ, hρ, top, f1, f2, p1, p2, hc, fun i => hv ⟨i, PUnit.unit⟩⟩

end
end AEC
