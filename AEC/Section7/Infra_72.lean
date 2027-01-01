module

public import AEC.Section7.Infra_75
public import AEC.Section5.NamedWorkingScheme
public import AEC.Section6.MajorityValue
public import AEC.Section7.GeneralVocabulary
public import AEC.Section7.GeneralPackage
public import AEC.Section7.RelativeIsolation
public import AEC.Section7.GeneralIsolation
public import AEC.Section6.FreeExtension

@[expose] public section
/-! ### From infra_72_move_iso_scheme -/
section
/-!
One structural isomorphism of the two same-level objects agrees with a permitted arrow on a
bounded list and carries a pulled-back query onto the query in the target.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_72_moves_agree_scheme -/
section
/-!
The joint of a tuple with its parameters is a majority value of any approximation sequence,
and two sequence-moves of one query are answered by the same diagram.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_72_majority_eq_type {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {p : GaloisTypeRep K S W hμ A}
    (seq : ApproximationSequence p) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ A)) (hι : #ι ≤ seq.τ) :
    IsMajorityValue seq Z p.hν p.host (typeJoint (p := p) Z) := by
  have hfew := seq.few_exceptions Z hι
  change
    # {i : seq.κIndex //
        ¬ W.DiagramEq (X := A) (Y := p.host)
          (seqJoint (seq.family i) Z) (typeJoint (p := p) Z)} ≤ #ι + aleph0
  let e : {i : seq.κIndex //
        ¬ W.DiagramEq (X := A) (Y := p.host)
          (seqJoint (seq.family i) Z) (typeJoint (p := p) Z)} ≃
      {i : seq.κIndex //
        ¬ W.DiagramEq (X := p.host) (Y := A)
          (typeJoint (p := p) Z) (seqJoint (seq.family i) Z)} :=
    ⟨fun ⟨i, hi⟩ => ⟨i, fun h => hi (W.diagram_symm _ _ _ _ h)⟩,
      fun ⟨i, hi⟩ => ⟨i, fun h => hi (W.diagram_symm _ _ _ _ h)⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Cardinal.mk_congr e]
  exact hfew

theorem infra_72_majority_unique {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {p : GaloisTypeRep K S W hμ A}
    (seq : ApproximationSequence p) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ A))
    {ν₁ ν₂ : Cardinal.{u}} {hν₁ : ν₁ ∈ W.eligible} {hν₂ : ν₂ ∈ W.eligible}
    {repr₁ : W.Object ν₁ hν₁} {repr₂ : W.Object ν₂ hν₂}
    (xs : p.idx ⊕ ι → Occurrence K S (W.asSystem hν₁ repr₁))
    (ys : p.idx ⊕ ι → Occurrence K S (W.asSystem hν₂ repr₂))
    (hx : IsMajorityValue seq Z hν₁ repr₁ xs)
    (hy : IsMajorityValue seq Z hν₂ repr₂ ys)
    (hκ : #ι + aleph0 < #seq.κIndex) :
    W.DiagramEq (X := repr₁) (Y := repr₂) xs ys := by
  classical
  by_contra hne
  let Exc₁ : Set seq.κIndex :=
    {i | ¬ W.DiagramEq (X := A) (Y := repr₁) (seqJoint (seq.family i) Z) xs}
  let Exc₂ : Set seq.κIndex :=
    {i | ¬ W.DiagramEq (X := A) (Y := repr₂) (seqJoint (seq.family i) Z) ys}
  have hcover : (Set.univ : Set seq.κIndex) ⊆ Exc₁ ∪ Exc₂ := by
    intro i _
    by_cases hxs : W.DiagramEq (X := A) (Y := repr₁) (seqJoint (seq.family i) Z) xs
    · by_cases hys : W.DiagramEq (X := A) (Y := repr₂) (seqJoint (seq.family i) Z) ys
      · exact False.elim (hne (W.diagram_trans _ _ _ _ _ _
          (W.diagram_symm _ _ _ _ hxs) hys))
      · exact Or.inr hys
    · exact Or.inl hxs
  have hExc₁ : #Exc₁ ≤ #ι + aleph0 := by
    change # {i : seq.κIndex //
        ¬ W.DiagramEq (X := A) (Y := repr₁) (seqJoint (seq.family i) Z) xs} ≤ _
    exact hx
  have hExc₂ : #Exc₂ ≤ #ι + aleph0 := by
    change # {i : seq.κIndex //
        ¬ W.DiagramEq (X := A) (Y := repr₂) (seqJoint (seq.family i) Z) ys} ≤ _
    exact hy
  have hle : #seq.κIndex ≤ (#ι + aleph0) + (#ι + aleph0) := by
    have huni : #(Set.univ : Set seq.κIndex) = #seq.κIndex := Cardinal.mk_univ
    rw [← huni]
    exact (Cardinal.mk_le_mk_of_subset hcover).trans
      ((Cardinal.mk_union_le _ _).trans (add_le_add hExc₁ hExc₂))
  have hinfκ : aleph0 ≤ #seq.κIndex :=
    (le_add_self (a := aleph0) (b := #ι)).trans (le_of_lt hκ)
  have hsum : (#ι + aleph0) + (#ι + aleph0) < #seq.κIndex :=
    Cardinal.add_lt_of_lt hinfκ hκ hκ
  exact not_le_of_gt hsum hle

/-- Two sequence-moves of one query are answered by the same diagram in the tuple's host. -/
theorem infra_72_moves_agree_scheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    {q : GaloisTypeRep K S W hν A} (seq : ApproximationSequence q) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z0 Z1 : ι → Occurrence K S (W.asSystem hν A))
    (hmove0 : General.infra_78_isMoveMixed f seq Z Z0)
    (hmove1 : General.infra_78_isMoveMixed f seq Z Z1)
    (hι : #ι ≤ seq.τ) (hκ : #ι + ℵ₀ < #seq.κIndex) :
    W.DiagramEq (X := q.host) (Y := q.host)
      (typeJoint (p := q) Z0) (typeJoint (p := q) Z1) := by
  classical
  let Exc0 : Set seq.κIndex :=
    {i | ¬ W.DiagramEq (X := A) (Y := q.host)
      (seqJoint (seq.family i) Z0) (typeJoint (p := q) Z0)}
  let Exc1 : Set seq.κIndex :=
    {i | ¬ W.DiagramEq (X := A) (Y := q.host)
      (seqJoint (seq.family i) Z1) (typeJoint (p := q) Z1)}
  have hExc0 : #Exc0 ≤ #ι + ℵ₀ := by
    change # {i : seq.κIndex //
        ¬ W.DiagramEq (X := A) (Y := q.host)
          (seqJoint (seq.family i) Z0) (typeJoint (p := q) Z0)} ≤ _
    exact infra_72_majority_eq_type seq Z0 hι
  have hExc1 : #Exc1 ≤ #ι + ℵ₀ := by
    change # {i : seq.κIndex //
        ¬ W.DiagramEq (X := A) (Y := q.host)
          (seqJoint (seq.family i) Z1) (typeJoint (p := q) Z1)} ≤ _
    exact infra_72_majority_eq_type seq Z1 hι
  have hinf : ℵ₀ ≤ #ι + ℵ₀ := le_add_self
  have ⟨i, hi0, hi1⟩ : ∃ i, i ∉ Exc0 ∧ i ∉ Exc1 := by
    by_contra hno
    push Not at hno
    have hU : Exc0 ∪ Exc1 = Set.univ := Set.eq_univ_of_forall fun k => by
      by_cases hk : k ∈ Exc0
      · exact Or.inl hk
      · exact Or.inr (hno k hk)
    have hle : #seq.κIndex ≤ #ι + ℵ₀ := by
      rw [← Cardinal.mk_univ, ← hU]
      exact (Cardinal.mk_union_le Exc0 Exc1).trans
        ((add_le_add hExc0 hExc1).trans (Cardinal.add_eq_self hinf).le)
    exact absurd hκ (not_lt_of_ge hle)
  have h0 : W.DiagramEq (X := A) (Y := q.host)
      (seqJoint (seq.family i) Z0) (typeJoint (p := q) Z0) := by
    simpa [Exc0] using hi0
  have h1 : W.DiagramEq (X := A) (Y := q.host)
      (seqJoint (seq.family i) Z1) (typeJoint (p := q) Z1) := by
    simpa [Exc1] using hi1
  have hJoint : W.DiagramEq (X := A) (Y := A)
      (seqJoint (seq.family i) Z0) (seqJoint (seq.family i) Z1) :=
    W.diagram_trans A B A _ _ _
      (hmove0 i) (W.diagram_symm A B _ _ (hmove1 i))
  exact W.diagram_trans q.host A q.host _ _ _
    (W.diagram_symm A q.host _ _ h0)
    (W.diagram_trans A A q.host _ _ _ hJoint h1)

end
end AEC
end

/-! ### From infra_72_testing_tail -/
section
/-!
The eligible subclass on which Lemma 7.2 can quote Theorem 6.6 and Corollary 6.16 together.
It is the part of the closure tail closed under the testing bound, above the label set.
Every permitted inclusion at such a level has an approximate retraction.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

structure Infra72TestingTail {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (R : Set Cardinal.{u}) where
  C : General.LevelClosure W R
  fs : W.template.FiniteSupport
  N : General.NaturalPresentation W fs (fun J _ => IsPadded J)
  g : Cardinal.{u} → Cardinal.{u}
  bound : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible),
    General.TestingBoundAt W fs C g (N.atLevel hμ)
  T : Set Cardinal.{u}
  subclass : EligibleSubclass R T
  mem : ∀ {μ : Cardinal.{u}}, μ ∈ T → μ ∈ testingClosed C g
  lab : ∀ {μ : Cardinal.{u}}, μ ∈ T → General.labelSup fs < μ
  retract : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hT : μ ∈ T)
    (A B : W.Object μ hμ)
    (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hincl : W.permitted (X := A) (Y := B) incl),
    Nonempty (ApproximateRetraction K S W hμ A B incl)

theorem infra_72_testing_tail_of {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackageCore W) [CategoricalInUnboundedlyMany K]
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (fs : W.template.FiniteSupport) (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))
    (Q : ∀ fs' : W.template.FiniteSupport, General.NaturalPresentation W fs' (fun J _ => IsPadded J) → Prop)
    (hQ : Q fs N) :
    ∃ TT : Infra72TestingTail W R, Q TT.fs TT.N := by
  classical
  let P := singleModelData_of_categorical K
  let C : General.LevelClosure W R := ⟨P, fun κ =>
    ⟨_, (infra_78_closedTowerT_sup_mem P R hR.2.1 hR.2.2 κ).1,
      (infra_78_closedTowerT_sup_mem P R hR.2.1 hR.2.2 κ).2⟩⟩
  obtain ⟨g, hg⟩ := General.general_lemma_6_5_testing hW C fs N
  let Sclosed := testingClosed C g
  have hS : EligibleSubclass R Sclosed := by
    refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed C hR.2.2 g⟩
    obtain ⟨μ, hκ, hcl, h0, hgμ⟩ := general_closedTail_under C.P R hR.2.1 hR.2.2 g κ
    exact ⟨μ, hκ, hcl, h0, hgμ⟩
  let levels := eligibleTail Sclosed (Order.succ (General.labelSup fs))
  have hE : EligibleSubclass R levels := hS.tail _
  have hret : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hTμ : μ ∈ levels)
      (A B : W.Object μ hμ)
      (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
      (hincl : W.permitted (X := A) (Y := B) incl),
      Nonempty (ApproximateRetraction K S W hμ A B incl) := by
    intro μ hμ hTμ A B incl hincl
    have hSμ : μ ∈ Sclosed := hTμ.1
    have hlabμ : General.labelSup fs < μ := (Order.lt_succ _).trans_le hTμ.2
    have hμC : μ ∈ C.tail := hSμ.1
    have hμ0 : ℵ₀ < μ := hSμ.2.1
    have hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → g σ < μ := hSμ.2.2
    have hμinf := W.eligible_infinite μ hμ
    have := S.vertexFinite
    have hlab (v : S.Vertex) : #(fs.Lab v) < μ :=
      (le_ciSup (f := fun v => #(fs.Lab v)) (Set.finite_range _).bddAbove v).trans_lt hlabμ
    have hRcard := retWell_card hμinf
    have : Fact (IsPadded (RetWell μ)) := ⟨ret_padded _⟩
    let P := N.pres hμ (RetWell μ) hRcard
    have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
    let cut (i : lvlOrder μ) := missedBlocks μ i
    let inc (i : lvlOrder μ) := OrderEmbedding.subtype (· ∈ cut i)
    have hcut (i : lvlOrder μ) : #(cut i) = μ := compl_card hμinf i
    have ne (i : lvlOrder μ) : Nonempty ↥(cut i) :=
      mk_ne_zero_iff.mp (by rw [hcut]; exact (aleph0_pos.trans_le hμinf).ne')
    have pad (i : lvlOrder μ) : Fact (IsPadded ↥(cut i)) := ⟨ret_padded _⟩
    have embed (i : lvlOrder μ) :
        ∀ (B : W.Object μ hμ)
          (f : SystemArrow K S (W.asSystem hμ (N.pres hμ ↥(cut i) (hcut i)))
            (W.asSystem hμ B)),
          W.permitted (X := N.pres hμ ↥(cut i) (hcut i)) (Y := B) f →
          ∃ g₀ : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ P),
            W.permitted (X := B) (Y := P) g₀ ∧
            ∀ v x, g₀.onVertex v (f.onVertex v (N.e hμ ↥(cut i) (hcut i) v x)) =
              N.e hμ (RetWell μ) hRcard v ((W.template.onOrder (inc i)).onVertex v x) := by
      intro B f hf
      haveI : Nonempty ↥(cut i) := ne i
      haveI : Fact (IsPadded ↥(cut i)) := pad i
      obtain ⟨strip, V, hs, hsc, hV, hd, hc, hds⟩ := retWell_strips hμinf i
      obtain ⟨Tw, hTw, hfr⟩ := infra_615_stripTower_of_strip ↥(cut i) (hcut i) (RetWell μ)
        (inc i) strip V hRcard hs hsc hV hd hc hds
      haveI : ∀ n, Fact (IsPadded ↥(Tw.X n)) := fun n =>
        ⟨N.adm_mono ↥(cut i) _ Fact.out (Tw.bse n) ((Tw.card n).trans Tw.card_base.symm)⟩
      have hfresh : ∀ n, IsPadded ↥(Tw.X (n + 1) \ Tw.X n) := fun n => by
        rw [hfr n]
        refine N.adm_mono ↥(∅ ∪ V n) ↥(V n) (ret_padded _) ?_ ?_
        · exact OrderEmbedding.ofStrictMono (fun x => ⟨x.1, by simpa using x.2⟩) (fun _ _ h => h)
        · simp
      obtain ⟨g₀, hg₀, hcomm⟩ := General.general_615_tower_exhaust hW C hμC hμ0 hlab N (hg hμ)
        hclosed Tw hfresh hRcard f hf
      refine ⟨g₀, hg₀, fun v x => ?_⟩
      have hcomm' := hcomm v x
      rwa [hTw] at hcomm'
    obtain ⟨ψ, hψ, -⟩ := (W.diagram_iso P A _ _ h0).1 (W.diagram_empty P A)
    let val (v : S.Vertex) (t : EMTerm (fs.Lab v) (fs.arity v) (RetWell μ)) :=
      ψ.onVertex v (N.e hμ (RetWell μ) hRcard v (fs.realize v t))
    have one (i : lvlOrder μ) : ∃ r : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ A),
        W.permitted (X := B) (Y := A) r ∧
        ∀ v t, termSupport t ⊆ missedBlocks μ i →
          r.onVertex v (incl.onVertex v (val v t)) = val v t := by
      let Cset := cut i
      let emb := inc i
      have hC := hcut i
      haveI : Nonempty ↥Cset := ne i
      haveI : Fact (IsPadded ↥Cset) := pad i
      obtain ⟨j, hj, hjv⟩ := N.arrow hμ hμ ↥Cset (RetWell μ) emb hC hRcard
      let f := SystemArrow.comp j (SystemArrow.comp ψ incl)
      have hf := W.comp j (SystemArrow.comp ψ incl) hj
        (W.comp ψ incl (W.structural_iso P A ψ hψ) hincl)
      obtain ⟨g₀, hg₀, hfix⟩ := embed i B f hf
      refine ⟨SystemArrow.comp g₀ ψ, W.comp g₀ ψ hg₀ (W.structural_iso P A ψ hψ), ?_⟩
      intro v t ht
      let y := fs.realize v (t.restrict Cset ht)
      have hy : (W.template.onOrder emb).onVertex v y = fs.realize v t := by
        rw [show y = fs.realize v (t.restrict Cset ht) from rfl, fs.realize_map]
        exact congrArg (fs.realize v) (t.along_restrict Cset ht)
      have hjy := hjv v y
      rw [hy] at hjy
      have h := hfix v y
      change g₀.onVertex v (incl.onVertex v (ψ.onVertex v (j.onVertex v (N.e hμ ↥Cset hC v y)))) = _ at h
      rw [hjy, hy] at h
      exact congrArg (ψ.onVertex v) h
    choose r hr hfix using one
    refine ⟨⟨lvlOrder μ, mk_lvlOrder hμinf, r, hr, ?_⟩⟩
    intro a
    obtain ⟨x, hx⟩ := (W.isStructIso_bijective P A ψ hψ a.1).surjective a.2
    obtain ⟨t, ht⟩ := fs.realize_surjective a.1 ((N.e hμ (RetWell μ) hRcard a.1).symm x)
    have hva : val a.1 t = a.2 := by simp [val, ht, hx]
    change Set.Finite {i | (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2}
    apply (Set.finite_range (fun k => blockOf (t.pos k))).subset
    intro i hi
    by_contra hmiss
    have hs : termSupport t ⊆ missedBlocks μ i := by
      rintro _ ⟨k, rfl⟩ hk
      exact hmiss ⟨k, hk⟩
    exact hi (by simpa only [hva] using hfix i a.1 t hs)
  exact ⟨{
    C := C
    fs := fs
    N := N
    g := g
    bound := hg
    T := levels
    subclass := hE
    mem := fun {_} h => h.1
    lab := fun {_} h => (Order.lt_succ _).trans_le h.2
    retract := hret
  }, hQ⟩

/-- The testing tail for some presentation (`infra_72_testing_tail_of` with the presentation of
`general_presentationData_F`).
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): split so that Section 8 can fix the
presentation (Definition 5.2(2), aec.tex 2103 "Fixed distinguished data are included in this
request"; `DDFixedPres`). -/
theorem infra_72_testing_tail {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalInUnboundedlyMany K]
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    Nonempty (Infra72TestingTail W R) := by
  obtain ⟨fs, ⟨N⟩⟩ := General.general_presentationData_F W hW
  obtain ⟨TT, -⟩ := infra_72_testing_tail_of W hW.core R hR fs N (fun _ _ => True) trivial
  exact ⟨TT⟩

end
end AEC
end

/-! ### From infra_72_tied_of_marginal_empty -/
section
/-!
If the complementary index is empty, a tuple is its marginal. Tied freeness of the marginal
is tied freeness of the tuple, up to that reindexing.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_72_fragment_diagram_scheme -/
section
/-!
Once a structural arrow agrees with the given arrow on an isolating fragment, the fragment's
diagram and the anchored answer of a pulled-back query transport along the Galois witness.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

private theorem diagramEq_cast {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {α : Type u}
    {xs xs' : α → Occurrence K S (W.asSystem hμ X)}
    {ys ys' : α → Occurrence K S (W.asSystem hν Y)}
    (h : W.DiagramEq (X := X) (Y := Y) xs ys) (hx : xs = xs') (hy : ys = ys') :
    W.DiagramEq (X := X) (Y := Y) xs' ys' := by
  subst hx hy
  exact h

/-- The isolating fragment has the same diagram for `q` and for `qB` read along an arrow that
agrees with `f` on the fragment. -/
theorem infra_72_fragment_diagram_scheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (ψ : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hψ : W.permitted (X := A) (Y := B) ψ)
    (q : GaloisTypeRep K S W hν A) (qB : GaloisTypeRep K S W hμ B)
    (eB : q.idx ≃ qB.idx) {uIdx cIdx wι : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    (Wfrag : wι → Occurrence K S (W.asSystem hν A))
    (hagree : ∀ w, ψ.mapOcc (Wfrag w) = f.mapOcc (Wfrag w))
    (hq : q.ν = ν) (hB : qB.ν = ν)
    (hidx : #q.idx < ν) (hw : #wι < ν)
    (hExt : SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx)) :
    let q' := qB.restrict ψ hψ
    let e' : qB.idx ≃ uIdx ⊕ cIdx := eB.symm.trans e
    W.DiagramEq (X := q.host) (Y := q'.host)
      (alignJoint e (typeJoint (p := q) Wfrag))
      (alignJoint e' (typeJoint (p := q') Wfrag)) := by
  intro q' e'
  have hBidx : #qB.idx < ν := (Cardinal.mk_congr eB) ▸ hidx
  have hsum : #(qB.idx ⊕ wι) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hν) hBidx hw
  have h0 := General.isolation_diagram hW hq hB hExt Wfrag hsum
  let eqv : qB.idx ⊕ wι ≃ (uIdx ⊕ cIdx) ⊕ wι :=
    { toFun := fun
        | Sum.inl i => Sum.inl (e' i)
        | Sum.inr w => Sum.inr w
      invFun := fun
        | Sum.inl k => Sum.inl (e'.symm k)
        | Sum.inr w => Sum.inr w
      left_inv := by
        intro t
        cases t with
        | inl _ => simp
        | inr _ => rfl
      right_inv := by
        intro t
        cases t with
        | inl _ => simp
        | inr _ => rfl }
  have h1 := (W.diagram_reindex q.host (qB.restrict f hf).host eqv
    (alignJoint eB (typeJoint (p := q) Wfrag))
    (alignJoint (Equiv.refl qB.idx) (typeJoint (p := qB.restrict f hf) Wfrag))).mp h0
  have hL : (fun b => alignJoint eB (typeJoint (p := q) Wfrag) (eqv.symm b)) =
      alignJoint e (typeJoint (p := q) Wfrag) := by
    funext b
    cases b with
    | inl k =>
      change q.val (eB.symm (e'.symm k)) = q.val (e.symm k)
      have hkey : eB.symm (e'.symm k) = e.symm k := by
        dsimp [e']
        rw [Equiv.symm_apply_apply]
      rw [hkey]
    | inr _ => rfl
  have hRf : (fun b => alignJoint (Equiv.refl qB.idx)
        (typeJoint (p := qB.restrict f hf) Wfrag) (eqv.symm b)) =
      alignJoint e' (typeJoint (p := qB.restrict f hf) Wfrag) := by
    funext b
    cases b with
    | inl k =>
      change qB.val (e'.symm k) = qB.val (e'.symm k)
      rfl
    | inr _ => rfl
  have hRψ : alignJoint e' (typeJoint (p := qB.restrict f hf) Wfrag) =
      alignJoint e' (typeJoint (p := q') Wfrag) := by
    funext b
    cases b with
    | inl _ => rfl
    | inr w =>
      have hpt : ψ.onVertex (Wfrag w).1 (Wfrag w).2 = f.onVertex (Wfrag w).1 (Wfrag w).2 := by
        have h := hagree w
        obtain ⟨_, h⟩ := Sigma.mk.inj_iff.mp h
        exact eq_of_heq h
      change (⟨(Wfrag w).1, qB.incl.onVertex (Wfrag w).1 (f.onVertex (Wfrag w).1 (Wfrag w).2)⟩ :
          Occurrence K S (W.asSystem qB.hν qB.host)) =
        ⟨(Wfrag w).1, qB.incl.onVertex (Wfrag w).1 (ψ.onVertex (Wfrag w).1 (Wfrag w).2)⟩
      rw [hpt]
  exact diagramEq_cast h1 hL (hRf.trans hRψ)

/-- A list pulled back along an arrow that agrees with `f` on the approximation family is a
sequence-move of its image. -/
theorem infra_72_pulled_is_move {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (ψ : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hψ : W.permitted (X := A) (Y := B) ψ)
    {q : GaloisTypeRep K S W hν A} (seq : ApproximationSequence q) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z' : ι → Occurrence K S (W.asSystem hν A))
    (hfamily : ∀ i j, ψ.mapOcc (seq.family i j) = f.mapOcc (seq.family i j))
    (hZ : ∀ j, Z j = ψ.mapOcc (Z' j))
    (hαν : #(q.idx ⊕ ι) < ν) (hαμ : #(q.idx ⊕ ι) < μ) :
    General.infra_78_isMoveMixed f seq Z Z' := by
  intro i
  have h := W.diagram_preserved A B ψ hψ (seqJoint (seq.family i) Z') hαν hαμ
  have himg : (fun t => (⟨(seqJoint (seq.family i) Z' t).1,
      ψ.onVertex (seqJoint (seq.family i) Z' t).1 (seqJoint (seq.family i) Z' t).2⟩ :
      Occurrence K S (W.asSystem hμ B))) =
      seqJoint (fun j => f.mapOcc (seq.family i j)) Z := by
    funext t
    cases t with
    | inl j => exact hfamily i j
    | inr k => exact (hZ k).symm
  rw [himg] at h
  exact h

/-- A Galois match with the tuple read along `ψ` is the anchored answer on the image query. -/
theorem infra_72_anchored_of_same {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (ψ : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hψ : W.permitted (X := A) (Y := B) ψ)
    (q : GaloisTypeRep K S W hν A) (qB : GaloisTypeRep K S W hμ B)
    (eB : q.idx ≃ qB.idx) {uIdx cIdx ι : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    (Z' : ι → Occurrence K S (W.asSystem hν A))
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (hZ : ∀ j, Z j = ψ.mapOcc (Z' j))
    (hq : q.ν = ν) (hB : qB.ν = ν)
    (hidx : #(uIdx ⊕ cIdx) < ν) (hι : #ι < ν)
    (hSame : SameGaloisType q (qB.restrict ψ hψ) e (eB.symm.trans e)) :
    W.DiagramEq (X := q.host) (Y := qB.host)
      (typeJoint (p := q) Z')
      (infra_612_anchored eB qB.incl qB.val Z) := by
  let e' : qB.idx ≃ uIdx ⊕ cIdx := eB.symm.trans e
  let q' : GaloisTypeRep K S W hν A := qB.restrict ψ hψ
  have hsum : #((uIdx ⊕ cIdx) ⊕ ι) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hν) hidx hι
  have h0 := General.isolation_diagram hW hq hB hSame Z' hsum
  let eqv : (uIdx ⊕ cIdx) ⊕ ι ≃ q.idx ⊕ ι :=
    { toFun := fun
        | Sum.inl k => Sum.inl (e.symm k)
        | Sum.inr j => Sum.inr j
      invFun := fun
        | Sum.inl k => Sum.inl (e k)
        | Sum.inr j => Sum.inr j
      left_inv := by
        intro t
        cases t with
        | inl _ => simp
        | inr _ => rfl
      right_inv := by
        intro t
        cases t with
        | inl _ => simp
        | inr _ => rfl }
  have h1 := (W.diagram_reindex q.host q'.host eqv
    (alignJoint e (typeJoint (p := q) Z'))
    (alignJoint e' (typeJoint (p := q') Z'))).mp h0
  have hL : (fun b => alignJoint e (typeJoint (p := q) Z') (eqv.symm b)) =
      typeJoint (p := q) Z' := by
    funext b
    cases b with
    | inl k =>
      change q.val (e.symm (e k)) = q.val k
      rw [Equiv.symm_apply_apply]
    | inr _ => rfl
  have hkey (k : q.idx) : e'.symm (e k) = eB k := by
    dsimp [e']
    rw [Equiv.symm_apply_apply]
  have hR : (fun b => alignJoint e' (typeJoint (p := q') Z') (eqv.symm b)) =
      infra_612_anchored eB qB.incl qB.val Z := by
    funext b
    cases b with
    | inl k =>
      change qB.val (e'.symm (e k)) = qB.val (eB k)
      rw [hkey]
    | inr j =>
      have hrhs : infra_612_anchored eB qB.incl qB.val Z (Sum.inr j) =
          (⟨(Z j).1, qB.incl.onVertex (Z j).1 (Z j).2⟩ :
            Occurrence K S (W.asSystem qB.hν qB.host)) := rfl
      rw [hrhs, hZ j]
      rfl
  exact diagramEq_cast h1 hL hR

/-- A test in the source, moved along an arrow that agrees with `f` on an approximation
sequence, does not separate the two marginals. -/
theorem infra_72_marginal_test_agrees {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (ψ : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hψ : W.permitted (X := A) (Y := B) ψ)
    (q : GaloisTypeRep K S W hν A) (qB : GaloisTypeRep K S W hμ B)
    (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    (hMarg : General.IsTiedFreeMixed f (q.marginal e)
      (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx))
    (seq : ApproximationSequence (q.marginal e))
    (hfamily : ∀ i j, ψ.mapOcc (seq.family i j) = f.mapOcc (seq.family i j))
    {β : Type u} (Y : β → Occurrence K S (W.asSystem hν A))
    (hlong : seq.τ + ℵ₀ < #seq.κIndex) (hβτ : #β ≤ seq.τ) (hβν : #β < ν)
    (hαν : #(uIdx ⊕ β) < ν) (hαμ : #(uIdx ⊕ β) < μ) :
    let e' : qB.idx ≃ uIdx ⊕ cIdx := eB.symm.trans e
    let qu' := (qB.restrict ψ hψ).marginal e'
    W.DiagramEq (X := (q.marginal e).host) (Y := qu'.host)
      (alignJoint (Equiv.refl uIdx) (typeJoint (p := q.marginal e) Y))
      (alignJoint (Equiv.refl uIdx) (typeJoint (p := qu') Y)) := by
  intro e' qu'
  let Zimg : β → Occurrence K S (W.asSystem hμ B) := fun j => ψ.mapOcc (Y j)
  have hmove :=
    infra_72_pulled_is_move f ψ hψ seq Zimg Y hfamily (fun _ => rfl) hαν hαμ
  have hT := hMarg seq Zimg Y hlong hβτ hβν hmove
  have hAns :
      infra_612_anchored (Equiv.refl uIdx)
        (qB.marginal (eB.symm.trans e)).incl
        (qB.marginal (eB.symm.trans e)).val Zimg =
      typeJoint (p := qu') Y := by
    funext t
    cases t with
    | inl k =>
      change (qB.marginal (eB.symm.trans e)).val k = qu'.val k
      rfl
    | inr j =>
      change (⟨(Zimg j).1,
          (qB.marginal (eB.symm.trans e)).incl.onVertex (Zimg j).1 (Zimg j).2⟩ :
          Occurrence K S (W.asSystem qB.hν qB.host)) =
        ⟨(Y j).1, qu'.incl.onVertex (Y j).1 (Y j).2⟩
      rfl
  have hL : alignJoint (Equiv.refl uIdx) (typeJoint (p := q.marginal e) Y) =
      typeJoint (p := q.marginal e) Y := by
    funext t
    cases t <;> rfl
  have hR : alignJoint (Equiv.refl uIdx) (typeJoint (p := qu') Y) =
      typeJoint (p := qu') Y := by
    funext t
    cases t <;> rfl
  exact diagramEq_cast (diagramEq_cast hT rfl hAns) hL.symm hR.symm

/-- One sequence-move is answered by the anchored joint once the marginals match along an arrow
that agrees with `f` on the isolating fragment and on the approximation family. -/
theorem infra_72_tied_step_of_marginal {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (ψ : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hψ : W.permitted (X := A) (Y := B) ψ)
    (q : GaloisTypeRep K S W hν A) (qB : GaloisTypeRep K S W hμ B)
    (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    {wι : Type u} (Wfrag : wι → Occurrence K S (W.asSystem hν A))
    (hfrag : IsIsolatingFragment q e Wfrag)
    (hExt : SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx))
    (hq : q.ν = ν) (hB : qB.ν = ν) (hidx : #q.idx < ν) (hνμ : ν ≤ μ)
    (hψW : ∀ w, ψ.mapOcc (Wfrag w) = f.mapOcc (Wfrag w))
    (seq : ApproximationSequence q)
    (hψF : ∀ i j, ψ.mapOcc (seq.family i j) = f.mapOcc (seq.family i j))
    {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z' : ι → Occurrence K S (W.asSystem hν A))
    (hZ : ∀ j, Z j = ψ.mapOcc (Z' j))
    (Z0 : ι → Occurrence K S (W.asSystem hν A))
    (hmove : General.infra_78_isMoveMixed f seq Z Z0)
    (hlong : seq.τ + ℵ₀ < #seq.κIndex) (hιτ : #ι ≤ seq.τ) (hι : #ι < ν)
    (hMarg : SameGaloisType (q.marginal e)
      ((qB.restrict ψ hψ).marginal (eB.symm.trans e))
      (Equiv.refl uIdx) (Equiv.refl uIdx)) :
    W.DiagramEq (X := q.host) (Y := qB.host)
      (typeJoint (p := q) Z0)
      (infra_612_anchored eB qB.incl qB.val Z) := by
  let e' : qB.idx ≃ uIdx ⊕ cIdx := eB.symm.trans e
  let q' : GaloisTypeRep K S W hν A := qB.restrict ψ hψ
  have hFrag := infra_72_fragment_diagram_scheme W hW f hf ψ hψ q qB eB e Wfrag hψW
    hq hB hidx hfrag.1 hExt
  have hSame := hfrag.2 q' e' hB hMarg hFrag
  have huc : #(uIdx ⊕ cIdx) < ν := (Cardinal.mk_congr e) ▸ hidx
  have hAns := infra_72_anchored_of_same W hW ψ hψ q qB eB e Z' Z hZ hq hB huc hι hSame
  have hsum : #(q.idx ⊕ ι) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hν) hidx hι
  have hmove' := infra_72_pulled_is_move f ψ hψ seq Z Z' hψF hZ hsum (hsum.trans_le hνμ)
  have hκ : #ι + ℵ₀ < #seq.κIndex := (add_le_add hιτ le_rfl).trans_lt hlong
  have hAgree := infra_72_moves_agree_scheme f seq Z Z0 Z' hmove hmove' hιτ hκ
  exact W.diagram_trans q.host q.host qB.host _ _ _ hAgree hAns

end
end AEC
end

/-! ### From infra_72_marginal_sequence_long -/
section
/-!
On the testing tail an approximate retraction supplies an approximation sequence whose query
bound is the testing value of the tuple's length.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal


/-- The marginal, at a testing-tail level, has an approximation sequence long enough for
Theorem 6.6. -/
theorem infra_72_marginal_sequence_long {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hT : μ ∈ tail.T)
    {base : W.Object μ hμ} (q : GaloisTypeRep K S W hμ base)
    {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    (hq : q.ν = μ) (hidx : #q.idx < μ) :
    ∃ seq : ApproximationSequence (q.marginal e),
      tail.g (max (#uIdx) ℵ₀) ≤ seq.τ ∧ seq.τ + ℵ₀ < #seq.κIndex := by
  have infra_72_sequence_of_retraction {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
      {W : WorkingScheme K S} {R : Set Cardinal.{u}}
      (tail : Infra72TestingTail W R)
      {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hT : μ ∈ tail.T)
      {base : W.Object μ hμ} (q : GaloisTypeRep K S W hμ base)
      (hq : q.ν = μ) (hidx : #q.idx < μ) :
      ∃ seq : ApproximationSequence q,
        tail.g (max (#q.idx) ℵ₀) ≤ seq.τ ∧ seq.τ + ℵ₀ < #seq.κIndex := by
    rcases q with ⟨ν, hν, host, incl, hincl, idx, val⟩
    dsimp at hq ⊢
    subst ν
    let ρ : Cardinal.{u} := max (#idx) ℵ₀
    have hρ : ℵ₀ ≤ ρ := le_max_right _ _
    have hρμ : ρ < μ := max_lt hidx (tail.mem hT).2.1
    have hgle : ρ ≤ tail.g ρ := (tail.bound hν).2.1 ρ
    have hσμ : tail.g ρ < μ := (tail.mem hT).2.2 ρ hρ hρμ
    have hsucc : Order.succ (tail.g ρ) < μ := by
      obtain ⟨ℓ, -, hℓ, hℓμ⟩ := (tail.mem hT).1.2.2 (tail.g ρ) hσμ
      exact (Order.succ_le_of_lt hℓ).trans_lt hℓμ
    obtain ⟨R⟩ := tail.retract hT base host incl hincl
    obtain ⟨seq, hτ, hlong⟩ :=
      General.retractionSequence hincl val R (hρ.trans hgle) hsucc hidx
    exact ⟨seq, le_of_eq hτ.symm, hlong⟩
  have hu : #uIdx ≤ #q.idx :=
    Cardinal.mk_le_of_injective (f := fun k : uIdx => e.symm (Sum.inl k))
      (fun a b h => Sum.inl.inj (e.symm.injective h))
  exact infra_72_sequence_of_retraction tail hT (q.marginal e) hq (hu.trans_lt hidx)

end
end AEC
end

/-! ### From infra_72_differing_test -/
section
/-!
Two tuples over one base, at a testing-tail level, have the same Galois type once their joints
agree on every parameter list up to the testing bound. The bound is Theorem 6.6 applied to a
presentation of the base: the empty diagram supplies a structural isomorphism from that
presentation, and a same-level amalgam is a Galois type.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal

theorem infra_72_differing_test {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hT : μ ∈ tail.T)
    {base : W.Object μ hμ} (q q' : GaloisTypeRep K S W hμ base)
    {ι : Type u} (e : q.idx ≃ ι) (e' : q'.idx ≃ ι)
    (hq : q.ν = μ) (hq' : q'.ν = μ) (hι : #ι < μ)
    (hne : ¬ SameGaloisType q q' e e') :
    ∃ (β : Type u) (Z : β → Occurrence K S (W.asSystem hμ base)),
      #β ≤ tail.g (max (#ι) ℵ₀) ∧
      ¬ W.DiagramEq (X := q.host) (Y := q'.host)
        (alignJoint e (typeJoint (p := q) Z))
        (alignJoint e' (typeJoint (p := q') Z)) := by
  classical
  obtain ⟨ν, hlevel, host, incl, hincl, idx, val⟩ := q
  obtain ⟨ν', hlevel', host', incl', hincl', idx', val'⟩ := q'
  dsimp at hq hq' e e' hne ⊢
  subst ν
  subst ν'
  have hsame : hlevel = hlevel' := proof_irrel hlevel hlevel'
  subst hsame
  by_contra hagree
  push Not at hagree
  let ρ : Cardinal.{u} := max (#ι) ℵ₀
  have hρ : ℵ₀ ≤ ρ := le_max_right _ _
  have hρμ : ρ < μ := max_lt hι (tail.mem hT).2.1
  have hμC : μ ∈ tail.C.tail := (tail.mem hT).1
  have hμ0 : ℵ₀ < μ := (tail.mem hT).2.1
  have hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → tail.g σ < μ := (tail.mem hT).2.2
  have hμinf := W.eligible_infinite μ hlevel
  have := S.vertexFinite
  have hlabμ := tail.lab hT
  have hlab (v : S.Vertex) : #(tail.fs.Lab v) < μ :=
    (le_ciSup (f := fun v => #(tail.fs.Lab v)) (Set.finite_range _).bddAbove v).trans_lt hlabμ
  have hI := retWell_card hμinf
  haveI : Fact (IsPadded (RetWell μ)) := ⟨ret_padded _⟩
  haveI : Nonempty (RetWell μ) :=
    mk_ne_zero_iff.mp (by rw [hI]; exact (aleph0_pos.trans_le hμinf).ne')
  let G := tail.N.pres hlevel (RetWell μ) hI
  have hempty : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  obtain ⟨φ, hφ, -⟩ :=
    (W.diagram_iso G base (fun i : PEmpty.{u + 1} => i.elim) (fun i => i.elim) hempty).1
      (W.diagram_empty G base)
  have hφp : W.permitted (X := G) (Y := base) φ := W.structural_iso G base φ hφ
  let f0 := SystemArrow.comp φ incl
  let f1 := SystemArrow.comp φ incl'
  have hf0 := W.comp φ incl hφp hincl
  have hf1 := W.comp φ incl' hφp hincl'
  let d0 : ι → Occurrence K S (W.asSystem hlevel host) := fun i => val (e.symm i)
  let d1 : ι → Occurrence K S (W.asSystem hlevel host') := fun i => val' (e'.symm i)
  have htests : ∀ {β : Type u} (c : β → Occurrence K S (W.asSystem hlevel G)), #β ≤ tail.g ρ →
      W.DiagramEq (X := host) (Y := host')
        (Sum.elim (fun i => General.occMap f0 (c i)) d0)
        (Sum.elim (fun i => General.occMap f1 (c i)) d1) := by
    intro β c hc
    let Z : β → Occurrence K S (W.asSystem hlevel base) := fun j => General.occMap φ (c j)
    have hDE := hagree β Z hc
    let p : GaloisTypeRep K S W hlevel base := ⟨μ, hlevel, host, incl, hincl, idx, val⟩
    let p' : GaloisTypeRep K S W hlevel base := ⟨μ, hlevel, host', incl', hincl', idx', val'⟩
    have hL : alignJoint e (typeJoint (p := p) Z) =
        Sum.elim d0 (fun j => General.occMap f0 (c j)) := by
      funext t
      cases t with
      | inl i => rfl
      | inr j => rfl
    have hR : alignJoint e' (typeJoint (p := p') Z) =
        Sum.elim d1 (fun j => General.occMap f1 (c j)) := by
      funext t
      cases t with
      | inl i => rfl
      | inr j => rfl
    rw [hL, hR] at hDE
    exact (General.diagEq_sumComm d0 (fun j => General.occMap f0 (c j))
      d1 (fun j => General.occMap f1 (c j))).mp hDE
  obtain ⟨top, g0, g1, hg0, hg1, hbase, hd⟩ :=
    General.general_66_sufficiency hW tail.C hμC hμ0 hlab tail.N (tail.bound hlevel) hclosed hI
      f0 f1 hf0 hf1 hρ hρμ (le_max_left _ _) d0 d1 htests
  apply hne
  refine ⟨μ, hlevel, top, g0, g1, hg0, hg1, ?_, ?_⟩
  · intro v
    ext y
    obtain ⟨x, hx⟩ := (W.isStructIso_bijective G base φ hφ v).surjective y
    have hcomm := hbase v x
    change (g0.onVertex v) ((incl.onVertex v) ((φ.onVertex v) x)) =
      (g1.onVertex v) ((incl'.onVertex v) ((φ.onVertex v) x)) at hcomm
    rw [hx] at hcomm
    exact hcomm
  · intro i
    exact hd i

end
end AEC
end

/-! ### From infra_72_marginal_galois -/
section
/-!
On the testing tail, an arrow that agrees with `f` on a long approximation sequence of the
marginal preserves the marginal Galois type. A separating parameter list would be no longer
than that sequence, and tied freeness answers every such list by the same diagram.
-/


namespace AEC
section

universe u

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_72_tied_step_at_level -/
section
/-!
At one level the move isomorphism is built only after a testing-length approximation sequence
of the marginal has been included. Tied freeness on that sequence is the marginal Galois type,
and one sequence-move is then the anchored joint.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_72_tied_of_isolated_scheme_pos -/
section
/-!
Same-level Lemma 7.2 when the complementary coordinates are nonempty. The move isomorphism
is built on the testing tail, and the marginal Galois type along that arrow is
`infra_72_marginal_galois`.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal


end
end AEC
end

/-! ### From infra_72_tied_of_isolated_scheme -/
section
/-!
Same-level Lemma 7.2 for an arbitrary working scheme. A tuple isolated relative to its
marginal, whose marginal is a tied-free extension, is itself a tied-free extension.
An empty complementary index is the marginal. A nonempty one holds on the testing tail.
-/


namespace AEC
section

universe u

set_option linter.unusedVariables false

open FirstOrder Cardinal

theorem infra_72_tied_of_isolated_scheme {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K]
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
        (A : W.Object ν hν) (B : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f)
        (q : GaloisTypeRep K S W hν A) (qB : GaloisTypeRep K S W hμ B)
        (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
        ν = μ → ν ∈ T →
        #q.idx < ν → q.ν = ν → qB.ν = ν →
        IsRelativelyIsolated q e →
        SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
        AEC.General.IsTiedFreeMixed f (q.marginal e)
          (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx) →
        AEC.General.IsTiedFreeMixed f q qB eB := by
  have infra_72_tiedFree_of_marginal_empty {K : AbstractElementaryClass.{u}}
      {S : SystemShape.{u}} (W : WorkingScheme K S)
      {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
      {A : W.Object ν hν} {B : W.Object μ hμ}
      (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
      {q : GaloisTypeRep K S W hν A} {qB : GaloisTypeRep K S W hμ B}
      (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} [IsEmpty cIdx]
      (e : q.idx ≃ uIdx ⊕ cIdx) :
      AEC.General.IsTiedFreeMixed f (q.marginal e)
          (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx) →
        AEC.General.IsTiedFreeMixed f q qB eB := by
    classical
    intro hMarg
    unfold GaloisTypeRep.marginal at hMarg
    let φ : q.idx ≃ uIdx := e.trans (Equiv.sumEmpty uIdx cIdx)
    have hφ (k : uIdx) : φ.symm k = e.symm (Sum.inl k) := by
      simp [φ, Equiv.symm_trans_apply, Equiv.sumEmpty]
    intro seq ι Z Z0 hlong hιτ hιν hmove
    let qu : GaloisTypeRep K S W hν A :=
      { ν := q.ν, hν := q.hν, host := q.host, incl := q.incl, incl_arrow := q.incl_arrow,
        idx := uIdx, val := fun k => q.val (e.symm (Sum.inl k)) }
    let quB : GaloisTypeRep K S W hμ B :=
      { ν := qB.ν, hν := qB.hν, host := qB.host, incl := qB.incl, incl_arrow := qB.incl_arrow,
        idx := uIdx, val := fun k => qB.val ((eB.symm.trans e).symm (Sum.inl k)) }
    have hMarg' : AEC.General.IsTiedFreeMixed f qu quB (Equiv.refl uIdx) := by
      convert hMarg
    let pull (β : Type u) : q.idx ⊕ β ≃ uIdx ⊕ β :=
      { toFun
          | Sum.inl i => Sum.inl (φ i)
          | Sum.inr j => Sum.inr j
        invFun
          | Sum.inl k => Sum.inl (φ.symm k)
          | Sum.inr j => Sum.inr j
        left_inv := by
          intro t
          cases t with
          | inl i => simp [Equiv.symm_apply_apply]
          | inr _ => rfl
        right_inv := by
          intro t
          cases t with
          | inl k => simp [Equiv.apply_symm_apply]
          | inr _ => rfl }
    let familyM : seq.κIndex → uIdx → Occurrence K S (W.asSystem hν A) :=
      fun i k => seq.family i (φ.symm k)
    have hcard : #(seq.κIndex × uIdx) < ν := by
      rw [Cardinal.mk_congr (Equiv.prodCongr (Equiv.refl seq.κIndex) φ.symm)]
      exact seq.concat_bounded
    let seqM : ApproximationSequence qu :=
      { τ := seq.τ
        κIndex := seq.κIndex
        family := familyM
        concat_bounded := hcard
        few_exceptions := by
          intro β U hβ
          let ψβ := pull β
          have hbad : ∀ i,
              (¬ W.DiagramEq (X := qu.host) (Y := A)
                (typeJoint (p := qu) U) (seqJoint (familyM i) U)) ↔
              (¬ W.DiagramEq (X := q.host) (Y := A)
                (typeJoint (p := q) U) (seqJoint (seq.family i) U)) := by
            intro i
            have hL : typeJoint (p := qu) U = fun t => typeJoint (p := q) U (ψβ.symm t) := by
              funext t
              cases t with
              | inl k =>
                change q.val (e.symm (Sum.inl k)) = q.val (φ.symm k)
                rw [hφ]
              | inr _ => rfl
            have hR : seqJoint (familyM i) U =
                fun t => seqJoint (seq.family i) U (ψβ.symm t) := by
              funext t
              cases t with
              | inl k => rfl
              | inr _ => rfl
            have hre := W.diagram_reindex q.host A ψβ
              (typeJoint (p := q) U) (seqJoint (seq.family i) U)
            rw [← hL, ← hR] at hre
            exact (not_congr hre).symm
          have hset := congrArg (fun r : seq.κIndex → Prop => {i // r i})
            (funext fun i => propext (hbad i))
          exact hset.symm ▸ seq.few_exceptions U hβ }
    have hmoveM : AEC.General.infra_78_isMoveMixed f seqM Z Z0 := by
      intro i
      let ψ := pull ι
      have hL : seqJoint (seq.family i) Z0 = fun t => seqJoint (familyM i) Z0 (ψ t) := by
        funext t
        cases t with
        | inl k =>
          change seq.family i k = seq.family i (φ.symm (φ k))
          rw [Equiv.symm_apply_apply]
        | inr _ => rfl
      have hR :
          seqJoint (fun j => ⟨(seq.family i j).1,
              f.onVertex (seq.family i j).1 (seq.family i j).2⟩) Z =
          fun t => seqJoint (fun k => ⟨(familyM i k).1,
              f.onVertex (familyM i k).1 (familyM i k).2⟩) Z (ψ t) := by
        funext t
        cases t with
        | inl k =>
          change (⟨(seq.family i k).1, f.onVertex (seq.family i k).1 (seq.family i k).2⟩ :
              Occurrence K S (W.asSystem hμ B)) =
            ⟨(seq.family i (φ.symm (φ k))).1,
              f.onVertex (seq.family i (φ.symm (φ k))).1 (seq.family i (φ.symm (φ k))).2⟩
          rw [Equiv.symm_apply_apply]
        | inr _ => rfl
      have hD := (W.diagram_reindex A B ψ (seqJoint (seq.family i) Z0)
        (seqJoint (fun j => ⟨(seq.family i j).1,
          f.onVertex (seq.family i j).1 (seq.family i j).2⟩) Z)).mp (hmove i)
      have hLsym : (fun t => seqJoint (seq.family i) Z0 (ψ.symm t)) =
          seqJoint (familyM i) Z0 := by
        funext t
        simpa [Equiv.apply_symm_apply] using congrFun hL (ψ.symm t)
      have hRsym : (fun t => seqJoint (fun j => ⟨(seq.family i j).1,
          f.onVertex (seq.family i j).1 (seq.family i j).2⟩) Z (ψ.symm t)) =
          seqJoint (fun k => ⟨(familyM i k).1,
            f.onVertex (familyM i k).1 (familyM i k).2⟩) Z := by
        funext t
        simpa [Equiv.apply_symm_apply] using congrFun hR (ψ.symm t)
      rw [hLsym, hRsym] at hD
      have hfam : seqM.family i = familyM i := rfl
      simpa [hfam] using hD
    have hM := hMarg' seqM Z Z0 hlong hιτ hιν hmoveM
    let ψ := pull ι
    have hLJ : typeJoint (p := qu) Z0 = fun t => typeJoint (p := q) Z0 (ψ.symm t) := by
      funext t
      cases t with
      | inl k =>
        change q.val (e.symm (Sum.inl k)) = q.val (φ.symm k)
        rw [hφ]
      | inr _ => rfl
    have hRJ : AEC.infra_612_anchored (Equiv.refl uIdx) quB.incl quB.val Z =
        fun t => AEC.infra_612_anchored eB qB.incl qB.val Z (ψ.symm t) := by
      funext t
      cases t with
      | inl k =>
        change quB.val k = qB.val (eB (φ.symm k))
        change qB.val ((eB.symm.trans e).symm (Sum.inl k)) = qB.val (eB (φ.symm k))
        rw [show (eB.symm.trans e).symm (Sum.inl k) = eB (e.symm (Sum.inl k)) from rfl, hφ]
      | inr _ => rfl
    have hD := W.diagram_reindex q.host qB.host ψ (typeJoint (p := q) Z0)
      (AEC.infra_612_anchored eB qB.incl qB.val Z)
    rw [← hLJ, ← hRJ] at hD
    exact hD.mpr hM
  have infra_72_tied_step_at_level {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
      (W : WorkingScheme K S) (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
      (tail : Infra72TestingTail W R)
      {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hT : μ ∈ tail.T) {A B : W.Object μ hμ}
      (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
      (hf : W.permitted (X := A) (Y := B) f)
      (q : GaloisTypeRep K S W hμ A) (qB : GaloisTypeRep K S W hμ B)
      (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
      {wι : Type u} (Wfrag : wι → Occurrence K S (W.asSystem hμ A))
      (hfrag : IsIsolatingFragment q e Wfrag)
      (hExt : SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx))
      (hq : q.ν = μ) (hB : qB.ν = μ) (hidx : #q.idx < μ)
      (seq : ApproximationSequence q)
      {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hμ B))
      (Z0 : ι → Occurrence K S (W.asSystem hμ A))
      (hmove : General.infra_78_isMoveMixed f seq Z Z0)
      (hlong : seq.τ + ℵ₀ < #seq.κIndex) (hιτ : #ι ≤ seq.τ) (hι : #ι < μ)
      (hTied : General.IsTiedFreeMixed f (q.marginal e)
        (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx)) :
      W.DiagramEq (X := q.host) (Y := qB.host)
        (typeJoint (p := q) Z0)
        (infra_612_anchored eB qB.incl qB.val Z) := by
    have infra_72_move_iso_scheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
        (W : WorkingScheme K S) (hW : IsWorkingPackage W)
        {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
        (hf : W.permitted (X := A) (Y := B) f)
        {α ι : Type u}
        (xs : α → Occurrence K S (W.asSystem hμ A))
        (Z : ι → Occurrence K S (W.asSystem hμ B))
        (hα : #α < μ) (hι : #ι < μ) :
        ∃ (Z' : ι → Occurrence K S (W.asSystem hμ A))
          (ψ : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B)),
          W.IsStructIso (X := A) (Y := B) ψ ∧
          (∀ a, ψ.mapOcc (xs a) = f.mapOcc (xs a)) ∧
          ∀ j, Z j = ψ.mapOcc (Z' j) := by
      classical
      let base : α → Occurrence K S (W.asSystem hμ B) := fun a => f.mapOcc (xs a)
      let ext : α ⊕ ι → Occurrence K S (W.asSystem hμ B) := Sum.elim base Z
      have hEqPush : W.DiagramEq (X := A) (Y := B) xs base := by
        have h := W.diagram_preserved A B f hf xs hα hα
        have he : (fun a => (⟨(xs a).1, f.onVertex (xs a).1 (xs a).2⟩ :
            Occurrence K S (W.asSystem hμ B))) = base := funext fun _ => rfl
        rw [he] at h
        exact h
      obtain ⟨zs, hzs, hD⟩ :=
        realize_extension_in_object W hW A B xs base ext hα hι (fun _ => rfl) hEqPush
      have hsum : #(α ⊕ ι) < μ := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hα hι
      obtain ⟨ψ, hψ, hmatch⟩ := (W.diagram_iso A B zs ext hsum).mp hD
      refine ⟨fun j => zs (Sum.inr j), ψ, hψ, fun a => ?_, fun j => ?_⟩
      · have h := (hmatch (Sum.inl a)).symm
        have hbase : ext (Sum.inl a) = f.mapOcc (xs a) := rfl
        rw [hbase] at h
        change ψ.mapOcc (zs (Sum.inl a)) = f.mapOcc (xs a) at h
        rw [hzs a] at h
        exact h
      · have h := hmatch (Sum.inr j)
        have hZ : ext (Sum.inr j) = Z j := rfl
        rw [hZ] at h
        change Z j = ψ.mapOcc (zs (Sum.inr j)) at h
        exact h
    have infra_72_marginal_galois {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
        {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
        (tail : Infra72TestingTail W R)
        {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hT : μ ∈ tail.T)
        {A B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
        (ψ : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
        (hψ : W.permitted (X := A) (Y := B) ψ)
        (q : GaloisTypeRep K S W hμ A) (qB : GaloisTypeRep K S W hμ B)
        (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
        (hTied : General.IsTiedFreeMixed f (q.marginal e)
          (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx))
        (hq : q.ν = μ) (hB : qB.ν = μ) (hidx : #q.idx < μ)
        (seq : ApproximationSequence (q.marginal e))
        (hfamily : ∀ i j, ψ.mapOcc (seq.family i j) = f.mapOcc (seq.family i j))
        (hτ : tail.g (max (#uIdx) ℵ₀) ≤ seq.τ)
        (hlong : seq.τ + ℵ₀ < #seq.κIndex) :
        SameGaloisType (q.marginal e)
          ((qB.restrict ψ hψ).marginal (eB.symm.trans e))
          (Equiv.refl uIdx) (Equiv.refl uIdx) := by
      by_contra hneq
      have hu : #uIdx ≤ #q.idx :=
        Cardinal.mk_le_of_injective (f := fun k : uIdx => e.symm (Sum.inl k))
          (fun a b h => Sum.inl.inj (e.symm.injective h))
      have huμ : #uIdx < μ := hu.trans_lt hidx
      let ρ : Cardinal.{u} := max (#uIdx) ℵ₀
      have hρ : ℵ₀ ≤ ρ := le_max_right _ _
      have hρμ : ρ < μ := max_lt huμ (tail.mem hT).2.1
      have hσμ : tail.g ρ < μ := (tail.mem hT).2.2 ρ hρ hρμ
      obtain ⟨β, Y, hβ, hnot⟩ :=
        infra_72_differing_test hW tail hT (q.marginal e)
          ((qB.restrict ψ hψ).marginal (eB.symm.trans e))
          (Equiv.refl uIdx) (Equiv.refl uIdx) hq hB huμ hneq
      apply hnot
      have hβτ : #β ≤ seq.τ := hβ.trans hτ
      have hβμ : #β < μ := hβ.trans_lt hσμ
      have hsum : #(uIdx ⊕ β) < μ := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) huμ hβμ
      exact infra_72_marginal_test_agrees f ψ hψ q qB eB e hTied seq hfamily Y
        hlong hβτ hβμ hsum hsum
    obtain ⟨seqU, hτU, hlongU⟩ :=
      infra_72_marginal_sequence_long tail hT q e hq hidx
    let xs : wι ⊕ ((seq.κIndex × q.idx) ⊕ (seqU.κIndex × uIdx)) →
        Occurrence K S (W.asSystem hμ A) :=
      Sum.elim Wfrag
        (Sum.elim (fun p => seq.family p.1 p.2) (fun p => seqU.family p.1 p.2))
    have hxs : #(wι ⊕ ((seq.κIndex × q.idx) ⊕ (seqU.κIndex × uIdx))) < μ := by
      rw [Cardinal.mk_sum, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
        Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hfrag.1
        (Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) seq.concat_bounded seqU.concat_bounded)
    obtain ⟨Z', ψ, hiso, hagree, hZ⟩ := infra_72_move_iso_scheme W hW f hf xs Z hxs hι
    have hψW : ∀ w, ψ.mapOcc (Wfrag w) = f.mapOcc (Wfrag w) :=
      fun w => hagree (Sum.inl w)
    have hψF : ∀ i j, ψ.mapOcc (seq.family i j) = f.mapOcc (seq.family i j) :=
      fun i j => hagree (Sum.inr (Sum.inl (i, j)))
    have hψU : ∀ i j, ψ.mapOcc (seqU.family i j) = f.mapOcc (seqU.family i j) :=
      fun i j => hagree (Sum.inr (Sum.inr (i, j)))
    have hψ : W.permitted (X := A) (Y := B) ψ := W.structural_iso A B ψ hiso
    have hMarg :=
      infra_72_marginal_galois hW tail hT f ψ hψ q qB eB e hTied hq hB hidx seqU hψU hτU hlongU
    exact infra_72_tied_step_of_marginal W hW f hf ψ hψ q qB eB e Wfrag hfrag hExt
      hq hB hidx le_rfl hψW seq hψF Z Z' hZ Z0 hmove hlong hιτ hι hMarg
  have infra_72_tied_of_isolated_scheme_pos {K : AbstractElementaryClass.{u}}
      {S : SystemShape.{u}} [CategoricalInUnboundedlyMany K]
      (W : WorkingScheme K S) (hW : IsWorkingPackage W)
      (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
      ∃ T, ∃ _hT : EligibleSubclass R T,
        ∀ {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
          (A : W.Object ν hν) (B : W.Object μ hμ)
          (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
          (hf : W.permitted (X := A) (Y := B) f)
          (q : GaloisTypeRep K S W hν A) (qB : GaloisTypeRep K S W hμ B)
          (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx),
          ν = μ → ν ∈ T →
          #q.idx < ν → q.ν = ν → qB.ν = ν → Nonempty cIdx →
          IsRelativelyIsolated q e →
          SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
          AEC.General.IsTiedFreeMixed f (q.marginal e)
            (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx) →
          AEC.General.IsTiedFreeMixed f q qB eB := by
    obtain ⟨tail⟩ := infra_72_testing_tail W hW R hR
    refine ⟨tail.T, tail.subclass, ?_⟩
    intro ν μ hν hμ A B f hf q qB eB uIdx cIdx e hlev hmem hidx hq hB _hne hIso hExt hTied
    subst hlev
    have hμν : hμ = hν := proof_irrel hμ hν
    subst hμν
    intro seq ι Z Z0 hlong hιτ hιμ hmove
    obtain ⟨wι, Wfrag, hfrag⟩ := IsIsolatingFragment.of_relativelyIsolated hIso
    exact infra_72_tied_step_at_level W hW tail hmem f hf q qB eB e Wfrag hfrag hExt
      hq hB hidx seq Z Z0 hmove hlong hιτ hιμ hTied
  obtain ⟨T, hE, hpos⟩ := infra_72_tied_of_isolated_scheme_pos W hW R hR
  refine ⟨T, hE, ?_⟩
  intro ν μ hν hμ A B f hf q qB eB uIdx cIdx e hlev hmem hidx hq hB hIso hExt hMarg
  by_cases hEmpty : IsEmpty cIdx
  · haveI : IsEmpty cIdx := hEmpty
    exact infra_72_tiedFree_of_marginal_empty W f eB e hMarg
  · exact hpos A B f hf q qB eB e hlev hmem hidx hq hB (not_isEmpty_iff.mp hEmpty)
      hIso hExt hMarg

end
end AEC
end
