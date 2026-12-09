Same repo and rules (~/Desktop/aec on main; scratch/NEXT-PROMPT.md METHOD). `git pull --ff-only origin main`; HEAD should be cdd066e0. FIRST save this whole prompt to scratch/NEXT-PROMPT-84.md and commit it with the stub commit, so the strip steps aren't lost again.

STUB COMMIT (batch; labels as given):

(1) TAIL ORDER: REPAIR OF STUB DECOMPOSITION. aec.tex 3401 "Let ν < µ be sufficiently closed levels where Lemma 8.3 holds"; 3420 "Close ν under the testing and placement costs".
 - infra_84_ready_subclass: ∃ E, EligibleSubclass W.eligible E ∧ ∀ ν ∈ E, Infra84Ready-at-ν (and Infra84Ready for every pair ν < µ in E). Ready must hold at EVERY level of E, not just on a tail inside it.
 - It goes through infra_72s_ret_subclass: retAmalgamationTail's levelwise conclusion holds on an EligibleSubclass. Build it from general_proposition_6_15 / general_tail_closed_under via the new infra_general_tail_closed_under_subclass. Check (read-only, note in HOLES-NOTES) whether retAmalgamationTail's T is literally that testingClosed set cut by T5. If so, this is a corollary. Keep retAmalgamationTail's statement unchanged.
 - It also goes through the mixed clause's tail (infra_72s_tied_of_isolated_mixed) and the strip and Cor 6.7 subclasses: check whether each is, or can be cut to, an EligibleSubclass by the same lemma.
 - Restate infra_84_tail as: ∃ D : Lemma83Data W P built by infra_83_values_general with R := E, so D.T ⊆ E, and Infra84Ready on D.T. Thread this D through lemma_8_4's assembly in place of an arbitrary D. Frame-level statements that take D as a parameter stay as they are; only the top-level choice changes.
 If one of the pieces is only a Tail and can't be made an EligibleSubclass, stop, write which one and its construction in HOLES-NOTES, and report.

(2) FREE-LIFT TRANSPORT: internal lemmas, not paper statements. Put them in the file or section where IsFreeLift is defined (`grep -rn "def IsFreeLift" AEC`):
 - infra_freeLift_congr_src: IsFreeLift p q f hf e and SameGaloisType p p' e' give IsFreeLift p' q f hf (e'.symm.trans e), transporting the approximation sequence along the type equality.
 - infra_freeLift_congr_tgt: the same on the q side (q ~ q' over B, with the same arrow).
 Each must conclude strictly less than joint_U_marg. Then joint_U_marg = MarkedPair.realizes + StationaryPrescription.along + Infra84Built.hfree + these two. Treat joint_C_marg the same way with General.IsTiedFreeMixed; add the mixed analogues only if they're needed.

Full checks; commit "Lemma 8.4: ready subclass before Lemma 8.3; free-lift transport (stubs)"; push.

FILLS, one per commit, board order: infra_72s_ret_subclass, infra_84_ready_subclass, infra_84_tail, infra_freeLift_congr_src, infra_freeLift_congr_tgt, joint_U_marg, joint_C_marg, joint_U (general 7.2 at ν, or the diagonal), joint_C (mixed), joint_params, joint_T, joint_Tprime.

THEN THE STRIP (only if context remains). INTERPRETATION of 3407 "The base presentation of the pair template is a natural term presentation into the already working scheme C. The presentation-invariant universal-strip result ..." and 3421 "All padded-order repetitions here concern the horizontal top presentation as a functor into C. Its extension to padded orders uses chain closure of C".
 (s1) Generalise NaturalPresentation (General615.lean:99) and the universal-strip proof over an arbitrary term template Tm : TermTemplate K S with fs : Tm.FiniteSupport, replacing W.template / W.template.onOrder. Keep the W.template versions as instances with unchanged names and statements. If the proof needs Adm only for J and J ⊕ strip, take those as hypotheses instead of adm_padded.
 (s2) infra_84_base_template: D.template restricted to the inl vertices, as a TermTemplate K S with FiniteSupport.
 (s3) infra_84_base_pres: a NaturalPresentation of (s2) with pres I := (D.val I).X, e := D.eX, edges from D.hpres, and arrows from D's arrow clause (onX).
 (s4) Restate built_embed through (s1)+(s3); fill built_embed and infra_84_built.
 If (s1) needs a W.template-specific property, stop and write the exact lemma and line in HOLES-NOTES.
Finally: axioms_check on infra_84_layout_type_general, infra_84_determine_general and lemma_8_4.

If a stub turns out false or unprovable as stated, restore sorry, write the exact statement and why in HOLES-NOTES, and continue with the next independent stub.
For each fill: no sorryAx for that node, delete its todo/ file. CHECKS before every commit: full `lake build` (0 errors, only sorry warnings), `python3 scripts/axioms_check.py`, `python3 scripts/build_holes.py`, `python3 scripts/check_board.py` 0 problems. `grep -rn` (no ripgrep). Equiv round-trips by simp lemmas, reindexing by congrArg on whole terms, never rfl. No axioms, no hypotheses beyond the paper's, no force-push, no amend, don't hand-edit statusChanges, don't touch references.bib, scripts/aec_model_cards.py, scratch/todo-gen, scratch/tg2, scratch/wtreg; don't change Section 9+ statements.
Finish with "### Handoff (date, after <hash>)" in HOLES-NOTES.md (commits, sorry count, done count, next leaf), then `git log -1` and confirm it is on origin/main.
