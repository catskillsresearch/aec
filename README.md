[![Lean 4](https://img.shields.io/github/actions/workflow/status/catskillsresearch/aec/build.yml?label=Lean%204)](https://github.com/catskillsresearch/aec/actions/workflows/build.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25311689.svg)](https://doi.org/10.5281/zenodo.25311689)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000069.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000069)
[![Hexagon Math 2612.03088v1](https://img.shields.io/badge/Hexagon_Math-2612.03088v1-7c3aed.svg)](https://hexagonmath.org/2612.03088v1)

# Lean formalization of OpenAI English proof of AEC eventual categoricity
This is a Lean 4 formalization, carried out with AI assistance, of the English text of the OpenAI preprint [Eventual categoricity for abstract elementary classes (September 24, 2026)](https://raw.githubusercontent.com/openai/math/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Eventual-Categoricity-for-Abstract-Elementary-Classes-September-24-2026/paper.pdf), whose abstract reads:

"We prove Shelah's eventual categoricity conjecture for abstract elementary classes in ZFC. For each infinite bound on the Löwenheim–Skolem number there is a uniform threshold such that categoricity in any one cardinal at or above that threshold implies categoricity in every cardinal at or above the same threshold."

The formalization is complete. The uniform eventual categoricity theorem (Theorem 1.2), its qualitative form (Theorem 1.3) and the numbered definitions, lemmas, propositions, claims and theorems on which their proofs rest are stated and proved in Lean 4 on top of Mathlib (Theorem 9.3 in the restricted form that the later results use, and the results of Section 13, which the Lean proofs do not use, in narrower forms; see the introduction), with no sorry and no axiom beyond Classical.choice, Quot.sound, propext. The development has 1,390 Lean files, 8,148 declarations and 233,430 lines; lake build finishes with no errors and no warnings.

No counterexample to a theorem of the paper, read with the paper's standing hypotheses and conventions, was found. Several formal statements as first written turned out to be over-general and were refuted in Lean; they are kept as audit theorems (Appendix sec:audit) and the statements were brought back to the text. The system-level reversal step of Proposition 11.7, which the text gives only by reference to Section 3, was written out as new formalization, and three steps of the English proofs of Claims 11.11 and 11.12 were repaired. Every workaround and divergence from the text is itemized in the introduction.

The reference text is the author's original LaTeX source of the preprint, which this writeup quotes verbatim, piece by piece, each followed by an AI-generated mathematical-English translation of the Lean code that verifies it and by that code itself. OpenAI and the authors of the preprint did not participate in, review or endorse this formalization.
