"""Model-card registry for the AEC PDF acknowledgements (section 15.1)."""

from __future__ import annotations

import re
from dataclasses import dataclass

DEFAULT_REPO_URL = "https://github.com/catskillsresearch/aec"

TOOL_BULLETS_BEGIN = "<!-- AI_MODEL_TOOL_BULLETS -->"
TOOL_BULLETS_END = "<!-- /AI_MODEL_TOOL_BULLETS -->"
REFERENCES_BEGIN = "<!-- AI_MODEL_REFERENCES -->"
REFERENCES_END = "<!-- /AI_MODEL_REFERENCES -->"


def _replace_between(text: str, begin: str, end: str, body: str) -> str:
    start = text.index(begin)
    stop = text.index(end, start)
    stop_end = stop + len(end)
    inner_start = start + len(begin)
    if inner_start < stop and text[inner_start : inner_start + 1] == "\n":
        inner_start += 1
    if inner_start < stop and text[stop - 1 : stop] == "\n":
        stop -= 1
    if body:
        return text[:start] + begin + "\n" + body + "\n" + end + text[stop_end:]
    return text[:start] + begin + "\n" + end + text[stop_end:]


@dataclass(frozen=True)
class ModelCard:
    label: str
    cite_key: str
    tool_note: str
    bib_entry_type: str
    bib_fields: dict[str, str]


MODEL_CARDS: tuple[ModelCard, ...] = (
    ModelCard(
        label="Cursor Composer 2.5",
        cite_key="Cmp25",
        tool_note=(
            "editing and build tooling in Cursor, medium proof obligations where the "
            "strategy was already fixed, and maintenance of the markdown-to-TeX pipeline "
            "(`composer-2.5`)."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{Anysphere, Inc.}",
            "title": "Composer 2.5",
            "howpublished": (
                "Model announcement and documentation, "
                "\\url{https://cursor.com/blog/composer-2-5}; "
                "model card as integrated in Cursor, "
                "\\url{https://cursor.com/docs/models}"
            ),
            "year": "2026",
            "note": "accessed 2026",
        },
    ),
    ModelCard(
        label="Cursor Grok 4.7",
        cite_key="Grk47",
        tool_note=(
            "primary agent model for this formalization: Lean 4 proof development, "
            "English proof notes aligned with the OpenAI paper, dependency-ordered "
            "module wiring under `AEC/`, and constructivity checks. Used via the "
            "Cursor agent environment."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "xAI and {Anysphere, Inc.}",
            "title": "Grok 4.7",
            "howpublished": (
                "Model documentation, \\url{https://docs.x.ai/docs/models}; "
                "Cursor model catalog, \\url{https://cursor.com/docs/models}"
            ),
            "year": "2026",
            "note": "accessed 2026",
        },
    ),
    ModelCard(
        label="Google Gemini 4 Argon",
        cite_key="G4Argon26",
        tool_note=(
            "agent-model runs via Cursor's third-party pool for interactive Lean 4 work, "
            "English proof alignment, and medium-complexity refactors (`gemini-4-argon`)."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{{Google}}",
            "title": "Gemini 4 Argon",
            "howpublished": (
                "Model documentation, \\url{https://aistudio.google.com/learn}; "
                "Cursor model catalog, \\url{https://cursor.com/docs/models}"
            ),
            "year": "2026",
            "note": "accessed 2026",
        },
    ),
    ModelCard(
        label="Google Gemini 4 Carbon",
        cite_key="G4Carbon26",
        tool_note=(
            "deeper multi-step proof and audit passes via Cursor when tasks need extended "
            "reasoning across many modules (`gemini-4-carbon`)."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{{Google}}",
            "title": "Gemini 4 Carbon",
            "howpublished": (
                "Developer guide, \\url{https://aistudio.google.com/learn/gemini-4-carbon-developer-guide}; "
                "Cursor model catalog, \\url{https://cursor.com/docs/models}"
            ),
            "year": "2026",
            "note": "accessed 2026",
        },
    ),
    ModelCard(
        label="Google Gemini 4 Neon",
        cite_key="G4Neon26",
        tool_note=(
            "default high-throughput agent model in Cursor for everyday Lean edits, board "
            "updates, and tool-heavy proof scaffolding (`gemini-4-neon`)."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{{Google}}",
            "title": "Gemini 4 Neon",
            "howpublished": (
                "Model documentation, \\url{https://aistudio.google.com/docs/models/gemini-4-neon}; "
                "Cursor model catalog, \\url{https://cursor.com/docs/models}"
            ),
            "year": "2026",
            "note": "accessed 2026",
        },
    ),
    ModelCard(
        label="Grok Bot",
        cite_key="GrokBot26",
        tool_note=(
            "autonomous Lean 4 proof and statement-audit runs on its own computer "
            "(November 2026): closing Section 7 tied-freeness tips, honest restatements "
            "of false or vacuous statements with sorry-free counterexamples in "
            "`AEC/Audit/`, and holes-board synchronization."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{SpaceXAI}",
            "title": "Grok Bot",
            "howpublished": "AI assistant",
            "year": "2026",
            "note": (
                "Used November 2026 for the Lean 4 formalization at "
                "\\url{https://github.com/catskillsresearch/aec}"
            ),
        },
    ),
    ModelCard(
        label="GitHub Copilot Fusion",
        cite_key="CopilotFusion26",
        tool_note=(
            "AI coding assistance through GitHub Copilot Fusion in VS Code for Lean 4 proof "
            "development and repository maintenance. Fusion is a model-selection workflow, "
            "not a standalone model; available underlying models depend on Copilot policies."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{GitHub}",
            "title": "Supported AI models in GitHub Copilot",
            "howpublished": (
                "GitHub Docs, "
                "\\url{https://docs.github.com/en/copilot/reference/ai-models/supported-models}"
            ),
            "year": "2026",
            "note": "Documentation on Copilot Fusion model selection, accessed 2026",
        },
    ),
    ModelCard(
        label="OpenAI GPT-6 Luna",
        cite_key="GPT6Luna26",
        tool_note=(
            "underlying model used through GitHub Copilot Fusion in VS Code for Lean 4 "
            "proof development and repository maintenance. Model availability depends "
            "on Copilot policies."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{OpenAI}",
            "title": "GPT-6 Luna",
            "howpublished": (
                "Supported AI models in GitHub Copilot, "
                "\\url{https://docs.github.com/en/copilot/reference/ai-models/supported-models}"
            ),
            "year": "2026",
            "note": "Listed as an OpenAI model available in GitHub Copilot; accessed 2026",
        },
    ),
)

ACKNOWLEDGMENTS_MARKDOWN = r"""## Acknowledgments

### AI-assisted development

The human author retains sole responsibility for the mathematical content, the choice of
formalization route, and every formal claim in this work. Following standard publisher practice
(e.g., COPE guidance on authorship and AI tools \cite{COPE24}), **no large language model is listed
as a co-author** — authorship implies an accountability that automated systems cannot bear.

We gratefully acknowledge assistance from the following tools in this revision
(auto-generated from `scripts/aec_model_cards.py` when building `aec.tex`):

<!-- AI_MODEL_TOOL_BULLETS -->
<!-- /AI_MODEL_TOOL_BULLETS -->

All definitions, constructivity audits, and final prose were reviewed by the human author, who takes
full responsibility for them.

### Artifact availability and reproducibility

The Lean development and this PDF source live in the GitHub repository
\cite{AecRepo} (\url{""" + DEFAULT_REPO_URL + r"""}). Build locally:

```bash
lake exe cache get
lake build AEC
```

Rebuild the PDF from the note tree rooted at `aec.md`:

```bash
bash scripts/build_aec_pdf.sh
```

"""


def render_tool_bullets() -> str:
    return "\n".join(
        f"- **{card.label}** \\cite{{{card.cite_key}}} — {card.tool_note}"
        for card in MODEL_CARDS
    )


def render_model_bibtex() -> str:
    blocks: list[str] = []
    for card in MODEL_CARDS:
        lines = [f"@{card.bib_entry_type}{{{card.cite_key},"]
        for key, value in card.bib_fields.items():
            lines.append(f"  {key} = {{{value}}},")
        lines.append("}")
        blocks.append("\n".join(lines))
    return "\n\n".join(blocks)


def inject_acknowledgments(text: str) -> str:
    if re.search(r"^##\s+Acknowledgments\s*$", text, re.MULTILINE):
        return text
    m = re.search(r"^##\s+References\s*$", text, re.MULTILINE)
    if not m:
        raise RuntimeError(
            "missing ## References in narrative; needed to place Acknowledgments before it"
        )
    return text[: m.start()] + ACKNOWLEDGMENTS_MARKDOWN + "\n" + text[m.start() :]


def inject_model_cards(text: str) -> str:
    text = inject_acknowledgments(text)
    if TOOL_BULLETS_BEGIN not in text:
        raise RuntimeError(
            f"missing {TOOL_BULLETS_BEGIN} after Acknowledgments injection"
        )
    text = _replace_between(text, TOOL_BULLETS_BEGIN, TOOL_BULLETS_END, render_tool_bullets())
    if REFERENCES_BEGIN in text and REFERENCES_END in text:
        text = _replace_between(text, REFERENCES_BEGIN, REFERENCES_END, "")
    return text
