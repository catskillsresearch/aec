# Shared paths for the AEC document build.
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BUILD="${ROOT}/.build/aec"

export ARXIV_ROOT_MD="${ROOT}/aec.md"
export ARXIV_MD="${BUILD}/flatten.md"
export ARXIV_WITH_CODE="${BUILD}/with_code.md"
export ARXIV_TEX="${ROOT}/aec.tex"
export TEXINPUTS="${ROOT}//:${TEXINPUTS:-}"
