#!/usr/bin/env bash
# Fetch prebuilt dependency outputs so that `lake build` compiles only PlasmaLean:
#   1. Mathlib from the Mathlib cache (`lake exe cache get`);
#   2. TauCeti from the trusted Lake cache configured by the pinned TauCeti package.
# Pass --mappings-only to defer individual TauCeti downloads until Lake needs them.
# Usage: scripts/get_cache.sh [--mappings-only]   (extra arguments go to `lake cache get`)
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"
lake exe cache get
lake cache get --package=TauCeti "$@"
