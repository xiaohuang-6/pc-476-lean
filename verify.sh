#!/usr/bin/env bash
set -euo pipefail

# Reproduce the official PC-000476 V1 Lean verification check.
# Expects the Physics Commons PC-000476 task verifier check.py path as $1
# (or uses the standard /workspace/verifier/check.py if present).
CHECK_PY="${1:-/workspace/verifier/check.py}"
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
python3 "$CHECK_PY" "$SCRIPT_DIR/submission"
