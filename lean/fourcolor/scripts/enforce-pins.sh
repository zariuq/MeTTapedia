#!/usr/bin/env bash
set -euo pipefail

echo "Checking version pins..."

# Ensure lakefile.toml has the pinned mathlib rev
if ! grep -q 'rev = "v4.36.0"' lakefile.toml; then
  echo "❌ mathlib not pinned to approved rev v4.36.0"
  echo "   Current lakefile.toml mathlib config:"
  grep -A 2 'name = "mathlib"' lakefile.toml || echo "   (mathlib section not found)"
  exit 1
fi

# Ensure lean-toolchain is 4.36.0
if ! grep -q 'leanprover/lean4:v4.36.0' lean-toolchain; then
  echo "❌ lean-toolchain not pinned to v4.36.0"
  echo "   Current lean-toolchain:"
  cat lean-toolchain
  exit 1
fi

python3 - <<'PY'
import json
import tomllib
from pathlib import Path

manifest = json.loads(Path("lake-manifest.json").read_text())
config = tomllib.loads(Path("lakefile.toml").read_text())
resolved = {package["name"]: package["rev"] for package in manifest["packages"] if package["type"] == "git"}
hammer = next(dependency["rev"] for dependency in config["require"] if dependency["name"] == "Hammer")
for name, revision in {
    "mathlib": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
    "Hammer": hammer,
}.items():
    if resolved.get(name) != revision:
        raise SystemExit(f"lake-manifest.json has a stale {name} revision")
PY

echo "✅ Version pins verified:"
echo "   - Lean: v4.36.0"
echo "   - mathlib: v4.36.0"
