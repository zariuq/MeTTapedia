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

echo "✅ Version pins verified:"
echo "   - Lean: v4.36.0"
echo "   - mathlib: v4.36.0"
