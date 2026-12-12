#!/usr/bin/env bash
set -euo pipefail

script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)

with_leatta=0
for argument in "$@"; do
  case "$argument" in
    --with-leatta) with_leatta=1 ;;
    *)
      echo "unknown argument: $argument" >&2
      echo "usage: $0 [--with-leatta]" >&2
      exit 2
      ;;
  esac
done

clone_or_sync_repo() {
  local rel_path=$1
  local branch=$2
  local pinned_rev=$3
  local work_branch=$4
  local origin_url=$5
  local upstream_url=${6:-}
  local replay_mode=${7:---verify}
  local dest="$script_dir/$rel_path"
  local cloned_now=0

  if [ -e "$dest" ]; then
    echo "skip $rel_path: already exists"
    return
  else
    mkdir -p "$(dirname "$dest")"
    git clone --no-checkout --branch "$branch" "$origin_url" "$dest"
    cloned_now=1
    echo "cloned $rel_path"
  fi

  git -C "$dest" remote set-url origin "$origin_url"

  if [ -n "$upstream_url" ] && git -C "$dest" remote get-url upstream >/dev/null 2>&1; then
    git -C "$dest" remote set-url upstream "$upstream_url"
  elif [ -n "$upstream_url" ]; then
    git -C "$dest" remote add upstream "$upstream_url"
  fi

  if [ -n "$pinned_rev" ] && [ "$cloned_now" -eq 1 ]; then
    if ! git -C "$dest" cat-file -e "${pinned_rev}^{commit}" 2>/dev/null; then
      git -C "$dest" fetch origin "$pinned_rev" || true
    fi
    if ! git -C "$dest" cat-file -e "${pinned_rev}^{commit}" 2>/dev/null; then
      git -C "$dest" fetch --tags origin || true
    fi
    if ! git -C "$dest" cat-file -e "${pinned_rev}^{commit}" 2>/dev/null && [ -n "$upstream_url" ]; then
      git -C "$dest" fetch upstream "$pinned_rev" || true
    fi
    if ! git -C "$dest" cat-file -e "${pinned_rev}^{commit}" 2>/dev/null && [ -n "$upstream_url" ]; then
      git -C "$dest" fetch --tags upstream || true
    fi
    if ! git -C "$dest" cat-file -e "${pinned_rev}^{commit}" 2>/dev/null && [ -n "$upstream_url" ]; then
      git -C "$dest" fetch upstream
    fi
    git -C "$dest" cat-file -e "${pinned_rev}^{commit}" 2>/dev/null || return 1
    git -C "$dest" checkout -B "$work_branch" "$pinned_rev"
    echo "pinned $rel_path -> $work_branch @ ${pinned_rev:0:12}"
  fi

  if [ "$cloned_now" -eq 1 ] && [ "$replay_mode" != "none" ]; then
    python3 "$script_dir/upgrades/4.36.0/replay.py" "$rel_path" "$replay_mode"
  fi
}

# Editable dependencies start from published commits. Clean upstream v4.36.0
# checkouts are verified read-only (`--verify`); forward-ported repositories
# apply their recorded Lean 4.36.0 migration patch (`--apply`) and verify every
# tracked source fingerprint.
clone_or_sync_repo "externals/Foundation" "lean-upgrade/tauceti-lean__externals__Foundation" \
  "d37fa8cc888c2417d0aa04aed3ff238f2f76342b" "main-lean-4.36.0" \
  "https://github.com/zariuq/Foundation.git" \
  "https://github.com/FormalizedFormalLogic/Foundation.git" "--apply"
clone_or_sync_repo "externals/exchangeability" "lean-upgrade/tauceti-lean__externals__exchangeability" \
  "715a9df61e8cb4ede79e2adde95dc958f5cf9278" "main-lean-4.36.0" \
  "https://github.com/zariuq/exchangeability.git" \
  "https://github.com/cameronfreer/exchangeability.git" "--apply"
clone_or_sync_repo "externals/Metatheory" "lean-upgrade/tauceti-lean__externals__Metatheory" \
  "9bcb1f996378fb88d1389b9b7d2ae24c8b73ded2" "main-lean-4.36.0" \
  "https://github.com/zariuq/Metatheory.git" \
  "https://github.com/Arthur742Ramos/Metatheory.git" "--apply"
clone_or_sync_repo "externals/certifyingDatalog" "lean-upgrade/tauceti-lean__externals__certifyingDatalog" \
  "5e8f3d5f6dd1cbe6405da4dbabd05f5e562d3b45" "main-lean-4.36.0" \
  "https://github.com/zariuq/CertifyingDatalog.git" \
  "https://github.com/knowsys/CertifyingDatalog.git" "--verify"
clone_or_sync_repo "externals/ordered_semigroups" "lean-upgrade/tauceti-lean__externals__ordered_semigroups" \
  "30a63c14fac5a7c14b49f69668a963f4d9388d1a" "main-lean-4.36.0" \
  "https://github.com/zariuq/OrderedSemigroups.git" \
  "https://github.com/ericluap/OrderedSemigroups.git" "--apply"
clone_or_sync_repo "externals/provenance" "lean-upgrade/tauceti-lean__externals__provenance" \
  "e129074e768f217dda611fda43fb47741d868af1" "main-lean-4.36.0" \
  "https://github.com/zariuq/provenance-lean.git" \
  "https://github.com/PierreSenellart/provenance-lean.git" "--verify"
clone_or_sync_repo "externals/lean4lean" "lean-upgrade/tauceti-lean__externals__lean4lean" \
  "23fd0341e823a332ce5df21a1897c8afcbf34471" "main-lean-4.36.0" \
  "https://github.com/zariuq/lean4lean.git" \
  "https://github.com/digama0/lean4lean.git" "--verify"
clone_or_sync_repo "standalone/mm-lean4" "master" \
  "8502f6515012dac0b60d7a0c2117d3146ae17119" "main-lean-4.36.0" \
  "https://github.com/zariuq/mm-lean4.git" \
  "https://github.com/digama0/mm-lean4.git" "--apply"
clone_or_sync_repo "standalone/ks-foundations-of-inference" "main" \
  "c19eba7d5e0b57d66f13687ed40f58863e1950e5" "main-lean-4.36.0" \
  "https://github.com/zariuq/ks-foundations-of-inference.git" "" "--apply"

clone_or_sync_repo "externals/TauCeti" "lean-upgrade/4.33.1" \
  "d91980bdc255e6e50506be147ad9bcb88eb9fcc0" "main-lean-4.36.0" \
  "https://github.com/zariuq/TauCeti.git" \
  "https://github.com/TauCetiProject/TauCeti.git" "--verify"

clone_or_sync_repo "externals/doc-gen4-tauceti" "lean-upgrade/tauceti-docgen" \
  "932691f4ada44325a66733f309c3be773dc55195" "lean-upgrade/tauceti-docgen" \
  "https://github.com/zariuq/doc-gen4.git" "" "none"

if [ "$with_leatta" -eq 1 ]; then
  clone_or_sync_repo "externals/LeaTTa" "integration/shared-metta-atom-20261020" \
    "eafe174cb96062a8e50bb64127d5b38cc6bf4d0c" "integration/shared-metta-atom-local" \
    "https://github.com/zariuq/LeaTTa.git" "https://github.com/MesTTo/LeaTTa.git" "--apply"

  clone_or_sync_repo "externals/LeaTTa-vanilla" "lean-upgrade/tauceti-lean__externals__LeaTTa-vanilla" \
    "c21680176fc31e1636bcd3cfc71d750e22f6569b" "lean-upgrade/tauceti-lean__externals__LeaTTa-vanilla" \
    "https://github.com/zariuq/LeaTTa.git" "" "none"

  echo "optional LeaTTa integrations prepared; run $script_dir/build_leatta_integration.sh"
else
  echo "skip optional LeaTTa integrations (pass --with-leatta to prepare them)"
fi

# Polynomial functors and their local CSLib dependency are clean upstream v4.36.0 inputs.
clone_or_sync_repo "externals/cslib" "main" \
  "22b39634cb3dc80d829683ad1f65c5680b722309" "main-lean-4.36.0" \
  "https://github.com/leanprover/cslib.git" "" "--verify"
clone_or_sync_repo "externals/PolyFun" "main" \
  "4b1acb6f708d957e083d9eb58d1509cc05876b7d" "main-lean-4.36.0" \
  "https://github.com/Verified-zkEVM/PolyFun.git" "" "--verify"

# Upstream sources that Lean files read as text rather than import: the Sail
# support library and the RISC-V model behind the machine semantics.
clone_or_sync_repo "externals/lean-sail" "main" \
  "079463134b9c50450b8393e1566a09fc492a34d9" "main" \
  "https://github.com/rems-project/lean-sail.git" "" "none"
clone_or_sync_repo "externals/riscv-lean" "main" \
  "0e3365ac7b670d79d70e9b4a8b7fba782607c44f" "main" \
  "https://github.com/opencompl/riscv-lean.git" "" "none"

# OpenAI's flat law of the asymptotic spectrum: a selection of openai/math whose own
# history records the Lean 4.36.0 port, so its checkout is only verified.
clone_or_sync_repo "externals/spectral-books" "main" \
  "62829febf60068ba2cd0ab91155236e8b86b0fc3" "main" \
  "https://github.com/zariuq/spectral-books.git" "" "--verify"
