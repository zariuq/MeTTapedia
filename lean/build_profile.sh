#!/usr/bin/env bash
set -euo pipefail

script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
package="$script_dir/mettapedia"
profile_name=${1:-}
case "$profile_name" in
  leatta)
    dependency="$script_dir/externals/LeaTTa"
    default_target=LeaTTaIntegration
    ;;
  tcalc)
    dependency="$script_dir/../../tcalc/reference/lean"
    default_target=TCalcIntegration
    ;;
  *)
    echo "usage: $0 {leatta|tcalc} [Lake arguments]" >&2
    exit 2
    ;;
esac
shift

if [ ! -f "$dependency/lakefile.lean" ] && [ ! -f "$dependency/lakefile.toml" ]; then
  echo "Missing Lean package configuration for the $profile_name profile: $dependency" >&2
  exit 2
fi

cd "$package"
mkdir -p .lake
profile_dir=$(mktemp -d "$package/.lake/$profile_name-config.XXXXXX")
profile_config="$profile_dir/lakefile-$profile_name.lean"
cleanup_profile() {
  rm -f -- "$profile_config"
  rmdir -- "$profile_dir"
}
trap cleanup_profile EXIT

# Lake caches compiled configurations by basename. A hard link keeps the
# profile's source identical while giving its configuration a separate cache.
ln -- "$package/lakefile.lean" "$profile_config"

if (($# == 0)); then
  set -- build "$default_target"
fi

lake \
  --dir="$package" \
  --file="$profile_config" \
  "-K$profile_name" \
  --packages="$package/$profile_name-packages.json" \
  "$@"
