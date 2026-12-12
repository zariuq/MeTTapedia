#!/usr/bin/env bash
# List the articles of an OpenTheory theory in the order its packages import
# them.
#
# Classification: untrusted source adapter (it reads package files and
# orders articles; a wrong order only leaves more axioms as hypotheses).
#
#   tools/theory_order.sh THEORIES-DIRECTORY PACKAGE
#
# A package file PACKAGE/PACKAGE.thy is a list of blocks in an order that
# respects their imports.  A block names a package (package: NAME-VERSION),
# which is expanded in place the first time it is met, or an article
# (article: "FILE"), which is printed with its directory.
set -eu
root=$1
seen=" "
expand() {
  local package=$1 kind name
  case "$seen" in *" $package "*) return ;; esac
  seen="$seen$package "
  [ -f "$root/$package/$package.thy" ] || return 0
  while read -r kind name; do
    if [ "$kind" = package ]; then
      expand "$(printf '%s' "$name" | sed 's/-[0-9.]*$//')"
    else
      printf '%s\n' "$root/$package/$name"
    fi
  done < <(awk '
    /^[A-Za-z0-9-]+[[:space:]]*\{/ { inside = 1; package = ""; article = ""; next }
    inside && /^\}/ { if (package != "") print "package", package; else if (article != "") print "article", article; inside = 0; next }
    inside && /^[[:space:]]*package:/ { package = $2 }
    inside && /^[[:space:]]*article:/ { article = $2; gsub(/"/, "", article) }
  ' "$root/$package/$package.thy")
}
expand "$2"
