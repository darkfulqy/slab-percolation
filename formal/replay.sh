#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
if command -v sha256sum >/dev/null 2>&1; then sha256sum Transfer.lean; else shasum -a 256 Transfer.lean; fi
lake build Transfer >/dev/null
echo 'Build passed'
lake env leanchecker -v Transfer
lake env leanchecker-paranoid -v Transfer
echo 'Both olean replays passed'
file="$(mktemp "${TMPDIR:-/tmp}/slab-proof.XXXXXXXX")"
trap 'rm -f "$file"' EXIT
set -- $(awk '/^#print axioms Slab\./ {print $3}' Transfer.lean)
[ "$#" = 13 ]
echo "Exporting $# named statements with their dependencies"
lake env leanexport Transfer -- "$@" > "$file"
wc -c < "$file"
lake env leanchecker --from-export "$file"
echo 'Default kernel accepted the export'
lake env leanchecker-paranoid --from-export "$file"
echo 'Paranoid kernel accepted the export'
lake env lean4lean --import "$file"
echo 'lean4lean accepted the export'
