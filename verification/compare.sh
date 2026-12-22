#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ -d /run/user ]]; then
  exec lake comparator
fi
# Some container images lack Lake's /run/user mount point. Supply it in
# an outer mount namespace. Lake still runs its own full bwrap sandbox.
exec bwrap --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp \
  --tmpfs /run --dir /run/user --bind "$PWD/.lake" "$PWD/.lake" \
  --chdir "$PWD" -- lake comparator
