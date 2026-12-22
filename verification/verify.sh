#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
python3 verification/check_project.py
for file in Examples PolarExamples Checkpoints; do
  echo "Checking verification/$file.lean"
  lake env lean "verification/$file.lean"
done
echo "Auditing Solution and all imported project declarations"
lake env lean verification/Audit.lean
./verification/compare.sh
echo "Replaying Solution and all imports in a fresh kernel"
lake env leanchecker --fresh Solution
echo "All verification steps passed"
