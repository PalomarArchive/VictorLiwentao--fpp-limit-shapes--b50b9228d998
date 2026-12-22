#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
python3 verification/check_project.py
for file in Examples PolarExamples; do
  echo "Checking verification/$file.lean"
  lake env lean "verification/$file.lean"
done
echo "Auditing Solution and all imported project declarations"
lake env lean verification/Audit.lean
# Challenge has the same public checkpoint names. Check it in a separate
# process so that only one of the two entry points is loaded at a time.
echo "Auditing Challenge and its imports"
sed '1s/^import Solution$/import Challenge/' verification/Audit.lean | lake env lean --stdin
./verification/compare.sh
echo "Replaying Solution and all imports in a fresh kernel"
lake env leanchecker --fresh Solution
echo "All verification steps passed"
