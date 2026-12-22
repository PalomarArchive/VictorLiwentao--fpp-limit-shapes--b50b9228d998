"""Check the pinned Git revisions and the coverage of the two Lean entry points."""
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
manifest = json.loads((root / "lake-manifest.json").read_text())
for pkg in manifest["packages"]:
    folder = root / manifest["packagesDir"] / pkg["name"]
    def git(*args):
        return subprocess.check_output(["git", "-C", str(folder), *args], text=True).strip()
    if git("rev-parse", "HEAD") != pkg["rev"] or git("status", "--porcelain", "-uno"):
        raise SystemExit(f"Tracked files do not match the pinned revision of {pkg['name']}")
print(f"Checked {len(manifest['packages'])} pinned dependencies")

modules = {"public import " + ".".join(p.relative_to(root).with_suffix("").parts)
           for p in (root / "ProofAtlas").rglob("*.lean")}
if modules != set((root / "ProofAtlas.lean").read_text().splitlines()) - {"module", ""}:
    raise SystemExit("The aggregate entry point and project modules differ")
config = json.loads((root / "comparator.json").read_text())
audits = [line.split()[-1] for line in (root / "verification/Audit.lean").read_text().splitlines()
          if line.startswith("#print axioms ")]
if audits != config["theorem_names"]:
    raise SystemExit("The comparator targets and printed axiom checks differ")
if set(config["permitted_axioms"]) != {"propext", "Classical.choice", "Quot.sound"}:
    raise SystemExit("Unexpected comparator axiom policy")
print(f"Checked {len(modules)} module imports and {len(audits)} comparator targets")
