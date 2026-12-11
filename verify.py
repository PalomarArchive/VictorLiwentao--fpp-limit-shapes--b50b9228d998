"""Replay the finite checks and compare them to the published transcript."""
from difflib import unified_diff
from pathlib import Path
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parent
    actual = "".join(
        subprocess.check_output([sys.executable, "-B", script], cwd=root, text=True)
        for script in ("check.py", "geometry.py")
    )
    expected = (root / "check.txt").read_text(encoding="utf-8")
    if actual != expected:
        raise SystemExit("".join(unified_diff(
            expected.splitlines(True), actual.splitlines(True), "check.txt", "replay"
        )))
    print(actual, end="")


if __name__ == "__main__":
    main()
