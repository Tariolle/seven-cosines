"""Reproduce the nine generated sources without overwriting the checked-in copies."""

import os
import tempfile
from pathlib import Path

import bridge
import generate

ROOT = Path(__file__).resolve().parents[1]


def main():
    cases = list(generate.runs())
    if len(cases) != 27 or len({case[0] for case in cases}) != 27:
        raise ValueError("Unexpected list of cases")
    targets = sum(len(eq[1]) for _, eq, _, _ in cases)
    if targets != 79:
        raise ValueError(f"Unexpected target count {targets}")
    original = Path.cwd()
    with tempfile.TemporaryDirectory() as temp:
        try:
            os.chdir(temp)
            out = Path("Sept")
            out.mkdir()
            generate.make(out / "HTCheck.lean", cases[:1])
            for k in range(4):
                group = cases[1 + k :: 4]
                generate.make(out / f"TTCheck{k}.lean", group)
                bridge.produce(k, group)
            files = sorted(out.glob("*.lean"))
            if len(files) != 9:
                raise ValueError(f"Expected nine generated modules, found {len(files)}")
            for path in files:
                if path.read_text("utf8") != (ROOT / path).read_text("utf8"):
                    raise ValueError(f"Generated file differs from {ROOT / path}")
                print(f"OK {path}")
        finally:
            os.chdir(original)
    print(f"{len(cases)} cases, {targets} targets")


if __name__ == "__main__":
    main()
