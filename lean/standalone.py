"""Join the checked Lean modules without depending on cached project objects."""
from pathlib import Path
import argparse
import runpy

HERE = Path(__file__).resolve().parent
SCOPE = runpy.run_path(str(HERE / "verify.py"))
MODULES = SCOPE["MODULES"]
FINAL = SCOPE["FINAL"]

HEADER = """import Std

/- Joint statistics for the Burstein–Pantone classes
   Clary Claremuch, Math Lab 01 research report, v1.1
   Distributed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).

   AI research, proofs and code by OpenAI Codex research agents.
   Verify with Lean 4.26.0 using lean -DwarningAsError=true Wilf.lean.
   Wilf.distributions, Wilf.result and the eight axiom reports are at the end.
   The source archive contains separate modules and the assembly script. -/

set_option maxHeartbeats 1500000

"""


def build() -> str:
    sections = [HEADER]
    loaded = {"Std"}
    for name in MODULES:
        original = (HERE / (name + ".lean")).read_text(encoding="utf-8-sig")
        lines = []
        for line in original.splitlines():
            if line.startswith("import "):
                dep = line.split()[1]
                if dep not in loaded:
                    raise RuntimeError(f"Unexpected dependency {dep} for {name}")
            elif not line.startswith(("#print axioms ", "#check ")):
                lines.append(line.rstrip())
        content = "\n".join(lines).strip()
        if content:
            sections.append(f"/- {name}.lean -/\nsection\n\n{content}\n\nend\n\n")
        loaded.add(name)
    sections.append("#check Wilf.distributions\n#check Wilf.result\n")
    sections.extend(f"#print axioms {decl}\n" for decl in FINAL)
    return "".join(sections)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_bytes(build().encode("utf-8"))
