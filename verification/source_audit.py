"""Flag proof escapes in project sources, ignoring nested Lean comments and strings.
The independent proof-object axiom check is authoritative for the trusted closure.
"""
from pathlib import Path
import re

FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|native_decide|ofReduceBool|ofReduceNat|trustCompiler|run_tac|"
    r"implemented_by|extern|skipKernelTC|debug\.skipKernelTC)\b"
)

def source_tokens(source):
    depth = 0
    i = 0
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            yield "\n" if source[i] == "\n" else " "
            i += 1
        elif source.startswith("--", i):
            i = source.find("\n", i)
            if i < 0:
                break
        elif source[i] == '"':
            i += 1
            while i < len(source) and source[i] != '"':
                if source[i] == "\\":
                    i += 1
                i += 1
            i += 1
            yield " "
        else:
            yield source[i]
            i += 1
    if depth:
        raise ValueError("unclosed comment")

files = [Path("BDC.lean"), *sorted(Path("BDC").glob("*.lean"))]
seen = set()
pending = [Path("BDC.lean")]
while pending:
    file = pending.pop()
    if file in seen:
        continue
    seen.add(file)
    for module in re.findall(r"^import (BDC(?:\.\w+)+)$", file.read_text(), re.M):
        pending.append(Path(module.replace(".", "/") + ".lean"))
if seen != set(files):
    raise ValueError(f"unreachable files: {set(files)-seen}, extra imports: {seen-set(files)}")
readers = sorted(Path("verification").glob("*.lean"))
metadata_commands = {Path("verification/Index.lean"), Path("verification/Dependencies.lean")}
for file in files + readers:
    cleaned = "".join(source_tokens(file.read_text()))
    if file not in metadata_commands and re.search(r"\brun_cmd\b", cleaned):
        raise ValueError(f"{file}: unexpected metaprogram command")
    if file in metadata_commands and cleaned.count("run_cmd") != 1:
        raise ValueError(f"{file}: missing or extra inventory command")
    match = FORBIDDEN.search(cleaned)
    if match:
        raise ValueError(f"{file} contains {match.group()}")
print(f"Scanned {len(files)} reachable project modules and {len(readers)} verification programs")
