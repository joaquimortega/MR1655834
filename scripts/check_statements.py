#!/usr/bin/env python3
"""Check that no declaration statement changed between a reference commit and a target tree.

Usage: python3 scripts/check_statements.py [REF] [TARGET_DIR]
  REF         git ref of the reviewed scaffold (default: scaffold-reviewed)
  TARGET_DIR  working tree to compare (default: repository root)
"""
import pathlib
import re
import subprocess
import sys

root = pathlib.Path(__file__).resolve().parent.parent
ref = sys.argv[1] if len(sys.argv) > 1 else "scaffold-reviewed"
target = pathlib.Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else root

KW = r"(?:private\s+|protected\s+|noncomputable\s+|@\[[^\]]*\]\s*)*(theorem|lemma|def|abbrev|structure|instance|class)\s+"
decl_re = re.compile(r"^" + KW + r"([^\s:(\[{]+)", re.M)


def strip_comments(s: str) -> str:
    s = re.sub(r"/-.*?-/", " ", s, flags=re.S)
    return re.sub(r"--[^\n]*", " ", s)


def statements(text: str) -> dict:
    text = strip_comments(text)
    out = {}
    ms = list(decl_re.finditer(text))
    for i, m in enumerate(ms):
        end = ms[i + 1].start() if i + 1 < len(ms) else len(text)
        chunk = text[m.start():end]
        cut = len(chunk)
        for pat in (":=", "\nwhere", " where\n", "\n  |"):
            j = chunk.find(pat)
            if j != -1:
                cut = min(cut, j)
        key = m.group(2)
        out[key] = " ".join(chunk[:cut].split())
    return out


def files_at_ref():
    ls = subprocess.run(
        ["git", "-C", str(root), "ls-tree", "-r", "--name-only", ref, "BeurlingDensity"],
        capture_output=True, text=True, check=True,
    )
    for path in ls.stdout.split():
        if path.endswith(".lean"):
            txt = subprocess.run(
                ["git", "-C", str(root), "show", f"{ref}:{path}"],
                capture_output=True, text=True, check=True,
            ).stdout
            yield path, txt


# Deliberate statement changes made during the Tau Ceti quality pass (Q3: unused hypotheses).
APPROVED: dict[str, str] = {
    "isSeparated_of_tendstoCompactwise": "dropped the unused hypothesis `0 < δ`",
    "theorem3": "unused hypothesis `IsClosed Γ` kept for fidelity with the paper, renamed `_hΓ`",
}


def all_statements(base: pathlib.Path) -> dict:
    out = {}
    for p in sorted((base / "BeurlingDensity").rglob("*.lean")):
        for name, st in statements(p.read_text()).items():
            out.setdefault(name, []).append(st)
    return out


bad = 0
for path, old in files_at_ref():
    new_path = target / path
    if not new_path.exists():
        print(f"REMOVED FILE {path}")
        bad += 1
        continue
    olds, local = statements(old), statements(new_path.read_text())
    elsewhere = all_statements(target) if any(n not in local for n in olds) else {}
    for name, st in olds.items():
        candidates = [local[name]] if name in local else elsewhere.get(name, [])
        if name in APPROVED:
            if st not in candidates:
                print(f"approved change {path}: {name} ({APPROVED[name]})")
            continue
        if not candidates:
            print(f"REMOVED {path}: {name}")
            bad += 1
        elif st not in candidates:
            print(f"CHANGED {path}: {name}\n  old: {st}\n  new: {candidates[0]}")
            bad += 1
print("OK: no statement changed" if bad == 0 else f"{bad} problem(s)")
sys.exit(1 if bad else 0)
