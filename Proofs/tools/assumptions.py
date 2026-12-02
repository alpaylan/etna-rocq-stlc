#!/usr/bin/env python3
"""Compile <w>/Assumptions.v and write <w>/ASSUMPTIONS.txt: one line per theorem."""
import re, subprocess, sys, os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for w in sys.argv[1:]:
    src = f"{ROOT}/{w}/Assumptions.v"
    names = [l.split()[2].rstrip('.') for l in open(src) if l.startswith('Print Assumptions')]
    out = subprocess.run(["python3", f"{ROOT}/tools/crun.py", "--timeout", "900", "--", "sh",
                          f"{ROOT}/tools/coqenv.sh", "coqc", "-Q", ".", "RE", f"{w}/Assumptions.v"],
                         cwd=ROOT, capture_output=True, text=True).stdout
    blocks = [b.strip() for b in re.split(r'\n(?=Axioms:|Closed under)', '\n' + out.strip()) if b.strip()]
    blocks = [b for b in blocks if b.startswith(('Axioms:', 'Closed under'))]
    assert len(blocks) == len(names), (len(blocks), len(names), out[-2000:])
    lines = []
    for n, b in zip(names, blocks):
        lines.append(f"{n}: " + ("Closed under the global context" if b.startswith('Closed')
                                  else "Axioms: " + "; ".join(x.strip() for x in b.split('\n')[1:] if x.strip())))
    open(f"{ROOT}/{w}/ASSUMPTIONS.txt", "w").write("\n".join(lines) + "\n")
    from collections import Counter
    print(w, Counter(l.split(': ', 1)[1] for l in lines))
