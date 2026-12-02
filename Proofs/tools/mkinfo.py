#!/usr/bin/env python3
"""Write the triager-facing INFO.md (no fix) for the two Rocq-only RBT mutants swap_bc / swap_cd
into experiments/semantic-diff/etna-rocq-rbt/<mutant>/. Witnesses were computed with vm_compute
on the generated buggy modules (rbt/gen/Sb_<m>.v)."""
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(os.path.dirname(ROOT), "etna-rocq-rbt")
SPEC = os.path.expanduser("~/.cache/ephyra-verus/repos/etna-rocq-rbt/Src/Spec.v")


def grab(src, start, end):
    i = src.index(start)
    j = src.index(end, i)
    return src[i:j].rstrip() + "\n"


WIT = {
    "swap_bc": dict(
        t="(T B (T B E 10 0 E) 20 0 (T R (T B E 30 0 (T R E 40 0 E)) 50 0 (T B E 60 0 E)))", k="35", v="0",
        out="(T B (T B (T B E 10 0 E) 20 0 (T B E 40 0 E)) 35 0 (T B (T B E 30 0 E) 50 0 (T B E 60 0 E)))",
        post="InsertPost fails at k' = 30 and at k' = 40 (`Some false`); InsertModel = `Some false`; "
             "InsertValid = `Some false` (the output is not a BST: 40 is left of 35 and 30 right of it)."),
    "swap_cd": dict(
        t="(T B (T R E 2 0 E) 3 0 (T R E 4 0 E))", k="1", v="0",
        out="(T B (T B E 1 0 E) 2 0 (T B (T R E 4 0 E) 3 0 E))",
        post="InsertPost fails at k' = 4 (`Some false`); InsertModel = `Some false`; "
             "InsertValid = `Some false` (the output is not a BST: 4 is left of 3)."),
}


def main():
    spec = open(SPEC).read()
    props = grab(spec, "Fixpoint isBST", "Definition isRBT")
    pv = grab(spec, "Definition prop_InsertValid", "Definition prop_DeleteValid")
    pp = grab(spec, "Definition prop_InsertPost", "Definition prop_DeletePost")
    pm = grab(spec, "Definition deleteKey", "Definition prop_DeleteModel")
    for m, w in WIT.items():
        sb = open(f"{ROOT}/rbt/gen/Sb_{m}.v").read()
        blk = grab(sb, "Definition blacken", "Definition redden")
        bal = grab(sb, "Definition balance", "(* ---------- *)")
        ins = grab(sb, "Fixpoint insert", 'Set Warnings "+non-recursive')
        txt = f"""# etna-rocq-rbt {m}: what the triager knows

The ETNA Rocq red-black tree workload (`etna-rocq-rbt`, commit 80901a5e: an Okasaki-style
red-black tree of `Z` keys to `Z` values, with Kahrs-style deletion) with one injected bug,
mutant `{m}`. You know the buggy code, the properties it breaks and failing inputs; you do not
know the fix. This mutant has no Rust counterpart.

## The buggy function S = `insert(k, v, t)`, x = (k, v, t)

The bug is in `balance`, the rebalancing helper that `insert`'s recursion `ins` calls at every
level (`delete`'s `balLeft`/`balRight` call it too). The code as it is now (Gallina, as in
`rocq-etna/rbt/gen/Sb_{m}.v`; `a <?? b` is `Z_lt_le_dec a b`, i.e. a < b):

```coq
{blk}
{bal}
{ins}```

## Validity

An input is valid when `isRBT t = true` (Spec.v):

```coq
{props}
Definition isRBT (t: Tree) : bool :=
    isBST t && consistentBlackHeight t && noRedRed t.
```

## The property P

etna.toml lists, for `{m}`: InsertValid, InsertModel, InsertPost, DeleteValid, DeletePost,
DeleteModel, DeleteDelete, DeleteInsert, InsertDelete, InsertInsert. Its witnesses are
placeholders (`(E 0 0)` etc.), none of which fails. For S = insert, P(x) is: the insert
properties at x hold (an instance returning `None`, i.e. an invalid t, holds; `Some false` is a
failure; k' ranges over all keys):

```coq
{pv}
{pp}
{pm}```

(`b -=> r` is QuickChick's `implies`: `None` when `b` is false, else `r` as an `option bool`.)

## Witnesses (computed with `vm_compute` on the buggy code)

- x = (k := {w['k']}, v := {w['v']}, t := `{w['t']}`), a valid input (`isRBT t = true`).
  `insert {w['k']} {w['v']} t` = `{w['out']}`.
  {w['post']}

## Your task

Write a predicate b over x = (k, v, t) (only valid inputs need to be classified) for the claims
BUG SOUNDNESS valid ∧ b ⇒ ¬P on the buggy code and FIX SOUNDNESS ¬b ⇒ Sb(x) = Sf(x), where Sf
is the correct code (which you do not have). Put it in `pred.v` next to this file, as Gallina
over `RE.rbt.gen.Base.Tree` with `Z` keys, defining `member : Z -> Z -> Tree -> bool`.
"""
        os.makedirs(f"{OUT}/{m}", exist_ok=True)
        open(f"{OUT}/{m}/INFO.md", "w").write(txt)
        print("wrote", f"{OUT}/{m}/INFO.md")


if __name__ == "__main__":
    main()
