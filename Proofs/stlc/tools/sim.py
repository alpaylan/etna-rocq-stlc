#!/usr/bin/env python3
"""Empirical pre-check for the Rocq STLC claims (not a deliverable proof; guides which claims
to prove and which to refute). Two semantics:
  rocq: the Rocq workload (nat indices, Z.to_nat clamps a negative index to 0, multistep
        returns None when 40 steps all succeed);
  rust: the Rust workload (i32 indices, Var(-1) untypable, multistep returns the 40th term).
Predicates b_1..b_10 are transcriptions of etna-stlc/stlc_N/check/src/pred.rs (Z semantics).
  python3 -I sim.py [maxsize]
"""
import sys
from functools import lru_cache

sys.setrecursionlimit(100000)
B = 'B'
def F(a, b): return ('F', a, b)
BB = F(B, B)

MUT = [None, 'shift_var_none', 'shift_var_all', 'shift_var_leq', 'shift_abs_no_incr',
       'subst_var_all', 'subst_var_none', 'subst_abs_no_shift', 'subst_abs_no_incr',
       'substTop_no_shift', 'substTop_no_shift_back']

# ---------------- implementation (both semantics) ----------------
def mk(sem, m):
    clamp = (lambda v: max(0, v)) if sem == 'rocq' else (lambda v: v)
    def shift(d, ex):
        def go(c, e):
            k = e[0]
            if k == 'V':
                n = e[1]
                if m == 'shift_var_none': return e
                if m == 'shift_var_all': return ('V', clamp(n + d))
                if m == 'shift_var_leq':
                    return e if n <= c else ('V', clamp(n + d))
                return e if n < c else ('V', clamp(n + d))
            if k == 'B': return e
            if k == 'L':
                return ('L', e[1], go(c if m == 'shift_abs_no_incr' else c + 1, e[2]))
            return ('A', go(c, e[1]), go(c, e[2]))
        return go(0, ex)
    def subst(n, s, e):
        k = e[0]
        if k == 'V':
            if m == 'subst_var_all': return s
            if m == 'subst_var_none': return e
            return s if e[1] == n else e
        if k == 'B': return e
        if k == 'L':
            if m == 'subst_abs_no_shift': return ('L', e[1], subst(n + 1, s, e[2]))
            if m == 'subst_abs_no_incr': return ('L', e[1], subst(n, shift(1, s), e[2]))
            return ('L', e[1], subst(n + 1, shift(1, s), e[2]))
        return ('A', subst(n, s, e[1]), subst(n, s, e[2]))
    def substTop(s, e):
        if m == 'substTop_no_shift': return subst(0, s, e)
        if m == 'substTop_no_shift_back': return subst(0, shift(1, s), e)
        return shift(-1, subst(0, shift(1, s), e))
    def pstep(e):
        k = e[0]
        if k == 'L':
            r = pstep(e[2])
            return None if r is None else ('L', e[1], r)
        if k == 'A':
            f, a = e[1], e[2]
            if f[0] == 'L':
                e1 = pstep(f[2]); e1 = f[2] if e1 is None else e1
                e2 = pstep(a); e2 = a if e2 is None else e2
                return substTop(e2, e1)
            r1, r2 = pstep(f), pstep(a)
            if r1 is None and r2 is None: return None
            return ('A', f if r1 is None else r1, a if r2 is None else r2)
        return None
    def multistep(fuel, e):
        if sem == 'rocq':
            for _ in range(fuel):
                n = pstep(e)
                if n is None: return e
                e = n
            return None
        for _ in range(fuel):
            n = pstep(e)
            if n is None: return e
            e = n
        return e
    return pstep, multistep

def typ(ctx, e):
    k = e[0]
    if k == 'V':
        i = e[1]
        return ctx[i] if 0 <= i < len(ctx) else None
    if k == 'B': return B
    if k == 'L':
        r = typ((e[1],) + ctx, e[2])
        return None if r is None else F(e[1], r)
    t1 = typ(ctx, e[1])
    if t1 is None or t1 == B: return None
    t2 = typ(ctx, e[2])
    if t2 is None: return None
    return t1[2] if t1[1] == t2 else None

# ---------------- predicates (Z semantics, literal) ----------------
def b_sim(m):
    """stlc_1..5: typ_of = Some t /\\ (first_step_breaks \\/ iterate_breaks), with the Rust Sb."""
    pstep, _ = mk('rust', m)
    def member(e):
        t = typ((), e)
        if t is None: return False
        o = pstep(e)
        first = o is not None and typ((), o) != t
        cur, k = e, 0
        while k < 40:
            n = pstep(cur)
            if n is not None: cur = n
            else: k = 40
            k += 1
        return first or typ((), cur) != t
    return member

def b6(e):
    def bad_occ(e, t, j, k, first):
        if e[0] == 'V': return e[1] == j and (k == 0 or first != t)
        if e[0] == 'B': return False
        if e[0] == 'L':
            if k == 0: return bad_occ(e[2], t, j + 1, 1, e[1])
            return bad_occ(e[2], t, j + 1, k + 1, first)
        f, a = e[1], e[2]
        if f[0] == 'L': return bad_occ(f[2], t, j + 1, k, first)
        return bad_occ(f, t, j, k, first) or bad_occ(a, t, j, k, first)
    def hits(e):
        if e[0] in 'VB': return False
        if e[0] == 'L': return hits(e[2])
        f, a = e[1], e[2]
        if f[0] == 'L': return bad_occ(f[2], f[1], 0, 0, f[1]) or hits(f[2])
        return hits(f) or hits(a)
    return hits(e)

def shift_from(c, d, e):
    if e[0] == 'V': return e if e[1] < c else ('V', e[1] + d)
    if e[0] == 'B': return e
    if e[0] == 'L': return ('L', e[1], shift_from(c + 1, d, e[2]))
    return ('A', shift_from(c, d, e[1]), shift_from(c, d, e[2]))

def lk(c, i): return c[i] if 0 <= i < len(c) else None

def mk_sos(beta):
    def sos(e):
        if e[0] in 'VB': return e
        if e[0] == 'L': return ('L', e[1], sos(e[2]))
        f, a = e[1], e[2]
        if f[0] == 'L': return beta(sos(f[2]), sos(a))
        return ('A', sos(f), sos(a))
    return sos

def subst_gen(n, s, e, incr=True, lift=True):
    if e[0] == 'V': return s if e[1] == n else e
    if e[0] == 'B': return e
    if e[0] == 'L':
        return ('L', e[1], subst_gen(n + 1 if incr else n, shift_from(0, 1, s) if lift else s, e[2], incr, lift))
    return ('A', subst_gen(n, s, e[1], incr, lift), subst_gen(n, s, e[2], incr, lift))

def retypes(sos, e): return typ((), sos(e)) != typ((), e)

def b7(e):
    sos = mk_sos(lambda e1, e2: shift_from(0, -1, subst_gen(0, shift_from(0, 1, e2), e1, lift=False)))
    def retyped(m, k, inner, outer):
        mp = m if m + 1 >= k else m + 1
        got = lk(inner, mp) if mp < k else lk(outer, mp - k)
        return got != lk(outer, m)
    def arg_bad(a, d, k, inner, outer):
        if a[0] == 'V': return a[1] >= d and retyped(a[1] - d, k, inner, outer)
        if a[0] == 'B': return False
        if a[0] == 'L': return arg_bad(a[2], d + 1, k, inner, outer)
        return arg_bad(a[1], d, k, inner, outer) or arg_bad(a[2], d, k, inner, outer)
    def body_bad(e, j, k, inner, a, outer):
        if e[0] == 'V': return e[1] == j and k >= 1 and arg_bad(a, 0, k, inner, outer)
        if e[0] == 'B': return False
        if e[0] == 'L': return body_bad(e[2], j + 1, k + 1, (e[1],) + inner, a, outer)
        return body_bad(e[1], j, k, inner, a, outer) or body_bad(e[2], j, k, inner, a, outer)
    def mentions(e, j):
        if e[0] == 'V': return e[1] == j
        if e[0] == 'B': return False
        if e[0] == 'L': return mentions(e[2], j + 1)
        return mentions(e[1], j) or mentions(e[2], j)
    def hits(e, c):
        if e[0] in 'VB': return False
        if e[0] == 'L': return hits(e[2], (e[1],) + c)
        f, a = e[1], e[2]
        if f[0] == 'L':
            e1p, e2p = sos(f[2]), sos(a)
            return body_bad(e1p, 0, 0, (), e2p, c) or hits(f[2], (f[1],) + c) or (mentions(e1p, 0) and hits(a, c))
        return hits(f, c) or hits(a, c)
    return hits(e, ()) and retypes(sos, e)

def b8(e):
    sos = mk_sos(lambda e1, e2: shift_from(0, -1, subst_gen(0, shift_from(0, 1, e2), e1, incr=False)))
    def body_bad(e, t, j, k, first, last):
        if e[0] == 'V': return k >= 1 and ((e[1] == j and first != t) or (e[1] == 0 and last != t))
        if e[0] == 'B': return False
        if e[0] == 'L':
            if k == 0: return body_bad(e[2], t, j + 1, 1, e[1], e[1])
            return body_bad(e[2], t, j + 1, k + 1, first, e[1])
        return body_bad(e[1], t, j, k, first, last) or body_bad(e[2], t, j, k, first, last)
    def hits(e):
        if e[0] in 'VB': return False
        if e[0] == 'L': return hits(e[2])
        f, a = e[1], e[2]
        if f[0] == 'L': return body_bad(sos(f[2]), f[1], 0, 0, f[1], f[1]) or hits(f[2]) or hits(a)
        return hits(f) or hits(a)
    return hits(e) and retypes(sos, e)

def b9(e):
    sos = mk_sos(lambda e1, e2: subst_gen(0, e2, e1))
    def body_bad(e, d, c):
        if e[0] == 'V': return e[1] - d >= 1 and lk(c, e[1] - d) != lk(c, e[1] - d - 1)
        if e[0] == 'B': return False
        if e[0] == 'L': return body_bad(e[2], d + 1, c)
        return body_bad(e[1], d, c) or body_bad(e[2], d, c)
    def hits(e, c):
        if e[0] in 'VB': return False
        if e[0] == 'L': return hits(e[2], (e[1],) + c)
        f, a = e[1], e[2]
        if f[0] == 'L': return body_bad(sos(f[2]), 0, c) or hits(f[2], (f[1],) + c) or hits(a, c)
        return hits(f, c) or hits(a, c)
    return hits(e, ()) and retypes(sos, e)

def b10(e):
    sos = mk_sos(lambda e1, e2: subst_gen(0, shift_from(0, 1, e2), e1))
    def obo(c, m): return lk(c, m + 1) != lk(c, m)
    def arg_bad(a, d, c):
        if a[0] == 'V': return a[1] - d >= 0 and obo(c, a[1] - d)
        if a[0] == 'B': return False
        if a[0] == 'L': return arg_bad(a[2], d + 1, c)
        return arg_bad(a[1], d, c) or arg_bad(a[2], d, c)
    def body_bad(e, d, c, a):
        if e[0] == 'V': return (e[1] - d >= 1 and obo(c, e[1] - d - 1)) or (e[1] == d and arg_bad(a, 0, c))
        if e[0] == 'B': return False
        if e[0] == 'L': return body_bad(e[2], d + 1, c, a)
        return body_bad(e[1], d, c, a) or body_bad(e[2], d, c, a)
    def hits(e, c):
        if e[0] in 'VB': return False
        if e[0] == 'L': return hits(e[2], (e[1],) + c)
        f, a = e[1], e[2]
        if f[0] == 'L': return body_bad(sos(f[2]), 0, c, sos(a)) or hits(f[2], (f[1],) + c) or hits(a, c)
        return hits(f, c) or hits(a, c)
    return hits(e, ()) and retypes(sos, e)

PRED = {i: b_sim(MUT[i]) for i in range(1, 6)}
PRED.update({6: b6, 7: b7, 8: b8, 9: b9, 10: b10})

# ---------------- enumeration ----------------
TYS = [B, BB]
def terms(size, depth):
    if size == 1:
        out = [('B', True), ('B', False)] + [('V', i) for i in range(depth)]
        return out
    out = []
    for T in TYS:
        for b in terms(size - 1, depth + 1): out.append(('L', T, b))
    for s1 in range(1, size - 1):
        for f in terms(s1, depth):
            for a in terms(size - 1 - s1, depth):
                out.append(('A', f, a))
    return out

def show(e):
    if e[0] == 'V': return f"(Var {e[1]})"
    if e[0] == 'B': return "(Bool #t)" if e[1] else "(Bool #f)"
    if e[0] == 'L': return f"(Abs {showt(e[1])} {show(e[2])})"
    return f"(App {show(e[1])} {show(e[2])})"
def showR(e): return show(e).replace("#t", "true").replace("#f", "false")
def showt(t): return "TBool" if t == B else f"(TFun {showt(t[1])} {showt(t[2])})"

def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    pop = []
    for s in range(1, N + 1):
        pop += [e for e in terms(s, 0) if typ((), e) is not None]
    print("population", len(pop))
    fs, fm = mk('rocq', None)
    for i in range(1, 11):
        m = MUT[i]
        sb, mb = mk('rocq', m)
        rsb, rmb = mk('rust', m)
        b = PRED[i]
        c = dict(F=0, F_minus_b=0, b_minus_F=0, b=0, bug_unsound=0, bug_unsound_single=0, fix_unsound=0, alpha_unsound=0,
                 multi_cov_fail=0, rocq_rust_differ=0, fuel=0, sf_bad=0, notP=0, b_or_notP=0)
        wit = {}
        for e in pop:
            t = typ((), e)
            ob, of = sb(e), fs(e)
            single = ob is None or typ((), ob) == t
            mm = mb(40, e)
            multi = mm is None or typ((), mm) == t
            if mm is None: c['fuel'] += 1
            P = single and multi
            sfP = (of is None or typ((), of) == t) and (lambda r: r is None or typ((), r) == t)(fm(40, e))
            if not sfP: c['sf_bad'] += 1
            if rsb(e) != ob: c['rocq_rust_differ'] += 1; wit.setdefault('rocq_rust_differ', e)
            bb = b(e)
            if ob != of:
                c['F'] += 1
                if not bb: c['F_minus_b'] += 1
            elif bb: c['b_minus_F'] += 1; wit.setdefault('b_minus_F', e)
            ab0 = None if ob is None else typ((), ob)
            af0 = None if of is None else typ((), of)
            if ab0 == af0 and (mm is None or typ((), mm) == t) != True:
                wit.setdefault('multi_not_alpha', e)
            if not P: c['notP'] += 1
            if bb:
                c['b'] += 1
                if P: c['bug_unsound'] += 1; wit.setdefault('bug_unsound', e)
                if single: c['bug_unsound_single'] += 1; wit.setdefault('bug_unsound_single', e)
            else:
                if ob != of: c['fix_unsound'] += 1; wit.setdefault('fix_unsound', e)
                ab = None if ob is None else typ((), ob)
                af = None if of is None else typ((), of)
                if ab != af: c['alpha_unsound'] += 1; wit.setdefault('alpha_unsound', e)
                if not multi: c['multi_cov_fail'] += 1; wit.setdefault('multi_cov_fail', e)
        print(f"stlc_{i} {m}: {c}")
        for k, v in wit.items(): print(f"   {k}: {showR(v)}")

if __name__ == '__main__':
    main()
