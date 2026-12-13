"""Generate the Lean certificates for the cosmological theorem.
Everything here mirrors the Lean definitions in Conway/Rule.lean and Conway/Machine.lean exactly.

  python3 gen.py <outdir>      writes Conway/Certs/*.lean
"""
import sys, os
from collections import deque
import fwd

SYMS = (1, 2, 3, 4, 5)

# ---------- exact ports of the Lean definitions ----------
def frl(R):
    if not R:
        return 0
    k = 1
    while k < len(R) and R[k] == R[0]:
        k += 1
    return k

def nt(v):
    if not v:
        return False
    a, R = v[0], v[1:]
    if a == 1:
        if not R:
            return False
        x, R1 = R[0], R[1:]
        if x == 1:
            if not R1:
                return False
            y, R2 = R1[0], R1[1:]
            return y == 1 and (not R2 or R2[0] != 1)
        return (not R1 or R1[0] != x)
    if a == 3:
        return (not R or R[0] != 3) and frl(R) != 3
    if a == 2:
        return False
    return (not R or R[0] != a) and frl(R) <= 3

def fires(d, R):
    if d == 2:
        return nt(R)
    if d in (1, 3):
        if len(R) >= 2:
            return R[0] == 2 and R[1] == 2 and (len(R) == 2 or nt(R[2:]))
        return False
    if not R:
        return False
    return R[0] in (1, 2, 3) and frl(R) <= 3

# ---------- the base automaton A1 (same as Lean `baseDelta`, `baseAcc`) ----------
def base_delta(st, d):
    if d < 1 or d > 5:
        return None
    if st == 0:
        return 2 + 2 * d
    par = (st - 1) % 2
    h = (st - 1) // 2
    h1, h2 = h % 8, h // 8
    if par == 1:
        return 1 + 0 + 2 * (d + 8 * h1)
    # even length >= 2: the word read so far is c :: a2 :: ..., now a value d
    c, a2 = h1, h2
    if d == a2 and (d <= 3 or c == d):
        return None
    return 1 + 1 + 2 * (d + 8 * h1)

def base_acc(st):
    return st != 0 and (st - 1) % 2 == 0

def base_as_dfa():
    """explicit (delta list, acc set) with states = codes"""
    n = 1 + 1 + 2 * (5 + 8 * 5) + 1
    delta = [dict() for _ in range(n)]
    acc = set()
    for st in range(n):
        for d in SYMS:
            t = base_delta(st, d)
            if t is not None:
                delta[st][d] = t
        if base_acc(st):
            acc.add(st)
    return delta, acc

# ---------- product (exactly Lean's stepPS / feed / finalOK) ----------
def make_feed(d2, acc2):
    def feed(e, s):
        buf, q2, ok = s
        if fires(e, buf):
            return (((e,) + buf)[:7], d2[0].get(e), ok and (q2 is not None and q2 in acc2))
        return (((e,) + buf)[:7], (d2[q2].get(e) if q2 is not None else None), ok)
    return feed

def enc_buf(buf):
    n = 0
    for d in reversed(buf):
        n = d + 8 * n
    return n

def enc(ps):
    q, c, x, (buf, q2, ok) = ps
    assert q < 1024 and x < 8 and c < 4 and (q2 is None or q2 + 1 < 1024) and all(0 < d < 8 for d in buf) and len(buf) <= 7
    return q + 1024 * (x + 8 * (c + 4 * ((1 if ok else 0) + 2 * ((0 if q2 is None else q2 + 1) + 1024 * enc_buf(buf)))))

def product(A, A2):
    delta, acc = A
    d2, acc2 = A2
    feed = make_feed(d2, acc2)
    init = (0, 0, 0, ((), 0, True))
    seen = {init}
    dq = deque([init])
    bad = []
    while dq:
        ps = dq.popleft()
        q, c, x, s = ps
        if q in acc and c != 0:
            t = feed(c, feed(x, s))
            if not (t[2] and t[1] is not None and t[1] in acc2):
                bad.append(ps)
        for d in SYMS:
            qn = delta[q].get(d)
            if qn is None:
                continue
            if c == 0:
                nx = (qn, 1, d, s)
            elif x == d:
                nx = (qn, c + 1, x, s)
            else:
                nx = (qn, 1, d, feed(c, feed(x, s)))
            if nx not in seen:
                seen.add(nx); dq.append(nx)
    return seen, bad

# ---------- Lean output ----------
def pack_dfa(A):
    delta, acc = A
    T = 0
    for q in range(len(delta)):
        for d, t in delta[q].items():
            assert 1 <= d <= 5 and t + 1 < 1024
            T |= (t + 1) << (10 * (q * 5 + (d - 1)))
    B = 0
    for q in acc:
        B |= 1 << q
    return T, B

CHUNK = 128

def build_tree(keys, k):
    """balanced search tree as a hierarchy of named definitions.
    returns (defs, chunks, inner, root): defs = list of 'def ...' lines in dependency order,
    chunks = names of literal subtrees, inner = list of (name, left, key, right)."""
    defs, chunks, inner = [], [], []
    counter = [0]
    def lit(ks):
        if not ks:
            return ".leaf"
        m = len(ks) // 2
        return "(.node %s %d %s)" % (lit(ks[:m]), ks[m], lit(ks[m + 1:]))
    def build(ks, root=False):
        if len(ks) <= CHUNK and not root:
            name = "t%d_%d" % (k, counter[0]); counter[0] += 1
            defs.append("def %s : BT := %s" % (name, lit(ks)))
            chunks.append(name)
            return name
        m = len(ks) // 2
        l = build(ks[:m])
        r = build(ks[m + 1:])
        if root:
            name = "tree%d" % k
        else:
            name = "t%d_%d" % (k, counter[0]); counter[0] += 1
        defs.append("def %s : BT := .node %s %d %s" % (name, l, ks[m], r))
        inner.append((name, l, ks[m], r))
        return name
    root = build(keys, root=True)
    return defs, chunks, inner, root

def main(outdir):
    os.makedirs(outdir, exist_ok=True)
    fwd.fire = lambda d, buf: fires(d, buf)      # use the Lean rule for the chain as well
    fwd.BUF = 7
    A = base_as_dfa()
    chain = [None, A]          # chain[k] = automaton of day k
    days = 24
    for k in range(2, days + 2):
        A2 = fwd.step(chain[k - 1])
        chain.append(A2)
        print("day %d: %d states, %d accepting" % (k, len(A2[0]), len(A2[1])), flush=True)
    # stability
    assert chain[25][0] == chain[24][0] and chain[25][1] == chain[24][1], "A25 != A24"
    lang24 = fwd.enum_lang(chain[24])
    print("day 24 language: %d words, max length %d" % (len(lang24), max(map(len, lang24))))

    # tables
    with open(os.path.join(outdir, "Tables.lean"), "w") as f:
        f.write("import Conway.Base\n\n/-! Generated by `gen/gen.py`: the automata of days 2 to 24 (packed tables). -/\n\nnamespace Conway\n\n")
        for k in range(2, days + 1):
            T, B = pack_dfa(chain[k])
            f.write("def T%d : ℕ := 0x%x\ndef B%d : ℕ := 0x%x\n/-- Automaton of day %d: %d states. -/\ndef A%d : Dfa := tabDfa T%d B%d\n\n" % (k, T, k, B, k, len(chain[k][0]), k, k, k))
        f.write("end Conway\n")
    total = 0
    for k in range(1, days + 1):
        A1, A2 = chain[k], chain[k + 1] if k < days else chain[days]
        seen, bad = product(A1, A2)
        assert not bad, "bad states in step %d" % k
        keys = sorted(enc(ps) for ps in seen)
        assert len(set(keys)) == len(keys)
        total += len(keys)
        defs, chunks, inner, root = build_tree(keys, k)
        a1 = "A%d" % k
        a2 = "A%d" % min(k + 1, days)
        P = "(checkKey %s %s tree%d)" % (a1, a2, k)
        head = "/-! Generated by `gen/gen.py`: day %d → day %d, %d product states. -/\n\nnamespace Conway\n\n" % (k, min(k + 1, days), len(keys))
        with open(os.path.join(outdir, "Tree%d.lean" % k), "w") as f:
            f.write("import Conway.Certs.Tables\n\n" + head)
            for dline in defs:
                f.write(dline + "\n")
            f.write("\nend Conway\n")
        ngroups = max(1, min(16, len(chunks) // 24))
        per = (len(chunks) + ngroups - 1) // ngroups
        for g in range(ngroups):
            with open(os.path.join(outdir, "Step%d_%d.lean" % (k, g)), "w") as f:
                f.write("import Conway.Certs.Tree%d\n\n" % k + head)
                for name in chunks[g * per:(g + 1) * per]:
                    f.write("theorem c_%s : %s.all %s = true := by decide +kernel\n" % (name, name, P))
                f.write("\nend Conway\n")
        with open(os.path.join(outdir, "Step%d.lean" % k), "w") as f:
            for g in range(ngroups):
                f.write("import Conway.Certs.Step%d_%d\n" % (k, g))
            f.write("\n" + head)
            for (name, l, key, r) in inner:
                f.write("theorem c_%s : %s.all %s = true := by\n" % (name, name, P))
                f.write("  show (%s %d && %s.all %s && %s.all %s) = true\n" % (P, key, l, P, r, P))
                f.write("  rw [c_%s, c_%s]; decide +kernel\n" % (l, r))
            f.write("\n/-- Day %d → day %d: every piece of the derivation of an accepted word is accepted. -/\n" % (k, min(k + 1, days)))
            f.write("theorem check%d : closureCheck %s %s tree%d = true := by\n" % (k, a1, a2, k))
            f.write("  unfold closureCheck\n  rw [c_tree%d]; decide +kernel\n\nend Conway\n" % k)
        print("step %d: %d keys, %d chunks, %d groups" % (k, len(keys), len(chunks), ngroups), flush=True)
    print("total keys", total)
    with open(os.path.join(outdir, "All.lean"), "w") as f:
        for k in range(1, days + 1):
            f.write("import Conway.Certs.Step%d\n" % k)

if __name__ == "__main__":
    main(sys.argv[1])
