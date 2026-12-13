"""Forward automata approach, everything read RIGHT TO LEFT.
A language is given by a partial DFA over reversed words:
   A = (delta: list of dict sym->state, acc: set, init = 0)
Step: from A (atoms of day n) compute A' = minimal DFA of all pieces of C(a), a in L(A)."""
import sys, time, pickle
from collections import deque
from las import C, splits_at, atoms, elements

BIG = 4
SYMS = (1, 2, 3, 4, 5)

BUF = 7
def fire(d, buf):
    """cut between d and the (already processed) suffix whose first <=BUF symbols are buf"""
    if len(buf) == 0:
        return False
    return splits_at((d,) + buf, 1)

def push(buf, d):
    return ((d,) + buf)[:BUF]

# ---------------- DFA utilities (reversed words) ----------------
def trim(delta, acc, init=0):
    n = len(delta)
    reach = {init}
    dq = deque([init])
    while dq:
        u = dq.popleft()
        for s, v in delta[u].items():
            if v not in reach:
                reach.add(v); dq.append(v)
    rev = [[] for _ in range(n)]
    for u in range(n):
        for s, v in delta[u].items():
            rev[v].append(u)
    co = set(a for a in acc if a in reach)
    dq = deque(co)
    while dq:
        v = dq.popleft()
        for u in rev[v]:
            if u in reach and u not in co:
                co.add(u); dq.append(u)
    keep = [u for u in range(n) if u in co]
    if init not in co:
        return [dict()], set()
    # renumber by BFS from init for canonical order
    order = []
    idx = {}
    dq = deque([init]); idx[init] = 0; order.append(init)
    while dq:
        u = dq.popleft()
        for s in SYMS:
            v = delta[u].get(s)
            if v is not None and v in co and v not in idx:
                idx[v] = len(order); order.append(v); dq.append(v)
    nd = [dict() for _ in order]
    for u in order:
        for s, v in delta[u].items():
            if v in idx:
                nd[idx[u]][s] = idx[v]
    return nd, set(idx[a] for a in acc if a in idx)

def minimize(delta, acc):
    delta, acc = trim(delta, acc)
    n = len(delta)
    # Moore refinement on partial DFA (missing = -1)
    part = [1 if u in acc else 0 for u in range(n)]
    while True:
        sig = {}
        newp = []
        for u in range(n):
            key = (part[u],) + tuple(part[delta[u][s]] if s in delta[u] else -1 for s in SYMS)
            if key not in sig:
                sig[key] = len(sig)
            newp.append(sig[key])
        if len(sig) == len(set(part)):
            part = newp
            break
        part = newp
    k = len(set(part))
    nd = [dict() for _ in range(k)]
    nacc = set()
    # make class of init = 0 via trim renumbering afterwards
    for u in range(n):
        for s, v in delta[u].items():
            nd[part[u]][s] = part[v]
        if u in acc:
            nacc.add(part[u])
    # move init class to 0
    p0 = part[0]
    if p0 != 0:
        perm = list(range(k)); perm[0], perm[p0] = p0, 0
        nd2 = [dict() for _ in range(k)]
        for u in range(k):
            for s, v in nd[u].items():
                nd2[perm[u]][s] = perm[v]
        nd = nd2
        nacc = set(perm[a] for a in nacc)
    return trim(nd, nacc)

def accepts(A, w):
    delta, acc = A
    q = 0
    for s in reversed(w):
        q = delta[q].get(s)
        if q is None:
            return False
    return q in acc

def enum_lang(A, limit=100000):
    """enumerate the (finite) language, words returned in normal orientation; None if infinite/too big"""
    delta, acc = A
    out = []
    # detect cycles by DFS depth bound
    n = len(delta)
    stack = [(0, ())]
    while stack:
        q, w = stack.pop()
        if len(w) > n:
            return None
        if q in acc:
            out.append(tuple(reversed(w)))
            if len(out) > limit:
                return None
        for s, v in delta[q].items():
            stack.append((v, w + (s,)))
    return out

# ---------------- one derivation step ----------------
def step(A, stats=None):
    delta, acc = A
    # node kinds: ('N', q, pend, buf) ; ('M', q2, pend2, buf, c) ; ('F', buf, c) ; ('END',)
    init = ('N', 0, None, ())
    nodes = {init: 0}
    order = [init]
    edges = []      # (u, sym or None, firing, v)
    dq = deque([init])
    def get(x):
        if x not in nodes:
            nodes[x] = len(order); order.append(x); dq.append(x)
        return nodes[x]
    while dq:
        nd = dq.popleft()
        u = nodes[nd]
        if nd[0] == 'N':
            _, q, pend, buf = nd
            for s, q2 in delta[q].items():
                if pend is None:
                    edges.append((u, None, False, get(('N', q2, (1, s), buf))))
                elif pend[1] == s:
                    if pend[0] >= 3:
                        raise RuntimeError("run of length 4 in language")
                    edges.append((u, None, False, get(('N', q2, (pend[0] + 1, s), buf))))
                else:
                    c, x = pend
                    f = fire(x, buf)
                    edges.append((u, x, f, get(('M', q2, (1, s), push(buf, x), c))))
            if q in acc and pend is not None:
                c, x = pend
                f = fire(x, buf)
                edges.append((u, x, f, get(('F', push(buf, x), c))))
        elif nd[0] == 'M':
            _, q2, pend2, buf, c = nd
            f = fire(c, buf)
            edges.append((u, c, f, get(('N', q2, pend2, push(buf, c)))))
        elif nd[0] == 'F':
            _, buf, c = nd
            f = fire(c, buf)
            edges.append((u, c, f, get(('END',))))
    n = len(order)
    if stats is not None:
        stats['product_nodes'] = n
    # NFA for reversed pieces
    eps = [[] for _ in range(n)]
    out = [[] for _ in range(n)]          # non-firing symbol edges
    fireout = [[] for _ in range(n)]      # firing edges
    for (u, s, f, v) in edges:
        if s is None:
            eps[u].append(v)
        elif f:
            fireout[u].append((s, v))
        else:
            out[u].append((s, v))
    def closure(S):
        S = set(S); st = list(S)
        while st:
            u = st.pop()
            for v in eps[u]:
                if v not in S:
                    S.add(v); st.append(v)
        return frozenset(S)
    endnode = nodes.get(('END',))
    isacc = [False] * n
    for u in range(n):
        if fireout[u] or u == endnode:
            isacc[u] = True
    # initial subset: after first symbol. Build DFA by subset construction with a virtual start.
    start_moves = {}
    c0 = closure([0])
    for u in c0:                      # stream start: first fed symbol, firing irrelevant
        for (s, v) in out[u] + fireout[u]:
            start_moves.setdefault(s, set()).add(v)
    for u in range(n):                # a firing edge starts a new piece
        for (s, v) in fireout[u]:
            start_moves.setdefault(s, set()).add(v)
    dstates = {'START': 0}
    dorder = ['START']
    ddelta = [dict()]
    dacc = set()
    dq = deque()
    def dget(S):
        S = closure(S)
        if S not in dstates:
            dstates[S] = len(dorder); dorder.append(S); ddelta.append(dict()); dq.append(S)
            if any(isacc[u] for u in S):
                dacc.add(dstates[S])
        return dstates[S]
    for s, S in start_moves.items():
        ddelta[0][s] = dget(S)
    while dq:
        S = dq.popleft()
        i = dstates[S]
        mv = {}
        for u in S:
            for (s, v) in out[u]:
                mv.setdefault(s, set()).add(v)
        for s, T in mv.items():
            ddelta[i][s] = dget(T)
    if stats is not None:
        stats['subset_states'] = len(dorder)
    return minimize(ddelta, dacc)

def base_W():
    """all nonempty words over {1,2,3,4} without four equal consecutive symbols (reversed DFA)"""
    # states: 0 start, then (sym, runlen)
    idx = {None: 0}
    delta = [dict()]
    for s in SYMS:
        for r in (1, 2, 3):
            idx[(s, r)] = len(delta); delta.append(dict())
    for s in SYMS:
        delta[0][s] = idx[(s, 1)]
        for r in (1, 2, 3):
            for t in SYMS:
                if t == s:
                    if r < 3:
                        delta[idx[(s, r)]][t] = idx[(s, r + 1)]
                else:
                    delta[idx[(s, r)]][t] = idx[(t, 1)]
    return minimize(delta, set(range(1, len(delta))))

def base_B1():
    """abstract day-1 words: pairs (c,a) over {1..5}; if a_i == a_{i+1} then a_i big and c_{i+1} != a_i.
    reversed reading: a_r, c_r, a_{r-1}, c_{r-1}, ..."""
    idx = {'S': 0}
    delta = [dict()]
    def st(x):
        if x not in idx:
            idx[x] = len(delta); delta.append(dict())
        return idx[x]
    todo = ['S']
    seen = set(todo)
    while todo:
        x = todo.pop()
        u = st(x)
        if x == 'S' or x[0] == 'P':
            nxt = None if x == 'S' else (x[1], x[2])
            for a in SYMS:
                if nxt is not None and a == nxt[1]:
                    if a in (1, 2, 3) or nxt[0] == a:
                        continue
                y = ('A', a)
                delta[u][a] = st(y)
                if y not in seen:
                    seen.add(y); todo.append(y)
        else:
            a = x[1]
            for c in SYMS:
                y = ('P', c, a)
                delta[u][c] = st(y)
                if y not in seen:
                    seen.add(y); todo.append(y)
    acc = set(i for x, i in idx.items() if x != 'S' and x[0] == 'P')
    return minimize(delta, acc)

def product_size(A, A2):
    """reachable states of the checking product (q, pend, buf, q2, ok)"""
    delta, acc = A
    d2, acc2 = A2
    def feed(cons, d):
        buf, q2, ok = cons
        if len(buf) > 0 and fire(d, buf):
            ok = ok and (q2 is not None and q2 in acc2)
            q2 = d2[0].get(d)
        else:
            q2 = d2[q2].get(d) if q2 is not None else None
        return (push(buf, d), q2, ok)
    init = (0, None, ((), 0, True))
    seen = {init}
    dq = deque([init])
    bad = 0
    while dq:
        q, pend, cons = dq.popleft()
        if q in acc and pend is not None:
            c, x = pend
            buf, q2, ok = feed(feed(cons, x), c)
            if not (ok and q2 is not None and q2 in acc2):
                bad += 1
        for s, qn in delta[q].items():
            if pend is None:
                nx = (qn, (1, s), cons)
            elif pend[1] == s:
                nx = (qn, (pend[0] + 1, s), cons)
            else:
                c, x = pend
                nx = (qn, (1, s), feed(feed(cons, x), c))
            if nx not in seen:
                seen.add(nx); dq.append(nx)
    return len(seen), bad

if __name__ == "__main__":
    base = sys.argv[1] if len(sys.argv) > 1 else "B1"
    A = base_B1() if base == "B1" else base_W()
    day = 1 if base == "B1" else 0
    E = set(elements())
    hist = [A]
    print("base %s: states=%d" % (base, len(A[0])))
    for n in range(day + 1, 27):
        st = {}
        t = time.time()
        A2 = step(A, st)
        ps, bad = product_size(A, A2)
        A = A2
        hist.append(A)
        lang = enum_lang(A, 20000)
        print("day %2d states=%4d acc=%3d nfa=%6d subset=%6d check-product=%6d bad=%d lang=%s (%.1fs)" % (
            n, len(A[0]), len(A[1]), st['product_nodes'], st['subset_states'], ps, bad,
            ("%d words, maxlen %d" % (len(lang), max(map(len, lang)))) if lang is not None else "infinite", time.time() - t), flush=True)
        if lang is not None and len(lang) < 130:
            other = [w for w in lang if w not in E]
            print("      common: %d, others: %s" % (len(lang) - len(other), ["".join(map(str, w)) for w in other][:8]))
    pickle.dump(hist, open("hist_%s.pkl" % base, "wb"))
