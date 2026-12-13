"""Look-and-say basics: derivation, Conway's local splitting rule, elements.
Digits are ints; BIG digits (not 1,2,3) are represented by 4 (or any other int)."""
import sys
from functools import lru_cache

def C(w):
    out = []
    i = 0
    n = len(w)
    while i < n:
        j = i
        while j < n and w[j] == w[i]:
            j += 1
        out.append(j - i)
        out.append(w[i])
        i = j
    return tuple(out)

def Cn(w, n):
    for _ in range(n):
        w = C(w)
    return w

def small(x):
    return x in (1, 2, 3)

# ---- "never starts with 2" certificates (types A, B, C, D), on a complete word R (end known)
def never2(R):
    """True if a local pattern certifies that C^n(R) never starts with 2 (R nonempty)."""
    n = len(R)
    if n == 0:
        return False
    a = R[0]
    if a == 2:
        return False
    if a == 1:
        # type A: 1 X (X != 1), then not X
        if n >= 2 and R[1] != 1 and (n == 2 or R[2] != R[1]):
            return True
        # type B: 1 1 1 then not 1
        if n >= 3 and R[1] == 1 and R[2] == 1 and (n == 3 or R[3] != 1):
            return True
        return False
    if a == 3:
        # type C: 3 once, then X != 3 with run length != 3 ; or R == [3]
        if n == 1:
            return True
        X = R[1]
        if X == 3:
            return False
        m = 1
        while 1 + m < n and R[1 + m] == X:
            m += 1
        return m != 3
    # big digit, once
    if n == 1 or R[1] != a:
        return True
    return False

def splits_at(w, j):
    """Conway's splitting rule for position j (0<j<len(w)) of a word w that is >= 2 days old."""
    d = w[j - 1]
    R = w[j:]
    if not small(d):
        return small(R[0])
    if d == 2:
        return never2(R)
    # d in {1,3}
    if len(R) >= 2 and R[0] == 2 and R[1] == 2:
        Rp = R[2:]
        if len(Rp) == 0:
            return True
        if Rp[0] == 2:
            return False
        return never2(Rp)
    return False

def split_brute(w, j, steps=30):
    L, R = w[:j], w[j:]
    d = L[-1]
    for _ in range(steps):
        if R[0] == d:
            return False
        R = C(R)
    return True

def atoms(w):
    """cut a (>=2 day old) word at all split positions"""
    out = []
    i = 0
    for j in range(1, len(w)):
        if splits_at(w, j):
            out.append(w[i:j])
            i = j
    out.append(w[i:])
    return out

def elements():
    """closure of atoms under derivation starting from uranium '3' (the 92 common elements)"""
    seen = {}
    todo = [(3,)]
    while todo:
        a = todo.pop()
        if a in seen:
            continue
        seen[a] = atoms(C(a))
        for b in seen[a]:
            if b not in seen:
                todo.append(b)
    return seen

if __name__ == "__main__":
    E = elements()
    print(len(E), "elements, max len", max(len(e) for e in E))
    # brute-force check of the rule on day-2+ words
    import random
    random.seed(1)
    bad = 0
    tot = 0
    for trial in range(3000):
        y = tuple(random.choice((1, 2, 3, 4, 5)) for _ in range(random.randint(1, 12)))
        w = Cn(y, random.randint(2, 5))
        if len(w) > 60:
            continue
        for j in range(1, len(w)):
            tot += 1
            if splits_at(w, j) != split_brute(w, j):
                bad += 1
                if bad < 10:
                    print("MISMATCH", w, j, splits_at(w, j), split_brute(w, j))
    print("checked", tot, "positions, mismatches", bad)
