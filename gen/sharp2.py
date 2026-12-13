"""Check the planned Lean argument for sharpness: the 23rd derivative of 333222112 has no
decomposition into common elements in which every boundary survives a bounded refutation test."""
import sys
from las import C, Cn, elements
E = sorted(set(elements()))
x = (3,3,3,2,2,2,1,1,2)
y = Cn(x, 23)
print("len", len(y), "digits", sorted(set(y)))
def bad(d, e, N0):
    for n in range(N0):
        if e[0] == d:
            return True
        e = C(e)
    return False
for N0 in (1, 2, 3, 4, 5, 6):
    nodes = [0]
    sys.setrecursionlimit(100000)
    def parse(prev, i):
        nodes[0] += 1
        if i == len(y):
            return True
        for e in E:
            if y[i:i+len(e)] == e and not (prev is not None and bad(prev, e, N0)):
                if parse(e[-1], i + len(e)):
                    return True
        return False
    r = parse(None, 0)
    print("N0", N0, "parse", r, "nodes", nodes[0])
