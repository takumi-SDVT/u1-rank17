"""Exact check of T = 0 abelian charge spectra (standard library only, integers and fractions).

usage: python3 verify.py FILE.json [FILE.json ...]     check spectra
       python3 verify.py --selftest                    also check that wrong spectra are rejected

Input: {"charges": n lists of r integers, "b": r x r integer matrix}.
Conditions: b symmetric and positive definite; for all i, j, k, l
    sum_I q_Ii q_Ij = 18 b_ij,
    sum_I q_Ii q_Ij q_Ik q_Il = b_ij b_kl + b_ik b_jl + b_il b_jk;
and n <= 273 + r.
"""
import json, pathlib, sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement as cwr


def inverse_and_posdef(b):
    """Gauss-Jordan without pivoting. All pivots > 0 iff the symmetric matrix b is positive definite."""
    r = len(b)
    a = [[F(x) for x in row] + [F(i == j) for j in range(r)] for i, row in enumerate(b)]
    for c in range(r):
        if a[c][c] <= 0:
            return None
        p = a[c][c]
        a[c] = [x / p for x in a[c]]
        for i in range(r):
            if i != c and a[i][c]:
                f = a[i][c]
                a[i] = [x - f * y for x, y in zip(a[i], a[c])]
    return [row[r:] for row in a]


def check(q, b):
    is_int = lambda x: type(x) is int
    r, n = len(b), len(q)
    if r == 0 or any(len(v) != r for v in q) or any(len(v) != r for v in b):
        return {"valid": False, "reason": "shape"}
    if not all(is_int(x) for v in q + b for x in v):
        return {"valid": False, "reason": "entries must be integers"}
    if any(b[i][j] != b[j][i] for i in range(r) for j in range(r)):
        return {"valid": False, "reason": "b not symmetric"}
    inv = inverse_and_posdef(b)
    if inv is None:
        return {"valid": False, "reason": "b not positive definite"}
    if n > 273 + r:
        return {"valid": False, "reason": "gravitational anomaly: n > 273 + r"}
    col = list(zip(*q))
    prod = {(i, j): [x * y for x, y in zip(col[i], col[j])] for i, j in cwr(range(r), 2)}
    for (i, j), v in prod.items():
        if sum(v) != 18 * b[i][j]:
            return {"valid": False, "reason": f"quadratic equation {(i, j)}"}
    for i, j, k, l in cwr(range(r), 4):
        s = sum(x * y for x, y in zip(prod[i, j], prod[k, l]))
        if s != b[i][j] * b[k][l] + b[i][k] * b[j][l] + b[i][l] * b[j][k]:
            return {"valid": False, "reason": f"quartic equation {(i, j, k, l)}"}
    # basis-independent invariants: values q_I . b^-1 . q_J
    w = [[sum(inv[i][j] * v[j] for j in range(r) if v[j]) for i in range(r)] for v in q]
    dot = lambda I, J: sum(x * y for x, y in zip(q[I], w[J]) if x)
    norms = Counter(dot(I, I) for I in range(n))
    pairs = Counter(abs(dot(I, J)) for I, J in combinations(range(n), 2))
    show = lambda c: {str(k): c[k] for k in sorted(c)}
    return {"valid": True, "rank": r, "charged_hypers": sum(any(v) for v in q), "n": n,
            "neutral_hypers": 273 + r - n, "norms": show(norms), "abs_inner_products": show(pairs)}


def selftest(q, b):
    """Constructed wrong answers must be rejected; restrictions to fewer U(1)s must pass."""
    r = len(b)
    bad = {}
    m = [v[:] for v in q]; m[-1][0] *= -1; bad["one sign flipped"] = (m, b)
    m = [v[:] for v in q]; m[0][0] = 5; bad["one charge changed"] = (m, b)
    bad["one hyper removed"] = (q[1:], b)
    bad["one neutral hyper too many"] = (q + [[0] * r], b)
    bad["b not positive definite"] = (q, [[-x for x in v] for v in b])
    # a degenerate copy: an 18th U(1) equal to the first one
    bad["dependent 18th U(1)"] = ([v + [v[0]] for v in q], [v + [v[0]] for v in b] + [b[0] + [b[0][0]]])
    ok = True
    for name, (x, y) in bad.items():
        res = check(x, y)
        ok &= not res["valid"]
        print("  rejected" if not res["valid"] else "  ACCEPTED (error)", "-", name, "-", res.get("reason"))
    good = []
    for s in range(1, r + 1):
        res = check([v[:s] for v in q if any(v[:s])], [v[:s] for v in b[:s]])
        good.append(res["valid"] and res["n"] == 256 + 2 * s)
    print("  restrictions to the first s U(1)s, n = 256 + 2s, valid for s = 1..17:", all(good))
    return ok and all(good)


def upper_bound_arithmetic():
    """Ranks allowed by 324 r <= n (r+2), r (r+1) <= 2 n, n <= 273 + r."""
    return [r for r in range(1, 1000)
            if 324 * r <= (273 + r) * (r + 2) and r * (r + 1) <= 2 * (273 + r)]


if __name__ == "__main__":
    args = sys.argv[1:]
    st = "--selftest" in args
    files = [a for a in args if a != "--selftest"]
    if st and not files:
        files = sorted(str(p) for p in (pathlib.Path(__file__).resolve().parent.parent / "data").glob("*.json"))
    ok = bool(files)
    for f in files:
        d = json.load(open(f))
        res = check(d["charges"], d["b"])
        ok &= res["valid"]
        print(pathlib.Path(f).name, json.dumps(res))
        if st:
            ok &= selftest(d["charges"], d["b"])
    a = upper_bound_arithmetic()
    print("ranks allowed by the two inequalities:", f"{a[0]}..{a[-1]}", "(consecutive)" if a == list(range(1, a[-1] + 1)) else a)
    print("ALL CHECKS PASSED" if ok else "FAILED")
    sys.exit(0 if ok else 1)
