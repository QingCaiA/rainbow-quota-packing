"""Finite checks and integer certificates. None is used by Lean."""
from math import comb


def partitions(n, lo=1):
    if n == 0:
        yield ()
    for t in range(lo, n + 1):
        for tail in partitions(n - t, t):
            yield (t,) + tail


def attainable(weights, k):
    possible = {(0,) * k}
    for v in weights:
        possible = {a[:i] + (a[i]+v,) + a[i+1:]
                    for a in possible for i in range(k)}
    return possible


def prefix(weights, k):
    return all(sum(u for u in weights if u < t) >= (k-1)*(t-1)
               for t in weights)


def finite():
    cases = 0
    for n in range(11):
        for k in range(1, 7):
            for w in partitions(n):
                ok = len(attainable(w, k)) == comb(n+k-1, k-1)
                if prefix(w, k) != ok:
                    raise ArithmeticError((w, k))
                cases += 1
    print(f"Fixed payments: {cases} exhaustive comparisons passed.")
    w = (1, 1, 1, 1, 3)
    demand = (2, 2, 1, 1, 1)
    assert all(sum(u for u in w if u <= s) >= 4*s
               for s in range(sum(w)//4 + 1))
    assert sum(w) == sum(demand) and demand not in attainable(w, 5)
    print(f"Truncated test passes for {w} but demand {demand} fails.")


def certificate(p):
    k = 2**1024
    # Test the upper hypothesis on powers of two with log(2) >= 1/2.
    for j in range(6, 513):
        r = 2**j
        if 256*(k//r**p + 1) <= r*r*j:
            break
    else:
        raise ArithmeticError("no candidate")
    assert p <= k and r*r <= k
    # A separate lower witness. 1 + bit_length bounds 1 + natural log.
    u = 2**(1014//(p+2))
    P = 2*(p+1)
    B = 16384*P
    n = k*u//(B*(p+1))
    m = k//P
    t = (u*u*1024+B-1)//B
    A = n*n//k+1
    assert n >= 2*k and min(t, u, m) >= 1 and 2*(p+1)*m <= k
    assert t*u**p <= k and 2048*t*u**p <= m and 8*p*n <= m*u
    assert 1024*A*(1+n.bit_length()) <= m*t
    print(f"{p:>3} {j:>12} {n.bit_length()-1:>19} {t.bit_length()-1:>19} "
          f"{u.bit_length()-1:>12}")


if __name__ == "__main__":
    finite()
    print("k = 2^1024. Upper r and lower n, t, u use separate tests.")
    print("  p      log2(r)      floor(log2 n)       floor(log2 t)      log2(u)")
    for p in (0, 1, 2, 3, 4, 8, 16):
        certificate(p)
