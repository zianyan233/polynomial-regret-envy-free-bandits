"""Exact checks of the welfare comparison and its intermediate inequalities."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from simplex import Program, dot

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def table(x, n, m):
    X = [x[i*m:(i+1)*m] for i in range(n)]
    assert all(sum(col) == 1 and min(col) >= 0 for col in zip(*X))
    return X


def base(c, n, m):
    lp = Program(c)
    for k in range(m):
        for t in [-1, 1]:
            lp.add(((i*m+k, t) for i in range(n)), t)
    return lp


def welfare(u, X):
    return sum(dot(a, x) for a, x in zip(u, X, strict=True))


def corners(p, e, a, b):
    return list(product(*(sorted({max(a, v-e), min(b, v+e)}) for v in p)))


def optimum(p, e, a, b):
    n, m = len(p), len(p[0])
    lp = base(sum(p, []), n, m)
    for i, j in permutations(range(n), 2):
        for row in corners(p[i], e, a, b):
            lp.add([(j*m+k, v) for k, v in enumerate(row)] +
                   [(i*m+k, -v) for k, v in enumerate(row)], 0)
    x, val = lp.solve()
    X = table(x, n, m)
    assert val == welfare(p, X)
    return X


def d(x, y):
    return sum(abs(a-b) for a, b in zip(x, y, strict=True))


def spread(X):
    return sum(d(x, y) for x in X for y in X)


def smooth(v, Y, r):
    n, m = len(v), len(v[0])
    diffs = [(i, j, k) for i, j in combinations(range(n), 2) for k in range(m)]
    lp = base(sum(v, []) + [-2*r]*len(diffs), n, m)
    for i, j in product(range(n), repeat=2):
        lp.add([(j*m+k, t) for k, t in enumerate(v[i])], dot(v[i], Y[i]))
    for z, (i, j, k) in enumerate(diffs, n*m):
        for t in [-1, 1]:
            lp.add([(i*m+k, t), (j*m+k, -t), (z, -1)], 0)
    x, val = lp.solve()
    X = table(x, n, m)
    assert val == welfare(v, X) - r*spread(X)
    return X


def check_mid(X, pi):
    Z = [[(a+b)/2 for a, b in zip(X[i], X[j])] for i, j in enumerate(pi)]
    assert spread(Z) + sum(d(X[i], X[j]) for i, j in enumerate(pi)) <= spread(X)


def check(name, means, e, a=Q(1), b=Q(6)):
    u = [list(map(Q, row)) for row in means]
    n, m = len(u), len(u[0])
    I = range(n)
    assert all(a <= t <= b for row in u for t in row)
    p = [[min(b, max(a, t + (-1)**(i+k)*e)) for k, t in enumerate(row)]
         for i, row in enumerate(u)]
    v = [[t/sum(row) for t in row] for row in u]
    r = 2*e*(1+b/a)/(m*a)
    Y = optimum(u, Q(0), a, b)
    X = smooth(v, Y, r)
    g = [[dot(v[i], Y[i]) - dot(v[i], X[j]) for j in I] for i in I]
    assert min(map(min, g)) >= 0
    loss = sum(g[i][i] for i in I)
    assert loss + r*spread(X) <= r*spread(Y) <= 2*n*m*r
    w = [[g[i][i] - g[i][j] + r*d(X[i], X[j]) for j in I] for i in I]
    for pi in permutations(I):
        check_mid(X, pi)
        assert sum(w[i][j] for i, j in enumerate(pi)) <= 0

    s = [Q(0)]*n
    for _ in range(n-1):
        s = [max(w[i][j] + s[j] for j in I) for i in I]
    assert all(s[i] >= w[i][j]+s[j] for i in I for j in I)
    assert min(s) >= 0 and max(s) <= loss + n*r*m <= 3*n*r*m
    A = [[(t+s[i])/(1+sum(s)) for t in X[i]] for i in I]
    assert all(sum(col) == 1 and min(col) >= 0 for col in zip(*A))
    Z = optimum(p, e, a, b)
    for i in I:
        for row in corners(p[i], e, a, b):
            q = [t/sum(row) for t in row]
            assert max(abs(q[k]-v[i][k]) for k in range(m)) <= r
            for T in (A, Z):
                assert all(dot(row, T[j]) <= dot(row, T[i]) for j in I)
        assert all(dot(u[i], Z[j]) <= dot(u[i], Z[i]) for j in I)
    limit = m*b*r*(2*n+3*n*n)*m
    assert 0 <= welfare(u, Y)-welfare(u, A) <= limit
    delta = welfare(u, Y)-welfare(u, Z)
    assert 0 <= delta <= limit+2*m*e
    if name == "binding envy":
        assert Y[0] == [Q(1), Q(1, 4)]
        assert Z[0] == [Q(1), (1-e)/4]
        assert delta == e/2
    print(f"{name:<21} n={n} m={m}  loss={loss}  sum(s)={sum(s)}  commit gap={delta}")
    return loss > 0, sum(s) > 0, delta > 0


def main():
    count = 0
    for n in range(1, 6):
        perms = list(permutations(range(n)))
        for x in product((Q(0), Q(1), Q(3)), repeat=n):
            for pi in perms:
                check_mid([[a] for a in x], pi)
                count += 1
    print(f"Midpoint inequality passed on {count} scalar vector/permutation pairs")
    small = Q(1, 10000)
    cases = [
        ("singleton", [[1]], Q(1, 2)),
        ("one type", [[2], [4], [6]], small),
        ("identical directions", [[1, 2], [2, 4], [3, 6]], small),
        ("binding envy", [[5, 4], [1, 2]], small),
        ("unequal masses", [[2, 5], [4, 3], [5, 6]], small),
        ("near tie", [[3, 3], [3, 3+small], [3+small, 3]], small),
        ("cyclic ties", [[5, 5, 1], [1, 5, 5], [5, 1, 5]], small),
        ("duplicate rows", [[4, 5], [4, 5], [2, 1], [6, 3]], small),
        ("tight confidence", [[2, 3, 4], [6, 1, 2], [3, 4, 5]], Q(0)),
        ("large radius", [[1, 6], [6, 1], [2, 2]], Q(4)),
    ]
    flags = [check(*case) for case in cases]
    assert all(any(col) for col in zip(*flags))
    # Check the algebra of the exploration schedule. Treat L as a positive
    # scalar. Cube comparisons implement rounding exactly, including the cap.
    schedules = pure = 0
    for n, m, L, T, d in product([1, 3, 17], [1, 7], [2, 19],
                                 [1, 50, 10**9, 10**30], [Q(1, 100), Q(4)]):
        b, a = Q(6), Q(1)
        C = 2+2*(b/a)*(1+b/a)*(2*n+3*n**2)
        H = n*m*L*max(Q(8), (2*C*d/b)**2)
        F3 = H*T**2
        lo, hi = 0, T
        while hi-lo > 1:
            mid = (lo+hi)//2
            if mid**3 < F3:
                lo = mid
            else:
                hi = mid
        N = hi
        assert (N-1)**3 < F3
        schedules += 1
        if N == T:
            pure += 1
            continue
        assert N**3 >= F3 and N >= 8*n*m*L
        e2 = 4*d**2*n*m*L/N
        # (T*C*epsilon)^2 <= (b*F)^2, cubed to avoid all radicals.
        assert (T**2*C**2*e2)**3 <= b**6 * F3**2
    assert 0 < pure < schedules
    print(f"Schedule checks passed on {schedules} inputs, {pure} pure exploration")
    print(f"PASS  {len(cases)} scenarios, {3*len(cases)} LPs certified by rational primal/dual equality")


if __name__ == "__main__":
    main()
