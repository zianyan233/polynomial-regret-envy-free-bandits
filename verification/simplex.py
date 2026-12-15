"""Rational simplex with an independent primal-dual check for each result."""
from fractions import Fraction as Q


def dot(x, y):
    return sum((a*b for a, b in zip(x, y, strict=True)), Q(0))


class Program:
    """Maximize c*x subject to A*x <= b and x >= 0."""
    def __init__(self, c):
        self.c = list(map(Q, c))
        self.A, self.b = [], []

    def add(self, terms, rhs):
        row = [Q(0)] * len(self.c)
        for j, x in terms:
            row[j] += Q(x)
        self.A.append(row)
        self.b.append(Q(rhs))

    def solve(self):
        # Columns are the nonbasic variables. Each row encodes an equation
        # basic = RHS - coefficients * nonbasic. Last two rows are objectives.
        n, m = len(self.c), len(self.b)
        artificial = n + m
        B = list(range(n, n + m))
        N = [*range(n), artificial]
        D = [row + [Q(-1), b] for row, b in zip(self.A, self.b, strict=True)]
        D += [[-a for a in self.c] + [Q(0), Q(0)], [Q(0)] * n + [Q(1), Q(0)]]

        def pivot(i, j):
            u = D[i][j]
            D[i][j] = Q(1)
            D[i] = [a/u for a in D[i]]
            for k, row in enumerate(D):
                if k != i and row[j]:
                    v, row[j] = row[j], Q(0)
                    D[k] = [a-v*b for a, b in zip(row, D[i], strict=True)]
            B[i], N[j] = N[j], B[i]

        def improve(obj):
            while True:
                choices = [j for j, v in enumerate(N) if D[obj][j] < 0 and v != artificial]
                if not choices:
                    return
                j = min(choices, key=N.__getitem__)
                rows = [i for i in range(m) if D[i][j] > 0]
                if not rows:
                    raise ArithmeticError("Unbounded LP")
                pivot(min(rows, key=lambda i: (D[i][-1]/D[i][j], B[i])), j)

        i = min(range(m), key=self.b.__getitem__)
        if self.b[i] < 0:
            pivot(i, n)
            improve(m+1)
            if D[m+1][-1]:
                raise ArithmeticError("Infeasible LP")
            if artificial in B:
                i = B.index(artificial)
                for j in range(n+1):
                    if D[i][j]:
                        pivot(i, j)
                        break
        improve(m)
        x, y = [Q(0)]*n, [Q(0)]*m
        for i, v in enumerate(B):
            if v < n:
                x[v] = D[i][-1]
        for j, v in enumerate(N):
            if n <= v < n+m:
                y[v-n] = D[m][j]

        # The following is sufficient to certify optimality independently
        # of the pivot algorithm, including in degenerate cases.
        assert min(x + y) >= 0
        assert all(dot(row, x) <= b for row, b in zip(self.A, self.b, strict=True))
        assert all(dot(col, y) >= c for col, c in zip(zip(*self.A), self.c, strict=True))
        assert dot(self.c, x) == dot(self.b, y) == D[m][-1]
        return x, D[m][-1]
