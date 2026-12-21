"""Self-contained exact linear-algebra helpers for paper5 verifiers.

Provides modular Gaussian-elimination rank over F_p for rectangular matrices.
"""


def rank(A, p, n=None):
    """Return the rank of A over F_p.

    A is a list of rows with integer (or rational-like) entries.  The optional
    third argument n is the expected number of columns and is checked for
    consistency; it does not change the result.
    """
    rows = [[int(x) % p for x in row] for row in A]
    if not rows:
        return 0
    if n is None:
        n = len(rows[0])
    else:
        assert all(len(row) == n for row in rows)
    m = len(rows)
    r = 0
    for c in range(n):
        pivot = None
        for i in range(r, m):
            if rows[i][c]:
                pivot = i
                break
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        inv = pow(rows[r][c], -1, p)
        pivot_row = rows[r]
        for i in range(r + 1, m):
            row = rows[i]
            if row[c]:
                factor = row[c] * inv % p
                for j in range(c, n):
                    row[j] = (row[j] - factor * pivot_row[j]) % p
        r += 1
        if r == m:
            break
    return r
