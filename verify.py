"""Exact checks for three OEIS statements: A013999 (Rubey), A192347/A192346 (Barker), A132364 (Mathar).

Standard Python 3 only.  Run:  python3 verify.py
The DATA lists are copied from the OEIS entries as of 26 November 2026.
"""
from itertools import combinations, product
from math import comb, factorial

A013999 = [1, 1, 2, 8, 42, 258, 1824, 14664, 132360, 1326120, 14606640, 175448160, 2282469840,
           31972303440, 479793807360, 7679384173440, 130586660507520, 2351111258805120,
           44679858911251200, 893744703503769600, 18771276190401504000, 413017883356110278400]
A192347 = [0, 1, 2, 11, 32, 125, 418, 1511, 5248, 18601, 65250, 230099, 809248, 2849989, 10030018,
           35311375, 124293632, 437545489, 1540200002, 5421774299, 19085364000, 67183428301,
           236495292002, 832498651511, 2930516834432, 10315851565625]
A132364 = [1, 0, 1, 1, 3, 7, 20, 59, 184, 593, 1964, 6642, 22845, 79667, 281037, 1001092, 3595865,
           13009673, 47366251, 173415176, 638044203, 2357941142, 8748646386, 32576869203,
           121701491701, 456012458965, 1713339737086, 6453584646837, 24364925260024, 92185136438942]


# ---------------------------------------------------------------- A013999
def acyclic_orientations(m):
    """Brute force: acyclic orientations of the complement of the path on m vertices."""
    edges = [(i, j) for i, j in combinations(range(m), 2) if j - i > 1]
    count = 0
    for bits in product((0, 1), repeat=len(edges)):
        out = {v: [] for v in range(m)}
        for (i, j), b in zip(edges, bits):
            out[j if b else i].append(i if b else j)
        left = set(range(m))
        while left:                                   # repeatedly remove sinks
            sinks = [v for v in left if not any(w in left for w in out[v])]
            if not sinks:
                break
            left -= set(sinks)
        count += not left
    return count


def rubey_sum(m):
    """sum_k (-1)^k C(m-k, k) (m-k)!  =  (-1)^m * chromatic polynomial at -1."""
    return sum((-1) ** k * comb(m - k, k) * factorial(m - k) for k in range(m // 2 + 1))


def colourings(m, q):
    """Proper q-colourings of the complement of the path, by brute force."""
    edges = [(i, j) for i, j in combinations(range(m), 2) if j - i > 1]
    return sum(all(c[i] != c[j] for i, j in edges) for c in product(range(q), repeat=m))


def falling(q, j):
    r = 1
    for t in range(j):
        r *= q - t
    return r


# ---------------------------------------------------------------- A192347
def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def p_poly(n):
    """p(n,x) = ((x+d)^n + (x-d)^n)/2 with d^2 = x+2, from the binomial theorem."""
    total = [0]
    for j in range(0, n + 1, 2):
        term = [comb(n, j)]
        for _ in range(n - j):
            term = pmul(term, [0, 1])
        for _ in range(j // 2):
            term = pmul(term, [2, 1])
        total = padd(total, term)
    return total


def reduce_poly(p):
    """Replace x^2 by x+1 until the degree is at most 1."""
    p = p[:] + [0, 0]
    for i in range(len(p) - 1, 1, -1):
        p[i - 1] += p[i]
        p[i - 2] += p[i]
        p[i] = 0
    return p[0], p[1]


# ---------------------------------------------------------------- A132364
def series_a132364(n):
    """Coefficients of 1/(1 - x^2 c(x)), c the Catalan generating function."""
    cat = [comb(2 * i, i) // (i + 1) for i in range(n)]
    f = [0, 0] + cat                                  # x^2 c(x)
    a = [1]
    for k in range(1, n):
        a.append(sum(f[i] * a[k - i] for i in range(2, k + 1)))
    return a


if __name__ == '__main__':
    # A013999: Rubey's conjecture
    for m in range(1, 8):
        assert acyclic_orientations(m) == rubey_sum(m) == A013999[m - 1], m
        for q in range(1, 5):
            if m <= 6:
                assert colourings(m, q) == sum(comb(m - k, k) * falling(q, m - k) for k in range(m // 2 + 1))
    assert [rubey_sum(m) for m in range(1, 23)] == A013999
    for n in range(23):                               # coefficient of x^n in sum_j j! (x(1-x))^j
        assert sum(factorial(j) * (-1) ** (n - j) * comb(j, n - j) for j in range(n + 1)) == rubey_sum(n)
    print('A013999: acyclic orientations of the complement of P_m, m = 1..7, by brute force; '
          'chromatic polynomial; all 22 terms')

    # A192347 and A192346: Barker's recurrence
    const, lin = zip(*(reduce_poly(p_poly(n)) for n in range(60)))
    assert list(lin[:len(A192347)]) == A192347 and const[:4] == (1, 0, 3, 4)
    for seq in (const, lin):
        for n in range(4, 60):
            assert seq[n] == 2 * seq[n - 1] + 6 * seq[n - 2] - 2 * seq[n - 3] - seq[n - 4]
    num = [0, 1, 0, 1]                                # x + x^3, for the index starting at 0
    den = [1, -2, -6, 2, 1]
    gf = []
    for n in range(60):
        gf.append((num[n] if n < 4 else 0) - sum(den[i] * gf[n - i] for i in range(1, min(n, 4) + 1)))
    assert gf == list(lin)
    num, gf = [1, -2, -3], []                         # A192346: 1 - 2x - 3x^2
    for n in range(60):
        gf.append((num[n] if n < 3 else 0) - sum(den[i] * gf[n - i] for i in range(1, min(n, 4) + 1)))
    assert gf == list(const)
    print('A192347 and A192346: definition matches the data; recurrence for both sequences, n < 60; both g.f. agree')

    # A132364: Mathar's recurrence
    a = series_a132364(300)
    assert a[:len(A132364)] == A132364
    for n in range(4, 300):
        assert ((1 - n) * a[n] + (5 * n - 11) * a[n - 1] + 2 * (5 - 2 * n) * a[n - 2]
                + (1 - n) * a[n - 3] + 2 * (2 * n - 5) * a[n - 4]) == 0, n
    print('A132364: definition matches the data; the recurrence holds for 4 <= n < 300')
