"""Reproduce the code-family examples in the paper with binary row operations.

Coordinates are ordered by field element x and then by nonzero binary vector y.
The final wire is the common input bit. Rows are stored as Python integers.
"""

from itertools import combinations


def multiply(a, b, q, modulus):
    """Multiply polynomial representatives in GF(q) for q a power of two."""
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & q:
            a ^= modulus
    return result


def systematic(generators, m):
    rows = list(generators)
    pivots = []
    for j in range(m):
        i = len(pivots)
        pivot = next((a for a in range(i, len(rows)) if rows[a] >> j & 1), None)
        if pivot is None:
            continue
        rows[i], rows[pivot] = rows[pivot], rows[i]
        for a in range(len(rows)):
            if a != i and rows[a] >> j & 1:
                rows[a] ^= rows[i]
        pivots.append(j)
    assert len(pivots) == len(rows)
    return rows, pivots


def gray_steps(k):
    """Indices toggled in one cyclic traversal of the binary k-cube."""
    for i in range(1, 1 << k):
        yield (i & -i).bit_length() - 1
    yield k - 1


def check(bits, modulus, r):
    q = 1 << bits
    assert 4 <= r <= q
    m, k, n = r * (q - 1), 4 * bits, q**4
    distance = (r - 3) * (q // 2)
    table = [[multiply(x, y, q, modulus) for y in range(q)] for x in range(q)]
    assert all(set(row) == set(range(q)) for row in table[1:])
    inner = [sum(((v & y).bit_count() % 2) << (y - 1) for y in range(1, q))
             for v in range(q)]

    # Each cubic vanishes on a different triple of the first four field points.
    generators = []
    for roots in combinations(range(4), 3):
        for bit in range(bits):
            word = 0
            for x in range(r):
                v = 1 << bit
                for root in roots:
                    v = table[v][x ^ root]
                word |= inner[v] << (x * (q - 1))
            assert word.bit_count() == distance
            generators.append(word)

    # A transition on the fixed target takes one CNOT per differing bit.
    requested = set()
    word = fixed = 0
    for i in gray_steps(k):
        requested.add(word)
        word ^= generators[i]
        fixed += generators[i].bit_count()
    assert word == 0 and len(requested) == n and fixed == distance * n
    assert min(w.bit_count() for w in requested if w) == distance

    rows, pivots = systematic(generators, m)
    assert pivots == [x * (q - 1) + (1 << bit) - 1 for x in range(4) for bit in range(bits)]
    assert all(row.bit_count() == distance for row in rows)
    prep = [(j, p) for p, row in zip(pivots, rows)
            for j in range(m) if j != p and row >> j & 1]
    assert all(j not in pivots for j, _ in prep)
    identity = [1 << j for j in range(m + 1)]
    frame = identity.copy()
    for j, p in prep:
        frame[p] ^= frame[j]
    assert [frame[p] for p in pivots] == rows
    visited = set()
    for i in gray_steps(k):
        visited.add(frame[m] ^ identity[m])
        frame[m] ^= frame[pivots[i]]
    for j, p in reversed(prep):
        frame[p] ^= frame[j]
    assert visited == requested and frame == identity
    length = n + 2 * len(prep)
    assert length == n + 2 * k * (distance - 1)
    print(f"m={m}, masks={n}, distance={distance}, fixed={fixed}, "
          f"unrestricted<={length}, ratio>={fixed}/{length}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the certificate checks.")
    for degree, polynomial in [(2, 0b111), (3, 0b1011), (4, 0b10011)]:
        for size in range(4, (1 << degree) + 1):
            check(degree, polynomial, size)
