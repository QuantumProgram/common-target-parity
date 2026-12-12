"""Exact computational-basis checks for the diagonal synthesis section.

A CNOT is a pair (control, target). An Rz gate is (wire, angle, None),
where angle is measured in twelfths of a turn. Amplitudes are powers of
exp(2 pi i / 24), so the entire calculation uses integers.
"""

from code_family import gray_steps


def rz(wire, angle):
    return (wire, angle, None)


def phases(n, gates):
    """Simulate each input independently and require a diagonal action."""
    result = []
    for x in range(1 << n):
        y, phase = x, 0
        for gate in gates:
            if len(gate) == 2:
                source, target = gate
                assert 0 <= source < n and 0 <= target < n and source != target
                y ^= ((y >> source) & 1) << target
            else:
                wire, angle, _ = gate
                assert 0 <= wire < n
                phase += angle if (y >> wire) & 1 else -angle
        assert y == x, (x, y)
        result.append(phase % 24)
    return result


def cnot_count(gates, fixed_target=None):
    targets = [g[1] for g in gates if len(g) == 2]
    if fixed_target is not None:
        assert all(t == fixed_target for t in targets)
    return len(targets)


def check_code(m, pivot_pairs, expected_costs):
    """Each generator is the XOR of a unique pivot and a nonpivot."""
    n = m + 1
    k = len(pivot_pairs)
    target = m
    prep = [(other, pivot) for pivot, other in pivot_pairs]
    fixed, free = [], prep.copy()
    for i in gray_steps(k):
        pivot, other = pivot_pairs[i]
        fixed.extend([rz(target, 4), (pivot, target), (other, target)])
        free.extend([rz(target, 4), (pivot, target)])
    free.extend(reversed(prep))
    assert (cnot_count(fixed, target), cnot_count(free)) == expected_costs

    # Evaluate the subspace-controlled rotation directly, without a gate list.
    expected = []
    for x in range(1 << n):
        orthogonal = all(((x >> a) ^ (x >> b)) & 1 == 0 for a, b in pivot_pairs)
        angle = 4 * (1 << k) if orthogonal else 0
        expected.append((angle if x >> target else -angle) % 24)
    assert phases(n, fixed) == expected == phases(n, free)
    print(f"{n} wires: both circuits agree on all {1 << n} inputs, CNOT counts {expected_costs}.")


def relative(table):
    return [(a - table[0]) % 24 for a in table]


def check_dyadic_examples():
    # The half-turns on t and t+e0 reduce to one local rotation up to phase.
    two = [rz(1, 6), (0, 1), rz(1, 6), (0, 1)]
    local = [rz(0, 6)]
    assert relative(phases(2, two)) == relative(phases(2, local)) == [0, 12, 0, 12]

    # CZ on wires 0 and 1 has determinant one on the spectator wire 2.
    # Its first branch has exponent (1-W_0-W_1+W_{0+1})/8 in turns.
    free = [rz(0, 3), rz(1, 3), (0, 1), rz(1, -3), (0, 1)]
    fixed = [rz(2, -3), (0, 2), rz(2, 3), (1, 2),
             rz(2, -3), (0, 2), rz(2, 3), (1, 2)]
    assert cnot_count(fixed, 2) == 4 and cnot_count(free) == 2
    cz = [12 if x & 3 == 3 else 0 for x in range(8)]
    assert relative(phases(3, free)) == phases(3, fixed) == cz
    print("Half-turn cancellation and the lifted CZ agree on all inputs up to global phase.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable all checks.")
    check_code(4, [(i, 3) for i in range(3)], (16, 14))
    # At q=r=4 the code consists of four independent three-bit blocks
    # (a, b, a XOR b), one for each evaluation point.
    check_code(12, [(3*j+i, 3*j+2) for j in range(4) for i in (0, 1)], (512, 272))
    check_dyadic_examples()
