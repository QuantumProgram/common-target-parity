"""Independent five-wire search with control-wire symmetry and explicit circuits."""
from collections import defaultdict
from itertools import permutations

IDENTITY = (1, 2, 4, 8, 16)
WANTED = frozenset(16 + u for u in range(16) if u.bit_count() % 2 == 0)
NEW = sorted(WANTED - {16})
MARK = {value: 1 << i for i, value in enumerate(NEW)}
ALL = (1 << len(NEW)) - 1
GATES = [(c, t) for c in range(5) for t in range(5) if c != t]


def step(frame, gate):
    c, t = gate
    rows = list(frame)
    rows[t] ^= rows[c]
    return tuple(rows)


def replay(gates):
    frame = IDENTITY
    seen = set(frame)
    for gate in gates:
        if gate not in GATES:
            raise ValueError(f"Invalid five-wire CNOT: {gate}")
        frame = step(frame, gate)
        seen.update(frame)
    if frame != IDENTITY or not WANTED <= seen:
        raise ValueError("Circuit does not restore the frame and cover all eight masks.")
    return len(gates)


def half_paths():
    """One representative per gate list up to relabelling the four controls.

    The first control wire mentioned gets label 0, the next unseen wire
    label 1, and so on, reading the source before the target of each gate.
    """
    allowed = []
    for used in range(5):
        choices = []
        for c, t in GATES:
            n = used
            for w in (c, t):
                if w == 4:
                    continue
                if w > n:
                    break
                if w == n:
                    n += 1
            else:
                choices.append(((c, t), n))
        allowed.append(choices)

    partial = set()
    maximum = 0

    def visit(frame, seen, used, depth):
        nonlocal maximum
        if depth == 6:
            maximum = max(maximum, seen.bit_count())
            if seen.bit_count() >= 3:
                partial.add((frame, seen))
            return
        for gate, next_used in allowed[used]:
            child = step(frame, gate)
            visit(child, seen | MARK.get(child[gate[1]], 0), next_used, depth + 1)

    visit(IDENTITY, 0, 0, 0)
    if maximum != 4:
        raise RuntimeError(f"Half-path maximum {maximum} invalidates the retention threshold.")
    return maximum, partial


def expand_labels(partial):
    by_frame = defaultdict(set)
    for perm in permutations(range(4)):
        wires = (*perm, 4)
        masks = [sum(1 << wires[i] for i in range(5) if mask & (1 << i))
                 for mask in range(32)]
        seen_map = [sum(MARK[masks[value]] for i, value in enumerate(NEW)
                        if seen & (1 << i)) for seen in range(128)]
        for frame, seen in partial:
            renamed = [0] * 5
            for i, row in enumerate(frame):
                renamed[wires[i]] = masks[row]
            by_frame[tuple(renamed)].add(seen_map[seen])
    return by_frame


def check_next_instance():
    m = 5
    initial = tuple(1 << i for i in range(m + 1))
    wanted = {initial[-1] + u for u in range(1 << m) if u.bit_count() % 2 == 0}
    prepare = [(m - 1, i) for i in range(m - 1)]
    gray = [i ^ (i >> 1) for i in range(1 << (m - 1))]
    sweep = [((a ^ b).bit_length() - 1, m) for a, b in zip(gray, gray[1:] + gray[:1])]
    gates = prepare + sweep + prepare[::-1]
    frame = initial
    seen = set(initial)
    for gate in gates:
        frame = step(frame, gate)
        seen.update(frame)
    if len(gates) != 24 or frame != initial or not wanted <= seen:
        raise ValueError("The proposed six-wire construction failed verification.")
    print("Six-wire upper bound checked: 24 gates, all 16 masks, identity restored.")


def exhaustive_check():
    maximum, partial = half_paths()
    profiles = expand_labels(partial)
    if len(profiles) != 92679 or sum(map(len, profiles.values())) != 130806:
        raise RuntimeError("The retained records disagree with the paper.")

    def compatible(left, right):
        return any(a | b == ALL for a in left for b in right)

    for frame, left in profiles.items():
        if compatible(left, left):
            raise RuntimeError(f"Found a length-12 solution meeting at {frame}.")
        for gate in GATES:
            right = profiles.get(step(frame, gate))
            if right and compatible(left, right):
                raise RuntimeError(f"Found a length-13 solution at {frame} with middle gate {gate}.")
    print(f"Maximum new marks in six gates = {maximum}")
    print(f"Retained frames = {len(profiles)}")
    print(f"Retained (frame, mask) pairs = {sum(map(len, profiles.values()))}")
    print("No closed covering walk of length 12 or 13.")


if __name__ == "__main__":
    fixed = [(i, 4) for i in (0, 1, 0, 2, 0, 1, 0, 3) * 2]
    prep = [(3, j) for j in (0, 1, 2)]
    sweep = [(i, 4) for i in (0, 1, 0, 2, 0, 1, 0, 2)]
    print(f"Checked fixed and unrestricted constructions of lengths {replay(fixed)} "
          f"and {replay(prep + sweep + prep[::-1])}.")
    exhaustive_check()
    check_next_instance()
