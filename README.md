# The cost of fixing a CNOT target in parity networks and diagonal synthesis

[Preprint (PDF)](preprint/main.pdf) · [Lean proofs](lean/) · [Exact checks](preprint/experiments/) · [Axiom report](lean/axioms.txt)

How much can a compiler lose by directing every CNOT to the same prescribed qubit? On $m+1$ qubits, **the worst-case ratio of optimal CNOT counts is asymptotic to $m/2$**. This holds in two models, even when both circuits are optimized for the same input problem.

For example, apply $R_z(16\pi/3)$ to the last qubit if the first four bits are all equal, and act trivially otherwise. This diagonal gate takes exactly **16 CNOTs** with the last target fixed and **14 CNOTs** with unrestricted targets.

## What is being optimized?

All pairs of distinct wires can interact. The wires are labelled, with no ancillas, measurements or free permutations. Only CNOTs contribute to the cost.

- **Closed parity networks.** Every requested XOR contains the last input bit. Each requested parity must occur on a wire at some point, and the network must restore the original bits. Let $R_m$ be the largest ratio of fixed-target to unrestricted minimum length.
- **Exact diagonal synthesis.** Gates are CNOTs and arbitrary single-qubit $R_z$ rotations. A circuit must implement the given diagonal unitary up to one global phase. It may change the entire phase representation. Let $Q_m$ be the supremum of the cost ratio over diagonal unitaries admitting a fixed-target implementation with positive unrestricted cost.

Theorem 1 gives $R_m\le m/2+1$ and $R_m\le Q_m\le m/2+3$. For $m\ge81$ it gives $R_m>m/2-7\sqrt m$. Hence

$$
\lim_{m\to\infty} R_m/m = \lim_{m\to\infty} Q_m/m = 1/2.
$$

These are worst-case gate counts. They do not predict average savings on application circuits or physical hardware.

## Why the gap survives phase rewrites

A fixed-target CNOT toggles one original control bit in the current parity. The optimal closed walk is a shortest Hamming tour of the requested masks. In the lower-bound examples, any two codewords are far apart. An unrestricted network can prepare a basis on the control wires, visit the codewords in Gray order with one gate per transition, then reverse the preparation.

Following [Amy, Azimzadeh and Mosca, Propositions 2.6–2.7 and Theorem 2.8](https://arxiv.org/pdf/1712.01859), apply $R_z(2\pi/3)$ once at each requested label. Any exact implementation must visit those labels, even if it uses other rotation angles. The paper also treats angles for which labels can disappear. For the general upper bound, the diagonal entries at last bit zero and the determinants of the two-dimensional blocks determine the entries at last bit one.

| Qubits | Requested parities | Fixed optimum | Unrestricted cost | Guaranteed ratio |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 8 | 16 | 14 exactly | 1.14 |
| 13 | 256 | 512 | at most 272 | 1.88 |
| 57 | 4,096 | 81,920 | at most 4,552 | 17.99 |
| 241 | 65,536 | 6,815,744 | at most 68,832 | 99.01 |

The first row uses the even-weight code. The other rows use a Reed–Solomon construction with binary inner encoding. For a code $C$ of size $N$, the corresponding diagonal gate applies $R_z(2\pi N/3)$ to the last qubit exactly when the control string belongs to the dual code. The ratios are rounded down.

## Verification coverage

| Artifact | Scope |
| --- | --- |
| [Synthesis.lean](lean/Synthesis.lean) | Computational-basis action with real angles and a global phase. `implements_iff` proves the phase-support criterion on a given CNOT list. `third_budget_iff` transfers every CNOT budget with arbitrary restrictions on the list. The file also proves the code phase formula and the pointwise reconstruction identity. |
| [Tour.lean](lean/Tour.lean) | Hamming tour averaging, the cost inequalities under the stated counting hypotheses, the separated-tour bound and the code cost comparison. |
| [Parity.lean](lean/Parity.lean) | Five-wire fixed-target lower bound for all lengths and both circuit witnesses. |
| [Python search](preprint/experiments/verify.py) and [C++ search](preprint/experiments/search.cpp) | Independent meet-in-the-middle exclusions at lengths 12 and 13. Any shorter closed solution could be padded to one of these lengths. |
| [Code family](preprint/experiments/code_family.py) | All 19 parameter pairs in the reported finite tests. The program enumerates codewords, checks distance and pivots, and replays the unrestricted networks. |
| [Diagonal circuits](preprint/experiments/diagonal.py) | Exact integer phase checks on all 32 five-qubit and 8,192 thirteen-qubit basis inputs, plus half-turn cancellation and controlled-Z examples. |

The proof of Theorem 1 combines these results with written arguments for the circuit counts, projected supports, finite-field construction and asymptotic bounds. The entire theorem has not been formalized in Lean.

## Reproduce

From the repository root, use Lean through elan, Python 3.10 or later and a C++17 compiler. The Lean toolchain and mathlib revision are pinned. The Python scripts use the standard library.

```sh
(cd lean && lake exe cache get && lake --wfail build)
python3 preprint/experiments/code_family.py
python3 preprint/experiments/diagonal.py
python3 preprint/experiments/verify.py
c++ -std=c++17 -O2 preprint/experiments/search.cpp -o /tmp/parity-search
/tmp/parity-search
```
