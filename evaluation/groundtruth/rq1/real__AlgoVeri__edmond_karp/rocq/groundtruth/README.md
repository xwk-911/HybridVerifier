# Edmonds-Karp QCP/Rocq reference

The original C and both annotated/public versions have identical executable
code tokens. The original source file itself is byte-identical to the local
AlgoVeri adaptation recorded in manifest.json. The public task keeps only its
entry contract. Its result is the value of a maximum ordinary directed
nonnegative flow, including conservation and capacity constraints.

The complete unchanged C body exports 122 native obligations. All 122 have
concrete proofs, including all 41 safety fields and all 37 memory fields.
The installed `Check <: VC_Correct` module implements the whole fresh native
interface. Independent exact-type bindings cover every field; the fresh native
interface audit prints every field's assumptions and permits only the standard
QCP/Rocq framework assumptions. There are no admitted task proofs or new task
axioms. The full native proof receipt is
`evaluation/checks/extension-20261114T215235Z-1b233a93/result.json`.

Internal assertions preserve the historical BFS parent/queue snapshot, the
ready augmenting-path fact and the actual `y != s` loop-body guard. These facts
are established by the generated obligations, without changing executable C.
The bottleneck scan is related to indexed simple parent paths. Both residual
matrix stores implement a skew-flow push; the loop preserves capacity bounds
and establishes the exact final flow-value increment.

The pure foundation has 146 closed component lemmas and three independent audit
theorems. It proves the ordinary/skew flow representation bridge, cut bound and
optimality certificate, fresh BFS parent paths, the actual INT64_MAX minimum
fold, admissible reverse-chain updates and their exact flow-value increase.
Residual and return-value bounds cover the upstream simple directed graph
domain: up to 1000 vertices and capacities 0..100000, with self-loops and
antiparallel edges allowed. Pair uniqueness is the upstream simple-graph rule;
there is no extra restriction on total network capacity.

The local stdlib.h explicitly assumes successful allocation, because the
original C does not handle allocation failure. The input arrays use disjoint
read-only ownership. Free consumes complete owned blocks of either four-byte
integer or eight-byte capacity cells. These are declared libc boundary
contracts, not new implementation proofs or graph-input assumptions.

Independent ASan/UBSan/leak checks cover 130356 calls to the unchanged C:
118260 exhaustive directed capacity graphs on 2/3 vertices with every distinct
source/sink pair, 12000 deterministic random graphs and 96 structured boundary
cases. The independent oracle enumerates separating cuts; large cases include
1000-vertex chains and dense networks whose total capacity exceeds INT_MAX.
These finite checks supplement the complete native proof.

Source-bound independent evidence is in
`evaluation/checks/edmond-karp-reference-20261114/`.

Reproduce from the workspace root:

```sh
python3 evaluation/checks/edmond-karp-reference-20261114/check_current.py
python3 evaluation/maintenance/check_extension.py PV-bench --case AlgoVeri/edmond_karp --prove
```
