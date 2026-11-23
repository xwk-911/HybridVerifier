# Three specification bugs

The paired symbolic and hybrid insertion-sort examples have the same C
implementation and function contracts. The hybrid version expresses the two
loop invariants in NL. The fixed top-level contract requires a sorted
permutation of the input list.

The helper specification contains three deliberate errors:

1. **Missing write permission:** Require omits the new node's `next` field.
2. **Missing returned ownership:** Ensure omits the returned list resource. A
   diagnostic read by the caller exposes the missing permission.
3. **Unsupported strict ordering:** inserting `1` into `[1]` yields `[1,1]`.
   Remove the extra strict-order promise; changing `<` to `<=` still overstates
   the helper contract for arbitrary unsorted inputs.

Run from the repository root:

```sh
python3 scripts/run_hybrid_three_bug_demo.py
```

It writes paired outputs under `out/three_bugs` and refreshes ordinary evidence
comments in the two input files. Trace mode makes no model requests and does
not validate NL. Configure `updater.json` and add `--real-updater` for real updates.

The VCs, input snapshots and execution logs are the evidence. Optimistic
permissions and pure goals remain obligations. A zero exit code does not prove
the deliberately incorrect specifications.
