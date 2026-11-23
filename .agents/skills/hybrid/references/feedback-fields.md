# Read verifier feedback

A VC (verification condition) records what must follow from an available
premise. The trace records how execution reached that boundary. Review both:
an obligation's existence alone says neither that it is valid nor that it is wrong.

## Match artifacts from one run

Read the candidate source, result.json, and execution.txt together. The result may be native schema 3,
`qcp.function-batch.v1`, `qcp.program-point-query.v1`, or `qcp.program-point-sequence.v1`. Pass the
wrapper itself to the indexer. It accepts point wrappers only when their sibling native result, complete
VC ledger, and `pending_mode` match. Older benchmarks may call the native file `hybrid-result.json`.

For the default function-batch run, pass the root wrapper itself. The indexer
finds worker results and their traces; the root need not have an execution.txt:

```bash
python3 scripts/run_symexec.py input.c --update-mode step -o /tmp/hybrid-attempt-01 --debug-json
python3 .agents/skills/hybrid/index_feedback.py /tmp/hybrid-attempt-01/result.json --out scratch/feedback-01
python3 .agents/skills/hybrid/read_feedback.py scratch/feedback-01 --page 1
```

For a single native result (for example a whole-program run), additionally pass
`--trace /path/to/the/same/run/execution.txt`. A point wrapper discovers its sibling
native result and trace; a sequence wrapper discovers its query namespaces.

Read every reported overview page and every worker/query namespace. The overview locates
records; it does not replace them. Before editing a boundary, read its raw record and trace range.
If output is truncated, continue in smaller sections. Bridge and path IDs are local to each namespace.

## Native VCs

`manual_obligations` contains obligations left by symbolic execution;
`hybrid_verification.HybridObligation` contains hybrid obligations. Link records by
`manual_vc_id` and kind rather than counting both lists as distinct problems.

- **PRE / POST:** usually the premise and target of an entailment, each with an array of paths.
  Entries are alternative states; do not conjoin their NL or heaps. `[]` means no paths;
  `null` means no native snapshot.
- **Exception:** `snapshot_role: "call-transition"` describes states before and after a call,
  not a proved entailment. `call_feedback` identifies the selected contract and argument/With/result bindings.
  Its caller POST is before result assignment and the call updater. `post_status` can be
  not-produced, partially-produced, or produced-conditionally; none proves Require or Ensure.
- **purpose:** check-NL, sl-permission, sl-fold, or pure-fact describes the obligation's purpose;
  use its actual PRE and POST to determine what must be proved.
- **bridge_id / depends_on / provisional:** track conditional execution and open dependencies.
  `provisional=false` does not mean proved.
- **source_location / target_scope:** locate a call, Assert, invariant, or return boundary.

`FunctionDerivation` records derivations between named specifications. Read currentSpecPre/Post,
derivedBySpecPre/Post, and the actual derivation VC together. Preserving the top-level text does
not establish the derivation.

## Execution trace

Follow BEFORE/AFTER events and PATH IDs. PROP contains pure facts; LOCAL maps local variables to
stack addresses; SEP contains owned resources. For example, `store(p_addr,q,int*)` says that local
p stores q, not that the object at q is owned. OPTIMISTIC_HEAP contains conditional observations
and may overlap SEP.

A single `SEP` list uses separating conjunction. The frontend may also place spatial atoms joined
by source `&&` into that list. Do not interpret them as ordinary logical conjunction to invent an
overlap counterexample: if `P(p)` owns the cell at out, it cannot share that cell with
`undef_data_at(out)` in SEP. Check the actual IR or generated Coq goal and the predicates' footprints.
An empty footprint does not imply unequal addresses.

NL labels identify origin, not immutable content. The updater changes current NL and may propose
disjointness decisions for pending resources; the executor and generated VCs control heap changes.
`NL_UNUPDATED`, `nl_current: false` and `awaiting_fragment_update` mark unavailable
construction/intermediate NL. Historical fragment entry NL is not a current premise.
See [resource transitions](resource-transitions.md).

## What does not establish success

The checker is off by default, and verification status may be absent. A missing verdict, exit code
zero, completed execution, an index without warnings, or a nonempty optimistic heap is not a proof.
For updater records, inspect `qcp.log.jsonl` or `nl_state_updates` in debug JSON.

A return check-NL PRE may still contain typed local cells that the native return_checker_wit PRE
has already removed. Check each actual premise separately; evidence for one VC cannot be borrowed
by the other.
