# Query a point and optionally reuse work

Commands run from the directory containing `scripts/` (the repository root).
Ordinary specification checking only needs [running the verifier](running-verifier.md).
Use this guide when the task needs a source-location query or repeated analysis.

The helper below belongs to the full development checkout. Managed workspaces
may expose only `scripts/run_symexec.py` and `scripts/check_coq.py`; confirm the
available entrypoints before planning a query. If this helper is absent, use
the supplied recorded verification entrypoints. Do not bypass their capture
controller by invoking an internal helper directly.

## Query an exact source operation

```bash
python3 scripts/query_program_point.py input.c --function f --line 20 \
  --position before --update-mode gradual -o /tmp/f-line20
```

Use an actual function/line from the candidate. For mixed mode, choose
`--update-mode step` and reuse the configured updater. `-o` is required. Optional
`--column` distinguishes operations on one line. `before` observes inputs and
may stop without executing the requested operation; `after` observes outputs.

Default `--execution-scope point` parses the whole translation unit and analyzes
only the needed continuations. It retains every possible arrival, including loop
and transfer paths. `whole-function` waits for the selected function as a baseline;
its journal does not cover abrupt-transfer events such as point-mode break/goto.
The default `--deadline 120` covers syntax preflight and execution together.

Read `result.json`, its sibling `native-result.json`, `execution.txt` and
`states.jsonl` from the same output. `structure.json` and `control-slice.json`
describe syntax/control dependencies, not proofs.

- `conditional` and `point_analysis_complete: true`: the point analysis completed;
  `proof_status: not_claimed`. A whole-function baseline can report `available`.
- `not_reached`: no matching operation was observed at the requested location.
  `unreachable`: the operation exists but no state reaches it.
- `partial`, `execution_error`, `input_changed`, `dependency_error`: inspect the
  captured prefix/error and leave completion or coverage unclaimed.

`related_vcs` locates obligations at the point. `dependencies` retains emitted
prefix debts; `structural_dependencies` lists additional loop/callee/suffix work.
An early stop leaves `dependencies_complete: false`. Entry preconditions, callee
contracts and reached invariants are assumptions, not proofs of their bodies or
preservation. Feed the wrapper itself to the [feedback indexer](feedback-fields.md).

## Repeated queries

`--cache-dir DIR` enables complete observation caching. Keep output and cache
trees separate. Gradual needs no adapter declaration. Mixed mode also requires
`--cache-updater-dependencies FILE`, separate from the updater configuration:

```json
{
  "schema": "qcp.updater-cache-dependencies.v1",
  "complete": true,
  "files": ["adapter.py", "semantic-context.json"],
  "executables": ["python3", "provider-cli"]
}
```

Replace the illustrative names with all actual files/helpers, semantic model or
profile settings, and executables affecting the reply. File paths are relative
to the sidecar. `complete: true` is the adapter author's promise, not a discovered
or mechanically proved dependency inventory. Changes or invalid artifacts cause
recomputation. `--refresh-cache` bypasses lookup. A hit keeps the original state,
VCs and provenance, with no current native/updater execution.

On Linux, `--continuation-points points.json --cache-dir DIR` can continue from
a live native checkpoint within the controller's lifetime. The JSON lists later
queries, for example `[{"line": 23, "position": "after"}]`. A list selects points
in the current source; it does not edit source between queries. With
`--continuation-cache-size 4` (allowed pool sizes 2–32), multiple immutable
checkpoints and computed intervals can be retained. `from_query: 1` selects the
first query as an earlier entry. Unavailable entries fall back to cold execution.
These checkpoints are live processes, not persistent disk-resume files.

## Optional external implementation proof work

For point scope, `--implementation-dependencies FILE` maps declared callees to
external implementation/proof inputs. This is proof-only version tracking,
separate from `--reuse-callee-implementations`, which reuses caller observations
after eligible edits. Example registry:

```json
{
  "schema": "qcp.implementation-proof-dependencies.v1",
  "functions": {
    "g": {"implementation": ["g.c"], "receipts": ["g-proof.json"]}
  }
}
```

Use actual callee names and files. Paths are relative to the registry; each entry
needs an implementation file and receipts may be empty. Keep the registry and
its inputs outside output/cache trees. Missing bodies/receipts remain explicit
debt. Available source bodies are also discovered automatically; the registry
helps identify external files and does not establish linkage or contract agreement.

Read `implementation_dependencies`, `proof_refresh`,
`source_implementation_dependencies` and `source_proof_refresh`. An external
implementation edit can refresh current unproved jobs while caller execution
is reused, provided caller execution/adapter did not read that file. Otherwise
ordinary semantic invalidation applies. Unchanged jobs and success-claiming
receipts are still unvalidated (`proof_valid: false`).

## Optional source-edit policies

Most specification edits need a fresh analysis. Reuse policies are opt-in and
must pass current preflight and all input/dependency checks. In mixed mode they
also need `--updater-cache-dir DIR`, the complete dependency sidecar above, and
its exact `request_semantics` declaration:

- `--resume-literal-edits`: future, unentered signed-int32 decimal assignments in
  the current straight tail; `static-context-transition.v1`.
- `--resume-statement-edits`: future line-isolated simple statements, with unchanged
  surrounding control/declarations; `static-context-statement-transition.v1`.
- `--resume-condition-edits`: the first eligible future `if` header in a retained
  checkpoint pool, preserving bodies/control topology;
  `static-context-condition-transition.v1`.
- `--reuse-callee-bodies`: read-only caller observations after restricted
  constant-return edits in other functions; `static-context-transition.v1`.
- `--reuse-callee-implementations`: read-only caller observations after other-body
  edits under unchanged public interfaces; `contract-context-transition.v1`.
- `--reuse-unexecuted-literals`: read-only observations after isolated integer
  assignment edits outside every target-reaching CFG prefix;
  `static-context-transition.v1`.

Gradual needs no adapter/memo. Live edits require a programmatic
`NativeContinuation` or `NativeCheckpointCache`, with matching flags on both
calls and source edits between calls. Read-only reuse copies historical
observations and never resumes a native state. The declaration for one policy
does not authorize another. Live pending/effects or historical `FrameRetention`
debt forbid these cross-version transfers. Ordinary dependencies remain strict;
unsupported edits execute the current source from entry. Arbitrary CFG
insertion/deletion and pending migration are unfinished.

Confirm reuse from `cache.status`/`native_executed`, `updater_memo` counters, or
`continuation.reuse` and edit receipts. Do not infer it from elapsed time. Every
hit preserves open VCs; current callee proof jobs remain unproved.

## Optional concurrency

`--branch-jobs N --task-jobs N` enables Linux native branch workers; updater calls
have their own `--updater-jobs N` cap. Point branch workers require point scope
and cannot combine with live sequences. `--path-updater-jobs N` (1–64, default 1)
overlaps eligible independent path requests and cannot combine with live
continuations. Defaults keep branches and path updates serial. These limits are
per invocation, not a global provider quota. Read each worker/query namespace;
copied prefix debts may appear more than once.

With `--update-policy boundary`, same-frontier worker arrivals share a single
path-separated updater query; `--path-updater-jobs` instead limits independent
boundary batches. Ordinary branches do not themselves trigger updates. A point
observation explicitly refreshes its pending block, so returned NL is current.
Complete observation caching and same-source live continuation keep their
existing identity and proof-debt checks; neither establishes proof validity.
