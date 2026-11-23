# Choose execution mode and resource policy

`--update-mode` chooses how NL is treated. `--update-policy` separately chooses
when the updater is called. `--pending-mode` controls uncertain resource retention.
Changing one does not implicitly select the others.

## Mixed or gradual

- `--update-mode step`: mixed execution using the configured updater command.
  The name `step` here does not require a call after every event.
- `--update-mode gradual`: no NL updater or NL checker calls, including inherited
  checker settings. Current NL is forgotten after transitions. Frozen entry
  assumptions, assertion/invariant targets, symbolic checks and proof debts remain.
  No updater configuration is required; combining this mode with an explicit
  updater configuration or checker command is rejected.

Choose the mode for each analysis and record it. Standalone `run_symexec.py`
preserves environment/default update settings when the flag is omitted; explicit
`step` avoids ambiguity. The query launcher's update mode defaults to `step`. The evaluation
controller instead uses `config.json`'s `symexec.update_mode` when omitted
(`step` if absent), and records an explicit per-call override. These are different
entrypoints; use the task's supplied script. See [running the verifier](running-verifier.md).

Native `off`, `trace` and mock modes are diagnostics. Trace can retain NL for
inspection; it does not have formal gradual's forgetting semantics. A timeout
or provider failure remains a failure in the selected mode.

## Update scheduling

The launchers and new evaluation run configurations default to `boundary`.
Standalone `run_symexec.py` preserves an explicit `QCP_HYBRID_UPDATE_POLICY`;
an explicit flag overrides it. Existing evaluation runs keep their configured
policy and frozen verifier image. Raw native execution without a launcher
retains its historical scheduling rules.

`step` requests ordinary per-event updates. `point` skips eligible
branch-selection updates; calls, expressions and memory effects keep their
ordinary rules. `fragment` batches admitted operations while C execution and
VC generation remain sequential. It also avoids some redundant updates at
read-only expressions and unchanged NL-only boundaries. `fragment` remains
supported for explicit selection and comparisons; it is not deprecated.

`boundary` carries an ordered symbolic block across ordinary statements,
branches and scope changes. It refreshes NL at loop entry/back/exit, actual
call-before/after, function return, explicit specifications and requested point
observations. All arrivals at the same boundary phase share one query, with
separate path premises and replies. Installing a partial invariant/assertion
can require a second batch after the native target construction; it must not
reuse the incoming state as the constructed target. C execution and VC
generation still occur for every event/path.

With native workers, boundary arrivals rendezvous before acquiring an updater
permit. Functions are scheduled automatically within resource limits; transient
resource/provider failures reduce admission and allow bounded retries within the
original deadline. Explicit CLI function/task/updater limits remain diagnostic
overrides; evaluation does not forward legacy fixed limits. `--branch-jobs`
controls native branch workers and `--path-updater-jobs` caps ready boundary batches.
Assignment destinations and selected call contracts remain path-local when
shared call/argument frontiers are batched. Call-before and call-after are separate
phases; batching never joins their assertions. A reply is validated for
every path before any patch is published. Missing/invalid replies, timeout or
cancellation fail the batch; they do not close its VCs. Coordination receipts
are under `boundary-coordination/execution-*/`, alongside ordinary updater
requests, prompts and feedback.

Between fragment or boundary updates, displayed construction NL is not a current premise.
Read `nl_current`, `nl_status` and `NL_UNUPDATED` labels, and inspect the refreshed
state at the query/boundary. Unsupported operations flush or use ordinary rules.
Gradual still makes zero requests with any scheduling policy.

## Resource PendingFrame

`--pending-mode off` is the default. Writes, consumes and lifetime changes forget
uncertain collateral resources immediately; provably unaffected resources remain.
Ordinary optimistic reads and invalidation still run, and mixed NL still updates.
Off mode does not queue restoration candidates or emit `FrameRetention` debt.

`--pending-mode on` quarantines uncertain collateral resources. They are unavailable
for reasoning until conditionally restored under frozen-PRE `FrameRetention` VCs.
Unknown, overlap or omitted decisions grant no restoration. Restored optimistic
observations remain optimistic; see [resource transitions](resource-transitions.md).

The resource switch does not control pending control-flow arrivals or checker
bridges. Results expose `pending_mode`; cache/memo/checkpoint identities bind it.
Start a fresh sequence/output when changing mode.

## What each result establishes

Analysis completion makes feedback available. Conditional continuation retains
open obligations, even with checker off. An updater reply or a valid JSON envelope
does not prove NL truth. A point result or cache hit never closes VCs.
Review the raw obligations and coverage using [feedback fields](feedback-fields.md).
Formal export and kernel proof checking are separate operations described in
[running the verifier](running-verifier.md#formal-export-and-proof-checking).
