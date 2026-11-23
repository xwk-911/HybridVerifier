# Diagnose specification errors

## Check the evidence first

Match source, result, and trace from the same run. Confirm that the top-level contract and its
mathematical definitions are unchanged. Distinguish parsing, missing definitions, timeouts, and
other tool failures from semantic VCs. A tool failure is not diagnostic success, and an unexecuted
suffix is not reviewed code.
After a batch timeout, use the invocation receipt and inspect complete worker results and retained
point states. The batch summary can remain unsealed. Mark boundaries without feedback as uncovered.

For a failed call, first check the selected contract against the concrete
argument and object types, including allocators and callbacks. Then check each
required logical witness and the resources that cross the call. An inferred
witness for the wrong contract cannot repair the call. At scalar arguments and
returns, compare the C conversion with the logical value in the clause. Check
signedness, width and representability, and verify the caller can supply any
added helper premise. See [writing specifications](writing-specifications.md).

Resolve names in the C and logical scope of the actual annotation. An inner C
local can shadow an entry list witness, so indexing that name then refers to a
program variable. Before that scope, introduce a fresh logical alias using the
supported existential/`Given` bindings. Retain its equality through full cutpoints
and check its type and binding in the emitted PRE. Renaming a token alone does
not introduce a witness.

Check coverage per defined function, including callbacks passed to a library call.
For a function with no exported obligations, look for evidence that its body was
verified. A library contract can discharge the caller's obligations while leaving
the callback unchecked.
Check which argument aliases the callback's caller rules out. Where two arguments
can name the same object, cover that case with one owned object and the distinct
case with separate ownership.

## Reason at each suspect boundary

1. **Identify the target.** Read the raw VC's location, PRE, POST, and paths. Use the actual target,
   not the specification you expected to see.
   Split NL into value, bound, ownership and entry/current claims; check the scope of
   "each", "some", and global minima/maxima. If the raw VC has no NL target, use its source
   location and matching source version to recover the declared NL; record the empty projection
   rather than attributing the recovered target to the checker.
   Check quantified index domains against the actual indexing definition.
   A total list lookup can map negative indices to a valid cell instead of
   returning the default. An unbounded "unchanged outside this interval"
   formula may then constrain cells inside the interval. Restrict it to the
   intended valid indices when the semantics requires that restriction;
   do not assume every out-of-range index denotes a distinct missing cell.
   Compare original entailments with strategy-reduced or split goals. After a write, recheck
   quantified claims over changed values: a discharged residual may omit an obligation from
   the original target. If so, record an export/solver coverage issue and inspect the original
   transition. A residual proof alone does not validate the clause.
2. **Account for the premise.** For each target fact and resource, identify its available premise
   and predicate definition. Read the preceding call, cutpoint, or write as needed. Follow
   `depends_on` to locate the source of conditional assumptions.
   When a write extends an initialized range, check that the back-edge PRE retains the
   value at the newly written index. A shape-only predicate can own that cell while hiding
   its contents. If the value disappeared, locate the fold or update that hid it and retain
   a value-carrying cell or array witness through that transition.
   After a read, trace its returned value to the exact owned cell and the logical
   model used by the target. If only a fresh read value remains, test whether PRE
   permits it to differ from the model; an owned array footprint alone is not that equality.
   At an exit, compare the target's entry parameters with the current values and logical aliases
   in PRE. Check whether their equality survives a full cutpoint. Confirm the variable bindings
   before trying different values for different printed names. If the output omits the bindings,
   record the evidence gap.
   Do this at loop initialization, back edges and exits, and helper calls while still in NL.
   Review a helper at every entry allowed by its own Require, not just the
   initial call you expect. Recursive partitioning may establish a shared
   context that a stronger counting or ordering Ensure needs. Either state
   that context in the helper contract and prove each caller establishes it,
   or use an effect relation valid for the more general entries. A concrete
   failing helper call does not establish reachability from the fixed solver
   entry; report that distinction explicitly.
   In nested initialization or table construction, evaluate claims at the first
   loop head, with only the prefix actually written. A theorem about the completed
   result need not hold for an unfinished table. For append-then-update code, inspect
   the intermediate phase as well as the outer loop head; its progress relation may differ.
   Test the zero-iteration exit too. At a loop exit, work backward from the
   first use of a historical fact. Test whether the invariant and exit guard
   permit a state that loses it, such as an unfinished search that has forgotten
   a still-relevant candidate. A branch that precedes a loop does not survive
   its invariant automatically: retain the needed entry witness or conditional fact,
   rather than assuming the body ran or retaining a guard that the body invalidates.
   For a nested scan, interpret boundaries relative to its enclosing segment.
   Reaching that segment's end is valid even when the next segment starts with
   the same value; a global adjacent-value change may be a stronger condition
   than the local boundary the algorithm needs.
   Try a small valuation satisfying the complete PRE, including ownership and path guards;
   execute only the recorded effects and test each target claim. Never use the target as its own premise.
3. **Classify the finding.**
   - Specification error: demonstrate the conflicting clause using actual definitions and effects.
     Label a counterexample as an abstract VC failure or a reachable violation; a state satisfying
     an abstract PRE alone establishes only the former.
   - Missing premise: identify the absent fact and who must establish it; do not silently strengthen
     the fixed top-level Require.
   - Missing formal step: the semantics supports the target, but unfolding, folding, retained pure
     facts, or resource reconstruction is still needed.
     If a safety VC lacks a justified NL bound, preserve the bound in the formal part of the mixed
     assertion and recheck the affected paths.
   - Tool/interface issue: identify the missing definition, syntax support, model capability, or run result.
   - Unknown: retain uncertainty when evidence cannot establish either validity or an error.
4. **Propose a repair.** Make the smallest change supported by the semantics, check analogous
   boundaries, and rerun. Report a conflict in a fixed top-level contract without changing it yourself.

A different reference answer, solver unknown, an optimistic heap, or an open goal alone does not
establish a specification error. Distinguish equivalent encodings, incomplete automation, and
invalid specifications.

A countermodel of an abstract VC may show an insufficient invariant without being a reachable
program error. Record which is established; use a concrete execution or an inductive argument
when claiming a reachable violation. Trace the failed claim through earlier snapshots and changed
predicate definitions, rather than treating the first tool error as its introduction.

Judge the NL claim using the entry contract and recorded effects. When they establish it
along the reviewed path, record the claim as supported and keep it. Report any historical
premise missing from the emitted VC separately as a projection or retention gap. For a
wrapper goal, inspect its referenced definitions before classifying it. If the definitions
are unavailable, record the evidence gap.

## Two diagnostic examples

- A DP offset is a per-state optimum minus a baseline. With two identical tasks, cold cost 10
  and hot cost 1, one transition can produce offsets `[0, 9]`. Their minimum is nonpositive,
  but not every finite offset is. Check the array write and back-edge state to detect this
  global-to-pointwise strengthening before translating the NL invariant.
- `IntArray::undef_full(p, 1)` can entail `undef_data_at(p, int)`. A failed scalar write may
  need predicate unfolding, not stronger ownership. Inspect the definition and resource VC;
  an optimistic read or a missing native cell alone is not a memory-error counterexample.

If an updater deletes a resource description, locate the actual delete/update and scope event.
Conservative forgetting may lose precision without violating soundness. Consider separating
long-lived input ownership from short-lived local variables or loop progress into different NL
clauses, then rerun and check that the final VC has sufficient premises.

Before assigning proofs, inspect the formal projection of the reviewed boundaries.
Check the whole entailment, including its spatial target and any split spatial
goal. In QCP's precise heap model, an owned local cell cannot simply disappear
into `emp`; proving the pure conjunct alone does not discharge that obligation.
For alternatives, establish one complete target, not its pure and spatial parts
from different alternatives. Retain required storage at the responsible cutpoint.
If removing NL also removes a needed value, bound or local slot, trace where it was
last available and retain a justified formal premise; do not start a long proof
search from an insufficient PRE. If the same VC is supported and the obstruction
is only normalization or predicate unfolding, repair that proof step instead of
redesigning the specification. Changing definitions requires a fresh export before
the proof check; proof success must refer to that export.

Preserve the matching generated `*_proof_auto.v` file.
Keep manual proofs and supporting lemmas in their case files,
then re-export and run the standard checker.

## Useful investigation directions

- Callee Require exceeds what the caller supplies, or Ensure omits resources needed after the call.
- An invariant fails initialization or preservation, or does not imply the exit requirement.
- In nested traversals, distinguish processed items from discovered-but-unprocessed items.
  Test an inner cursor's freshness and capacity against its entry PRE, including the outer Inv,
  path guards and recorded setup effects.
- Entry/current values are confused; witnesses or guards are lost; a result branch is wrong.
- After a full cutpoint, match live locals in `LOCAL` with their slots in `SEP`. Array ownership can
  survive while scalar slots needed at scope exit disappear. Retain their actual value or storage facts.
- Stale NL or cached resources remain in use after consumption or a write.

These are investigation directions, not presumed bugs. For a supported candidate, explain why its
key VCs hold as well.

## Keep the report short

For each issue, record location/clause, classification, VC ID or JSON pointer and trace lines,
reasoning or counterexample, and repair. List uncovered and unknown boundaries separately.
"Add an assertion" is not an explanation of the cause.

When the task asks only for diagnosis, do not expand it into rewriting all specifications or
completing every Coq proof.
