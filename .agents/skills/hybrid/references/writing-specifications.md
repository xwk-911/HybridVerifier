# Write NL and mixed specifications

Keep the supplied C implementation, top-level contract and mathematical
definitions fixed. Use NL for helper contracts and invariants whose meaning is
understood but whose formal encoding is still being developed.

## Annotation forms

NL is a frontend assertion with a double-quoted string:

```c
/*@ Require NL("p owns a writable integer cell containing the entry value.")
    Ensure NL("The same cell is returned with its value increased by one.") */
```

Place the contract where the frontend expects a function specification. In a
function body, use these forms according to the boundary you intend:

```c
/*@ Inv NL("The processed prefix is sorted and the remaining cells are owned.") */
/*@ NL("The cell at p still contains the value read before this statement.") */
/*@ Assert NL("The complete state required after this cutpoint.") */
```

`Inv` describes the loop-head state. A bare NL annotation is a partial assertion;
the straight-line NL-only form can retain the incoming frame and add the target.
`Assert` is a full cutpoint: the target replaces the state according to the
ordinary assertion rule. Every new assertion still has a VC against its frozen
input. Writing a sentence does not prove it or unfold a symbolic predicate.

## State facts precisely

Name the objects, values, bounds and owned resources. Say whether a value is the
function-entry value, a saved value, or the current value. In Ensure, describe
the result and resources returned to the caller. In an invariant, include what
the next iteration and loop exit need, not only the progress measure.

Split independent facts into clauses when they change at different times:

```c
/*@ Inv NL("The input array remains allocated and owned.") &&
        NL("The first i entries have been processed; 0 <= i <= n.") */
```

Check the actual definitions and active path. A previous true branch condition
can become false after a write; source text alone does not establish which
branch executed. The updater may revise or remove current NL. Origin labels
such as `[function-pre]` do not make a clause immutable. Inspect its actual
output, including claims about nullness, sizes, ownership and unchanged values.

## Calls, alternatives and witnesses

Require states what the caller must supply and what the call consumes. Ensure
states what the call produces. An unavailable callee body remains an assumed
interface; a successful caller analysis does not verify that implementation.
Ensure describes returns and does not guarantee termination.

For disjunctions, keep each branch's symbolic facts and NL together. For every
input alternative, one complete target alternative must hold; do not prove the
symbolic part using one branch and the NL part using another. Unsupported NL
positions, including negation/implication and either side of `which implies`,
are rejected. A bare partial NL disjunction can hit the frontend's existing
cardinality limit; do not treat that error as successful analysis.

Check `With` variables, argument substitution and existential scopes. A With
used only in Ensure is not automatically an existential output. A provisional
fresh value does not establish a relation to the caller's logical values;
inspect `call_feedback` and the underlying obligation.

## Turn feedback into a formal specification

Run the candidate, review helper contracts together with callers, then formalize
loop invariants and local transformations. Preserve the facts and storage needed
at the next boundary. Use [resource transitions](resource-transitions.md) for
ownership/Fresh/cutpoints and [translation checks](translation-checks.md) before
replacing NL with formal assertions. For a suspected error, use
[diagnosis](diagnosis.md); an open VC alone is not a counterexample.
