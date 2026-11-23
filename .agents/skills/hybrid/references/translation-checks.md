# Translate NL into formal specifications

## Definitions and bindings

Read actual predicate definitions rather than guessing from names. Unfolding must expose heap
cells, pure bounds, constructor conditions, and witnesses; folding must establish them again.
An Extern Coq declaration does not provide a Coq definition, and an existing mathematical definition
does not mean that automatic unfolding strategies are registered in the frontend.

Check argument order, types, With/exists scope, and entry/current relations. A With variable used
only in Ensure is not automatically a reason to replace it with exists. Keep program values,
pointers, and logical objects distinct. Parenthesize an equality used as a separation operand,
for example `(p->value == v) * R(p)`.

## Paths and local transformations

Check whether a path is feasible before supplying permission. A full NL cutpoint may lose `y == x`
and expose an originally impossible `x == 0 && y != 0` branch. If the original PRE supports the
relation, retain a formal equality at the cutpoint and rerun. Do not discard a VC merely because
NL says that its path is impossible.

For example, inside `if (*p == 1)`:

```c
/*@ exists k, data_at(p,int,k) which implies data_at(p,int,1) */
```

The local VC may retain only the stated arbitrary k, without the enclosing guard. To use k==1,
confirm that it is in this VC's PRE and preserve its scope. Being in the true branch alone does
not establish the local entailment.

Check the numbers of which-implies pre/post alternatives and active paths, and how they correspond.
Earlier returns or filtering may change their count or order. Keep every feasible branch.

## Facts that survive formalization

Replacing a partial NL assertion with a full Assert changes the state that survives. If the task
is only to expose an existing predicate, use a justified partial unfolding (`which implies`); if a full Assert
is needed, retain storage for every program value read later, including arguments, indices and
values to be written. Check the resulting state and next statement before repeating the pattern.
Compare the cells exposed by the entry predicate with the permission demand in the feedback.
When its definition already supplies those cells, a small formal unfold can avoid a redundant NL
ownership summary. Keep uncertain helper contracts and invariants in NL; this exception only
exposes known resources and must be recorded in the boundary plan.
Inspect its VC: writing an unfolding annotation is not itself a proof.

A successful NL review does not ensure that its supporting facts remain in the formal VC.
A typed int local cell may justify a machine-integer bound; after a return VC removes that cell,
the corresponding mathematical integer may have no remaining range premise. Inspect the native
PRE and retain justified bounds without narrowing the fixed input domain for convenience.

Program expressions can also read and consume resources. `saved == v` is not necessarily a pure
logical proposition: elaboration may use saved's stack cell. For reads, folds, and storage retention,
see [resource transitions](resource-transitions.md).

## After editing

Use a separate syntax/type check first when the task entrypoint supports one. It does not establish
memory permission or semantic correctness. After fixing one kind of error, inspect analogous calls,
branches, and symmetric functions, then rerun the whole candidate.

If Coq export is required, check that the actual generated goal module loads the final definitions;
compiling an unrelated helper file is insufficient. Regenerate after changing C, headers,
definitions, or strategies. Do not fill interface gaps with axioms.

For each native VC family, identify the surviving premise, definition, and inference that establish
the target. Account for every spatial resource and frame. Index fields `entry_identity_warnings`
and `consumed_cell_warnings` are investigation hints, not validity verdicts.

Inventory manual VCs and split goals from the fresh `*_proof_manual.v` export,
then check that the standard goal-check wrapper includes every required manual
proof. Leave `*_proof_auto.v` unchanged: its generated stubs belong to QCP's
trusted automatic part and require no proof. Prove manual VCs and new
helpers without admissions or added axioms. Report completed manual proofs and
automatic trust assumptions separately; loading a goal module alone is not proof.
