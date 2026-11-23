#set text(size: 11pt)
= Ordinary suspended-state frontier roles

The guarded emission in this component describes frozen04ac and remains the
reference policy for the conservative-extension proof. Current native emission
is described by AllLivePendingFrontier and retains every nonempty registered
slot without filtering pointer aliases. The typed-stage/inventory decoder below
is shared by both policies.

PendingSlotFrontier.v distinguishes the sixteen native PSTree node kinds and
their declared state-machine stages. Typed operational stages specify where a
suspended pre-state resumes: before an operation, at a loop head, body entry,
for increment, compound exit, or successors of an already completed operation.
The native integer/status counterpart agrees for every typed stage. Side slots
retain pending else, break, continue, label incoming, compound post and positive
case continuations. A for continue reaches its increment before the head.

The model also assembles an arbitrary inventory of node-indexed frames. Each
node keeps its own liveness, alias flags and vertex decoder. Global native and
typed seed inventories agree, every registered live non-alias slot is included,
and the negative queue theorem applies to a resumed target from any registered
node. Faithful native node inventory and node-specific decoding remain frontend
interfaces; the result does not identify distinct nodes' Pre slots with each other.

A completed normal/label/block-begin seeds successors of AFTER; completed
case/default pre-states seed successors of EXIT. They must not be observed again
as fresh source operations. The expression-current case pre-state contributes
its body entry separately. The raw native test additionally stresses status
values outside some constructors' declared stages; the kernel theorem concerns
the declared typed stages only.

Live non-alias slots preserve every resume vertex in the seed set. Empty slots
contribute nothing. Native ordinary slots suppress a pointer alias of current;
this is sound only when the represented current continuation covers that slot's
target-reaching future. The theorem exposes a sufficient graph-path coverage
premise for such aliases, rather than deriving it from pointer equality. This
premise is not proved for all native control states and may be stronger than
necessary after an already observed target. A complete early-stop refinement
must account for that observation history as well. The switch accumulator is
handled by its separate explicit/implicit-dispatch theorem and is not subject
to this ordinary alias suppression.

Combining these role seeds with FiniteDemandQueue proves a false scan excludes
a resumed target, conditional on domain/edge closure, alias coverage and the
provided legitimate-cut graph. Native wrapper emptiness/pointer decoding,
PSTree body/owner/vertex decoding, graph construction, justified invariant cuts,
all-state alias simulation and full C/JSON extraction remain explicit interfaces.
This is a component correspondence theorem, not a program-safety claim.

The harness includes the frozen native Pending, PrePoint, NextPoint and
SeedAfter code and links the real SymStateIsEmpty. Normal and ASAN/UBSAN each
check 6,585,600 scans across sixteen kinds, six raw statuses, five body-entry
kinds, five current-state modes, cut/expression/skip combinations and all 343
pre/side-slot state patterns. Independent expected seed sets match exactly.
Three mutation controls lose else, route for continue straight to its head, or
revisit a completed case; all fail. Sanitizers cover the included scanner and
harness; unrelated linked libraries are not fully instrumented. Synthetic state
wrappers exercise emptiness decisions, not arbitrary assertion soundness.
