#set page(paper: "a4", margin: 23mm)
#set text(size: 10pt)
= Fixed-source edit quality and conservative coverage views

BenchmarkLocalEdits.v is a separate quality module over the already checked
SymbolicState source model. It does not extend the core Audit or claim proofs
of the six complete C programs. Its 22 assumption checks are closed; compile
and independent coqchk commands, outputs and exit receipts are bound in the
edited-fixed-qualification-20261105 record.

The six intended refactors preserve mathematical values or Boolean tests:
vector growth changes multiplication operand order; LCS reverses the comparison
notation; list merge uses a pointer truth test; selection sort and Manacher
reverse comparison operands; stock source-day arithmetic is reassociated.
The module states explicit signed-int32 intermediate bounds for arithmetic
refactors. Correspondence still assumes successful, read-only operand accesses,
the native C/type interfaces, and unchanged callee/loop contracts. No pointer
provenance or undefined-behavior theorem follows merely from a Z equality.

Six other edits deliberately change behavior. Closed witnesses expose changed
append values (including an overflow boundary), an LCS boundary value, a flipped
null branch, reversed sorting order, an incremented Manacher return, and a
different stock answer seed on nonpositive rows. These witnesses prevent a
claim that all edited algorithms still satisfy their original contracts.
Conditional query completion and equality to the same changed-source reference
do not prove those contracts.

A manual coverage view contains one unchanged hybrid VC and a list of proof
jobs. Validity requires BOTH the original vc_valid judgment and approval of
every job. Extending this job list is conservative: it cannot validate a false
original VC, and validity of the extended list implies validity with the old
list. Additional jobs are prerequisites, never additional PRE facts. This
mathematical contract alone does not certify JSON decoding, graph completeness,
an identity change, a checker response, or any native state restoration.

The archived local review admits only open, unknown, nonprovisional manual
coverage views with no state effect, exact proof/bridge identities, unchanged
PRE/POST and all remaining fields, old prerequisites retained, matching prompt
prerequisite lists, and a recomputed valid native reference graph. Frozen
FrameRetention evidence and permission-bearing bridges receive no exception.
Eighteen mutation controls reject changed premises/goals/verdicts/identities,
removed or unbound references, cycles and misleading prompt changes.

The initial experiment remains unresolved. All 216 observations completed
conditionally; all 72 changed-source results equal their history-matched fresh
reference states and raw current VC arrays. Only 52/72 pass the stricter prefix
review: eight Manacher comparisons replace a proof/bridge identity; twelve
other comparisons render a later statement as the old obligation's last
executed statement. Neither discrepancy is silently renamed or ignored.
There are zero cross-source native edit clones in the fixed experiment.
Deterministic adapter memo savings are local mechanism evidence only. Actual
model quality and mixed latency gates remain open.
