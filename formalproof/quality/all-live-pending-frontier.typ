#set text(size: 11pt)
= Preserve each nonempty registered continuation

Wrapper equality does not identify control roles. A nonempty side slot or
another node's pre-slot retains its own registered resume vertices even when it
shares the current wrapper. The current source operation's own pre-slot is still
handled by the existing stage-aware decoder, including the separate fallthrough
pre-slot at a case expression. Empty slots contribute no vertices. This changes
only the demand scanner's conservative frontier, not C execution, resources,
scope cleanup, NL, pending permission restoration or VC generation.

AllLivePendingFrontier.v reuses the sixteen-kind typed-stage/global inventory
from PendingSlotFrontier, whose guarded emission models frozen04ac. The new live
emission retains every registered point without any pointer-alias premise. The
old emission and global frontier are subsets of the new ones, for arbitrary
alias flags. Composing the new global seeds with FiniteDemandQueue proves a false
scan excludes a target reachable from any nonempty registered resume point.
The former alias-to-current coverage premise is absent from this theorem.

Native empty-state decoding, faithful node/stage/role inventories, current
operation and observation-history handling, frontend body/vertex decoding,
legitimate conditional loop cuts, source-CFG simulation and C/JSON representation
remain explicit interfaces. Removing one premise does not prove those remaining
interfaces or program safety. Keeping additional possible continuations may
perform more work; no latency improvement is claimed from conservative retention.

The normal and ASAN/UBSAN harness each compare 6,585,600 actual native Pending
scans with an independent role table that ignores wrapper equality. The old04ac
alias filter and the prior three lost-else/wrong-for-increment/completed-case
mutants are rejected. The matrix stresses one active primary frame, including
simultaneous pre/side states and alias configurations. Sanitizers instrument the
included scanner/harness, not every linked library; synthetic wrappers do not
certify arbitrary assertions. Existing source-query, all-path, suffix-stop,
fragment, gradual, cache/continuation and branch regressions check behavior.
Actual-model quality and latency for this new version remain unmeasured.
