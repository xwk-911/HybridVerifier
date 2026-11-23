#set text(size: 11pt)
= Bind abrupt observations to their actual operation

The break executor must install its actual source operation before invoking the
ordinary control-flow transfer. A hook in a debug-only type-name helper does not
run on the normal path. With no active operation, the journal cannot report the
reachable break and a demand query can falsely claim complete unreachability.

The transfer observer records the entire incoming path list before scope exit,
and that same incoming list after its ordinary scope transformer. The AFTER
observation precedes merging into an already populated break target, so unrelated
previous transfers cannot be added to this arrival. Each call has the actual
source identity. The enumerator preserves every arrival and every path, including
duplicates; it performs no first-arrival selection or deduplication. Foreign
operation identities contribute no observation. Missing bindings produce no
observation and therefore cannot establish absence of a source arrival.

AbruptTransferBinding.v proves exact before/after path-list projection for any
number of arrivals, retention of every path, source-identity selection, and exact
preservation of the native symbolic result and VC ledger when erasing the
observer. The scope transformer and native result are supplied by the existing
execution rules; these theorems neither prove scope cleanup itself nor grant any
permission. Native pointer/source identity decoding, C/JSON representation,
current NL validity, graph generation, conditional loop summaries and early-stop
refinement remain separate interfaces. This component is observation bookkeeping,
not a proof of program safety or complete native extraction.

The minimal C correction moves the existing break-binding call from the debug
helper into the real break arm. Regression evidence covers before/after, scope
cleanup, distinct arrivals, loop debt, valid current NL and truly unreachable
breaks. The whole-function observational baseline does not currently emit these
abrupt source events; these tests check explicit source-state expectations and do
not claim baseline equality for an unsupported event.
