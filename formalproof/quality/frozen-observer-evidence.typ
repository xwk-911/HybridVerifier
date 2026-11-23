#set page(paper: "a4", margin: 23mm)
#set text(size: 10pt)
= Frozen observer evidence: native binding correction

The original a447 fixed-corpus experiment records twelve check-NL prefix
comparisons whose checker prompt changes the supposed last executed statement
to a later statement. HybridObligationAppend collapsed an explicitly empty
trace into NULL; the prompt builder interpreted NULL as a request to construct
the current live trace. A source frozen before any statement therefore gained
future history when exported after later queries.

The corrected representation reserves NULL for an unbound annotation template.
A bound source with no recorded predecessor owns an explicit empty string.
Copies preserve it, and merge filling can only initialize a missing trace.
An empty frozen prefix never acquires later statements. Function-post templates
remain unbound until an actual exit supplies the required frozen state/trace.
No missing history is invented and no unknown verdict becomes supported.

Eight Manacher comparisons also replace a manual coverage proof/bridge alias
even though the original native manual VC key and exported PRE/POST agree.
The old constructor selected the observer's current NL-list head as a hidden
source identity, while its actual premise was already constructed from frozen
native PRE. Later annotations could change that selector without changing the
VC. The corrected source key is the existing exact manual VC identity, which
already includes snapshots, original premise/goal, aliases, kind and location.
It does not replace the native premise with new NL. Real premise, NL and
logical-binding changes still produce separate unresolved obligations.

Manual checker eligibility now also uses frozen PRE hybrid mode/NL and the
frozen target NL, never a later current atom. A pure residual with no such
evidence remains unresolved even when the observer contains an unrelated NL
clause and a mock-supported checker is configured. The old projection-gap
test expected that residual to be covered; its failure is preserved. Its
replacement keeps the same C/contract and still requires all genuine mixed
bridges to be supported, while checking the independent return VC stays open.
This is a frozen-evidence policy correction, not an invented unknown for speed.

FrozenObserverEvidence.v states twelve closed representation contracts over
abstract trace IDs and the existing SymbolicState hybrid VC. Bound empty
traces stay empty and independent of live suffixes; unbound templates retain
their distinct behavior. A manual source key and original VC validity do not
depend on an observer's annotation head. An invalid original VC remains
invalid. These are refinement interfaces for the native correction, not a
proof of C extraction, JSON decoding, hash collision freedom, graph completeness
or natural-language model correctness. Core state/execution inference rules
and the1008-module audit are unchanged. Native positive/negative regressions,
current-source correspondence, sanitizer/compatibility checks and explicit
Coq/compiler/independent kernel receipts must accompany the change.

The original216 observations and their20 unresolved strict comparisons remain
archived; new runtime evidence is recorded in a separate stage. Original
manual-coverage prerequisites stay conservative, permission-bearing bridges
retain their frozen evidence and cache entries still depend on binary identity.
No historical failure or real-model quality/latency gate is repaired by this
documentation or by schema-valid deterministic replies.
