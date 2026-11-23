#set page(paper: "a4", margin: 23mm)
#set text(size: 10pt)
= Atomic checker cache records at native joins

The old join preserved an existing terminal status against an incoming unknown
placeholder, but independently replaced checked_input and sometimes response
metadata. A new source context could therefore retag an old supported answer
with a new request while retaining the old prompt. The archived native fixture
has a true arithmetic VC, uses only mock/off checkers and demonstrates request
binding failure, not a false-program proof. Earlier fixed-corpus observations
show stale prompts in six strict comparisons; all remain archived.

The correction first merges frozen VC snapshots, source metadata and proof
prerequisites without importing a verdict. It then constructs the exact
current full checker input. A matching incoming record is adopted as a whole
when terminal or when no current terminal record exists. A matching existing
record survives an unknown placeholder or stale incoming record. If neither
matches, all cached request/prompt/response/reason/provenance fields are cleared
and the status stays unknown until the ordinary checker handles the new request.
Unbound function-post templates cannot supply a cached incoming exit verdict.

Native tests retain same-input supported and rejected answers; reject old
support/rejection after an input change; adopt matching new supported/rejected
records; preserve a current record against stale incoming records; and reject
unbound incoming records. Payload markers test prompt, response, reason and
decision provenance together. No new request may inherit only an old answer.
This invalidation follows input identity and is not invented unknown for speed.

AtomicCheckerRecord.v models exact request identities and indivisible payloads.
Fifteen closed checks show whole-record selection, preservation of coherent
payload binding, refusal to retag old payloads, current binding for terminal
results, correct unknown/rejected/stale/unbound handling, and retention of the
original hybrid VC. A cache status alone cannot validate a false original VC.
The model assumes native record constructors faithfully bind complete requests;
it is not C/JSON extraction, proof of the request builder's dependency completeness
or proof of approximate checker soundness. Exact native string equality is
abstracted, not an assumed collision-free hash. The core1008-module theory
and existing source execution inference rules are unchanged. Compiler and
independent kernel receipts, native/fixed-corpus checks and explicit solver/
checker/contract interfaces remain required.
