#set text(size: 11pt)
= Fixed loop targets without carried NL

The partial-loop constructor has already installed a declared conditional
invariant target. Let the incoming NL be empty, current NL equal exactly the
fixed target, and pending be empty. A canonical refresh appends the incoming NL
to the fixed target; under these guards it leaves the entire constructed state
unchanged. Retaining that state preserves all heaps, bindings, pure facts,
mode, NL and VC/dependency fields. Every continuation receives the same state
and emitted log. This does not prove the invariant or remove its initialization
and back-edge obligations.

The native optimization applies only to fragment policy, an external semantic
updater mode, a hybrid partial Inv boundary, no unreachable/replacement case,
no active deferred fragment, no incoming NL, exact fixed/current text equality,
and no pending candidates. Step, trace, mock and gradual modes retain their
rules. Any carried NL, additional editable clause or pending requires fallback.
The updater may ordinarily propose additional derived clauses; equivalence to
arbitrary such proposals is not asserted. The fast path derives no new facts
and preserves the complete already-constructed target.

The Coq module proves exact state identity, model equivalence, continuation/log
agreement and guarded fallback properties with no admitted theorem or added
axiom. Native string/slot decoding, annotation-to-state representation, the
existing invariant constructor and its conditional proof obligations remain
explicit interfaces. Native step/fragment differential regressions check exact
target states and obligations under the same deterministic updater; these
tests do not replace a C extraction proof or real-model performance evidence.
