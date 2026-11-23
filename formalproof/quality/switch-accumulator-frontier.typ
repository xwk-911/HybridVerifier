#set text(size: 11pt)
= Unmatched switch dispatch remains a separate continuation

A live switch accumulator represents the cases not yet matched, including the
default body. It may share its native wrapper with the current case-expression
state. Pointer equality does not remove the negative dispatch continuation.

When this switch has no declared default, an unmatched value instead resumes
at the switch EXIT join. This implicit alternative remains even after every
explicit case has been visited or when their positive bodies return. A declared
default of another nested switch does not remove this switch's implicit exit.

For each site belonging to this switch, an unvisited case contributes its
BEFORE expression vertex and a default contributes its body entry. Visited
cases and sites owned by another switch contribute nothing. The Coq model's
enumerator is sound and complete for these operational slot obligations,
independent of pointer aliasing. Empty accumulators contribute no seed.

Composing this exact enumeration with FiniteDemandQueue shows that a false
scan cannot omit a target reachable from any remaining case/default resume
point or implicit EXIT, including when accumulator and current wrapper coincide. Graph vertices,
body-entry decoding, current/empty state decoding and source-CFG correspondence
remain explicit frontend/representation interfaces. Other suspended slots,
loop cuts and full C/JSON extraction are not proved by this component.

Native checks include the frozen DemandQuery.c scanner itself and exercise
kind/owner/visited/body-entry combinations, normal and value-returning empty
states, and live/current-alias accumulators. A negative control that drops the
alias accumulator must fail. These checks support the correspondence argument;
they do not replace the kernel proof or discharge unrelated source obligations.
