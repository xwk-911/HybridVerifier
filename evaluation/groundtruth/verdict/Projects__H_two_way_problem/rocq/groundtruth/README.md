# Complete native export; implementation proof pending

The original single C body exports 171 native VC interface fields. The fresh
interface, supplied mathematical model, supplementary invariant definitions and
closed ABI audit all typecheck. Every executable token, all three original
contracts, and the byte-exact supplied spec_lib.v are preserved.

Six loop invariants cover table construction, both maximal-suffix scans, the
search loop, and right/left comparison. The UINT_MAX sentinel is decoded as -1;
all array reads use explicit unsigned-index bounds. Search retains the original
haystack as an owned consumed prefix and a complete live suffix, reassembles the
memchr footprint at each probe, and carries earliest-match exclusion and the
already matched periodic-memory prefix.

The candidate invariant definitions are not assumed axioms. Their initiation,
preservation, calls, safety conditions and final returns are native obligations.
Implementation proofs are intentionally skipped for project tasks; typechecking
and finite actual-C traces do not establish these obligations. See manifest.json
and evaluation/checks/project-expansion-20261114/ for bound evidence.
