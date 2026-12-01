# Unchanged user challenge, supplementary internal annotations

solution.c retains every executable token from the supplied ZIP. The public and
annotated C retain all original memcmp, memchr and twoway_strstr contracts, with
only the existing local Coq import rebased. spec_lib.v remains byte-identical to
the archive's strstr_rel_lib.v. The supplementary helper_lib.v and abi_audit.v
are separate; they do not replace the supplied first-occurrence specification.

The first invariant records exact bitset membership and last-occurrence shifts
for the processed needle prefix. Maximal-suffix invariants retain bounds,
periodicity, compared equal regions and weak lexicographic dominance over the
processed region. Equal prefixes remain unresolved until more bytes are read;
treating a prefix tie as an already decided full-suffix ordering would be false.
The completed scans record the full maximal suffix in each alphabet order.
Candidate selection retains both scans and the selected period. Plan records
the actual periodicity test and its two period/memory assignments.

Search retains original-base offsets, the known haystack end, both prepared
tables, no match before the current candidate, and the already matched memory
prefix. The physical haystack ownership is split at the current candidate and
temporarily repartitioned at the memchr probe. The right and left invariants
record the exact compared ranges without weakening the first-match postcondition.
Complete search invariants use Inv Assert so the full changing heap partition
is an explicit entailment obligation rather than an implicitly frozen frame.

Idx decodes UINT_MAX as -1; Cut is the decoded index plus one. unsigned_last_nbits
equalities keep the C unsigned wrap explicit, including ip+k. Three closed Rocq
lemmas check the actual QCP 32-bit pointer size, 32-bit unsigned-int size, and
the cast of -1 to UINT_MAX. No 64-bit host assumption is substituted.

The supplied source has no implementation proof. Complete native export and
typechecking establish the full list of well-formed obligations, not their
validity. The independent ELF32 functional comparison and finite C-state traces
are supplementary checks. Implementation proofs remain intentionally pending
under the project-task policy; no admitted proof templates are installed.
