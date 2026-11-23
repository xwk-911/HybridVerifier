# Reference cases

Reference cases are hints for proof style, tactic sequencing, and helper-lemma shape; they are not evidence for the current VC.

## Preferred sources

- `examples/hybrid` for C annotation patterns
- `Rocq/examples/QCP_demos_LLM` for shared list and strategy lemmas
- `Rocq/stdlib` and `Rocq/SeparationLogic` for memory predicates and tactics

Useful material includes array split/merge proofs, `replace_Znth`/`sublist`/`Zlength` helpers, `safeExec` normalization, string-memory proofs, and data-structure predicate unfold/fold patterns.

Adapt every example to the fresh current goal. Recheck binders, premises, resource shapes, list expressions, and imported modules. Never copy `Admitted`, a generated-file patch, or a proof whose assumptions are absent from the current VC. Put reusable proved helpers in a case-local Coq module rather than a generated manual seed.
