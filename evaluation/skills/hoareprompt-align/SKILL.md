---
name: hoareprompt-align
description: HoarePrompt ablation alignment skill. Performs structured Hoare-style natural-language reasoning over C code and specifications without running formal symbolic execution or HybridVerifier.
---

# HoarePrompt Specification Alignment (Ablation)

## Strict Ablation Boundary
- Do **not** invoke `HybridVerifier`, `symexec`, `run_symexec.py`, or Coq/Rocq.
- Base all judgments solely on reading the C source code, mathematical definitions, and specifications.

## Workflow
1. **Parse interfaces carefully.** Read every function contract (`With`, `Require`, `Ensure`) in the local call subgraph literally—do not assume implicit permissions, non-nullness, disjointness, or return-value bindings not stated in the contract.
2. **Simulate Hoare-style state updates.** Propagate natural-language assertions forward across each C statement:
   - Track local variable values, pointer addresses, struct field permissions (`data_at` vs `undef_data_at`), and aliasing/separation.
   - At each call site, check whether the current state entails the callee `Require`, subtract consumed permissions, and add only what the callee `Ensure` explicitly grants.
   - At loop boundaries, check initialization, preservation, and exit.
3. **Distinguish true contract defects from missing proof hints.**
   - Flag missing field permissions, misbound existential return pointers, missing separation/aliasing clauses, and missing or overly strong pure properties.
   - Do not flag missing auxiliary `which implies` unfolding/folding hints as contract bugs.
4. **Emit minimal structured proposals only.**
   - Use the exact same JSON schema `{target_function, clause, bug_category, evidence, suggested_fix}` as `hybrid-align`.
   - Never edit C implementations, weaken fixed top-level contracts, or write Coq proofs.
