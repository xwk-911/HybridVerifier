---
name: hybrid-align
description: Lightweight hybrid specification alignment skill for Verdict parallel verification and RQ1 spec-bug localization. Runs HybridVerifier to detect function-contract and inter-contract inconsistencies without requiring complete formal loop invariants or Coq proofs.
---

# Hybrid Specification Alignment

## Trigger Conditions
Run this skill when:
- A Verdict worker publishes an initial assumed contract for a callee or caller;
- A contract revision propagates along a call edge;
- An RQ1 localization case is evaluated without complete formal invariants.

## Workflow
1. **Construct a local hybrid candidate.** Keep all already-formalized contracts and predicates unchanged. Represent unformalized loop invariants using concise `NL(...)` clauses; omit auxiliary `which implies` unfolding/folding annotations.
2. **Execute `HybridVerifier` on the local subgraph.**
   ```bash
   python3 scripts/run_symexec.py candidate.c --update-mode step -o /tmp/align-out --debug-json
   ```
3. **Prioritize deterministic formal evidence before NL judgment.**
   - **Fatal permission derivation failure** (`cannot derive writable memory permission` / missing `SEP` resource): immediate, deterministic formal bug.
   - **Unexpected `OPTIMISTIC_HEAP` growth** on a memory access that should be satisfied by a formal `Require` or callee `Ensure`.
   - **Misbound or leaked `SEP` ownership** (e.g., callee `Ensure` returns `h` instead of `__return`, leaving `&h->field` unconsumed while `&retval->field` lacks permission).
   - **Aliasing / frame invalidation** where a write or call invalidates a previously owned cell because separation was omitted from the contract.
4. **Inspect hybrid VCs for pure/functional omissions.**
   - Review `call-transition`, `loop-preservation`, and `function-post` VCs (`PRE ⊢ POST`).
   - Distinguish genuine contract gaps (e.g., callee `Ensure` omits sortedness needed by caller `Inv`) from harmless open obligations caused solely by unformalized NL invariants or omitted unfolding annotations.
5. **Emit minimal structured proposals only.**
   - Output `{target_function, clause, bug_category, evidence, suggested_fix}`.
   - Never edit C implementations, weaken fixed top-level contracts, or write Coq proofs.
