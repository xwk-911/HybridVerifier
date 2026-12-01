# RQ1 Specification Bug Localization (HybridVerifier)

Analyze `{source_file}` for case `{case_id}` without writing full formal loop invariants or auxiliary `unfold`/`fold` proofs.
Follow `skills/hybrid-align/SKILL.md`.

## Task
1. Keep existing formalized contracts intact; express unformalized loop invariants in concise `NL(...)` if missing.
2. Run `HybridVerifier` (`--update-mode step --debug-json`, and inspect formal permission errors, `SEP`, `OPTIMISTIC_HEAP`, and exported hybrid VCs).
3. Report all genuine specification defects (missing permissions, misbound return pointers, missing separation/aliasing constraints, or missing/incorrect pure functional clauses). Do NOT report missing auxiliary `unfold`/`fold` annotations as specification bugs.

## Required JSON Output (`{output_path}`)
```json
{
  "case_id": "{case_id}",
  "method": "hybrid",
  "findings": [
    {
      "target_function": "<function name>",
      "clause": "Require | Ensure | Inv",
      "bug_category": "memory_ownership | pure_logic",
      "evidence": "<exact formal error / SEP / OPTIMISTIC_HEAP / VC entailment>",
      "suggested_fix": "<minimal repair>"
    }
  ]
}
```
