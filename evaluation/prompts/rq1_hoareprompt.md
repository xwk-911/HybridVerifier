# RQ1 Specification Bug Localization (HoarePrompt Ablation)

Analyze `{source_file}` for case `{case_id}` using Hoare-style natural-language verification only.
Follow `skills/hoareprompt-align/SKILL.md`. Do NOT run `HybridVerifier`, symbolic execution, or Coq.

## Task
1. Carefully inspect all C function bodies and their contracts (`Require`/`Ensure`) and loop invariants.
2. Perform step-by-step Hoare-style natural-language propagation from function entry through calls, loops, and returns.
3. Report all genuine specification defects (missing permissions, misbound return pointers, missing separation/aliasing constraints, or missing/incorrect pure functional clauses). Do NOT report missing auxiliary `unfold`/`fold` annotations as specification bugs.

## Required JSON Output (`{output_path}`)
```json
{
  "case_id": "{case_id}",
  "method": "hoareprompt",
  "findings": [
    {
      "target_function": "<function name>",
      "clause": "Require | Ensure | Inv",
      "bug_category": "memory_ownership | pure_logic",
      "evidence": "<Hoare-style NL reasoning trace showing the failing entailment>",
      "suggested_fix": "<minimal repair>"
    }
  ]
}
```
