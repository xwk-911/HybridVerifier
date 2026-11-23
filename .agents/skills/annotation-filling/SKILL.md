---
name: annotation-filling
description: Designs and repairs QCP loop invariants, supporting annotations, and case-local Coq predicates for a fixed C implementation and fixed function contracts. Use while symbolic execution or Coq obligations reveal specification gaps.
---

# Annotation filling

Read any task-supplied instructions (`AGENTS.md` or `RUN_PROMPT.md`) when present, then:

1. [Workflow](workflows/annotation-filling.md)
2. [Annotation guide](docs/annotation-guide.md)
3. [Predicate design](docs/predicate-first-annotation.md)
4. [Pure proposition predicates](docs/pure-proposition-predicates.md)
5. [Annotation checking](../annotation-checking/SKILL.md)
6. [VC analysis and proving](../vc-proving/SKILL.md)

Read the array/string, branch-control, semantic-Assert, and QCP reference documents when relevant.

The fixed C implementation and supplied function contracts are inputs, not repair targets. The writer may change annotation comments, append to an existing case-local Coq file without altering its original prefix, or create a new case-local Coq file. The same writer owns all iterations and proof-driven repairs.
