---
name: annotation-checking
description: Reviews a fixed-input QCP candidate in the current writer context for invariant establishment, preservation, exit strength, live-state retention, and connection to the supplied postcondition. Use before VC generation and after Coq exposes an annotation defect.
---

# Annotation checking

Do not create a reviewer agent. Read [the checking workflow](workflows/annotation-checking.md), [the checklist](docs/spec-quality-checklist.md), and the [annotation-filling skill](../annotation-filling/SKILL.md).

Check the current candidate and return to annotation-filling for repairs. This self-check is identical for every symbolic-execution backend. Passing it is not proof; only `scripts/check_coq.py` is the success gate.
