# Includes, references, and resource cleanup

`-I` selects C header search paths; `-slp` selects strategy directories and their
Rocq namespaces. They are not interchangeable. Use the supplied launcher and
pass additional native flags after `--` when a task needs them.

Use `examples/hybrid` for paired annotation examples and
`Rocq/examples/QCP_demos_LLM` for shared list and strategy lemmas. Predicate and
binary-search examples also live in this skill's `docs/` directory. Adapt the
reasoning to the current premises; do not copy admissions or patch generated goals.

A cleanup failure at return or scope exit often means a cutpoint lost a live
resource: a local cell, an initialized or uninitialized array, or the relation
needed to merge array segments. Inspect the actual state before the failure.
Keep each cell exactly once; a pure assertion does not restore ownership.
