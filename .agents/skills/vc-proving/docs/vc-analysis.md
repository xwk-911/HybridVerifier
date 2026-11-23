# Verification-condition analysis

Analyze the logical obligation before searching for tactics. A difficult proof is not automatically a bad invariant, and a failed generated split goal is not automatically a false top-level VC.

## Read the generated interface

After `scripts/run_symexec.py --coq`, inspect the current `*_proof_manual.v`, `*_goal.v`, and relevant case-local definitions. Work only on freshly generated obligations.

For every top-level VC, record:

- its program phase and whether it represents invariant establishment, preservation, loop exit, a call boundary, safety, or the function return;
- all associated `<vc>_split_goal_*` declarations;
- the pure hypotheses, spatial resources, existentials, and desired conclusion;
- the entry-state values, branch guards, bounds, array observations, and abstract-state facts available in the premise.

## Split-first route selection

First judge every generated split goal semantically, without immediately editing tactics.

- If all split goals for a top-level VC are valid, prove them and use the generated `aggressive_pre_process`/`Goal_apply` route described in the separation-logic guide.
- If any split goal is invalid, analyze the original top-level VC as a whole. Preprocessing may have discarded information that remains available in the whole goal.
- If the whole top-level VC is valid, use its `LLM_pre_process` route and leave unused split seeds alone.
- If the whole top-level VC is invalid, identify the missing annotation or specification premise and return to annotation filling. Do not try to prove a false statement with a stronger helper assumption.

A top-level VC with no split goals is analyzed as a whole.

## Analyze `P |-- Q`

For each actual proof target answer:

1. Which pure facts, spatial resources, and existential values occur in `P` and `Q`?
2. What should instantiate each right-hand witness: an old logical value, current scalar, `replace_Znth`, `sublist`, `app`, or an abstract state?
3. Which resources cancel directly, and which require a split, merge, frame, or representation lemma?
4. Which bounds, guards, length facts, equalities, `@pre` bridges, and array-read bindings justify the pure goals?
5. For refinement goals, what are the source state, target state, and required `safeExec` transition?
6. If a helper is needed, can every premise of that helper be derived from the current VC?

A helper is appropriate when the VC already contains the semantic premises and only a reusable list, arithmetic, permutation, segment, or refinement bridge is missing. Put such a proved helper in an appended or new case-local Coq module. If a proposed helper needs an additional assumption absent from the VC, the repair belongs in the annotation rather than in the helper statement.

## Distinguish proof work from annotation repair

Continue proving when:

- the target is list arithmetic, `sublist`, `replace_Znth`, `Permutation`, a bound bridge, or a known resource transformation;
- the required branch facts, bounds, observations, entry-state identities, and heap resources are present;
- a sound helper can be proved from the current premises.

Return to annotation filling when:

- an index bound, branch fact, array observation, or required `x = x@pre` bridge is missing;
- `Q` needs ownership or a resource that `P` no longer contains;
- invariant establishment or preservation admits a concrete counterexample;
- invariant plus the negated guard does not imply the fixed `Ensure`;
- a refinement state in the premise cannot reach the state required by the conclusion;
- every plausible helper would need an unprovable extra premise.

After an annotation repair, rerun `scripts/run_symexec.py` and export fresh VCs with `--coq --whole-program`;
never continue proving stale statements. `scripts/check_coq.py` compiles proofs without executing C.

## Proof loop

1. Start with the smallest failing fresh obligation.
2. Choose and instantiate existential witnesses early.
3. Normalize only enough to expose the relevant pure and spatial structure.
4. Apply resource transformations and proved helpers, then solve arithmetic and list side conditions.
5. Compile through the provided check interface after coherent edits rather than after every tactic.
6. Repeat until all manual obligations are complete, then run `scripts/check_coq.py`.

Do not edit generated statements or generated goal/auto/goal-check files. Symexec success, a plausible proof sketch, or optional feedback is not completion.
