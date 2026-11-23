# Annotation guide for fixed-input experiments

The executable C tokens and the function `With` / `Require` / `Ensure` clauses are experimental inputs. Do not edit them. Work only in annotation holes and case-local Coq extensions.

## Allowed work

- Add or revise `Assert`, `Inv Assert`, `where`, and proof annotations without changing executable C tokens.
- Append content to a pre-existing case-local `.v` file while preserving its exact original byte prefix.
- Create additional case-local `.v` files and import them where the generated proof environment permits.
- Choose any useful definitions, predicates, helper lemmas, or representation.

There is no requirement to use one particular library file, one predicate style, or one definition shape. At final submission, case-local Coq extensions must contain no `Admitted` or `admit`; all relevant files must compile and the generated obligations must check.

## Invariant checklist

For each loop, make all three obligations plausible before running symbolic execution:

1. The function precondition establishes the invariant.
2. The guard, invariant, and loop body re-establish it.
3. The invariant and loop exit imply the fixed postcondition.

Retain what later program points need:

- live locals and their permissions;
- current heap or array resources;
- index bounds and branch facts;
- array-read bindings such as a local value equaling the corresponding logical element;
- bridges to entry-state values, including `x == x@pre` when the fixed postcondition uses `x@pre`;
- the mathematical fact needed to derive the fixed `Ensure` clause.

An invariant can fail by being too weak, too strong, or by dropping live state. Treat the first failing VC as evidence about which of these happened, then repair the related group of annotations together.

## Iteration

1. Read the fixed contract and identify the exit fact it requires.
2. Draft establishment, preservation, and exit arguments on paper.
3. Edit annotations and, when helpful, append or add case-local Coq definitions.
4. Run `python3 scripts/run_symexec.py path/to/case.c`.
5. Classify the first failure: pure fact, retained state/resource, invariant establishment, invariant preservation, invariant-to-ensure, call instantiation, or tool failure.
6. Repair and repeat.

Do not edit generated `*_goal.v`, `*_proof_auto.v`, `*_proof_manual.v`, or `*_goal_check.v` files. The proof phase owns generated artifacts.

The skill is backend-neutral. The experiment harness selects the actual symbolic executor behind `scripts/run_symexec.py`; annotations must not branch on whether that backend is direct or hybrid.
