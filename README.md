# HybridVerifier

HybridVerifier checks C programs whose specifications combine separation-logic
assertions with natural language, written as `NL("...")`. An external updater
revises the natural-language state as execution proceeds. Verification conditions
and traces help authors find specification gaps and replace prose with formal
assertions.

The executor is distributed as **Linux x86_64 binaries only**. Its implementation
source is not included. This repository contains standalone Python tools, agent
skills, hybrid examples, Rocq libraries, and a mechanized semantics.

## A small example

```c
int store_pair(int *p, int x, int y)
/*@ Require y == 1 && data_at(p, int, 0) &&
            NL("At entry, x equals y.")
    Ensure __return == 0 && data_at(p@pre, int, 2)
*/
{
  *p = x + 1;
  return 0;
}
```

Memory ownership and the required final value are formal; the relationship
between `x` and `y` starts in English. During hybrid execution, the updater
carries this relationship through the assignment. The resulting trace and
verification conditions expose the reasoning needed to justify storing `2`.

This lets authors inspect a partially formal specification before writing every
logical assertion. For a final proof, replace the NL clause with `x == y`:
the [fully formal companion](examples/hybrid/store_pair_verified.c) has
[explicit Rocq proofs](examples/hybrid/store_pair_verified_check.v) for all four
exported obligations. Updater output alone is not a proof.

## Setup

Use Linux x86_64 with glibc 2.34 or later, Python 3.10 or later, GNU Make, and
**Coq 8.20.1**. Its commands are named `coqc`, `coqdep`, and `coqchk`.

```sh
python3 scripts/build_libraries.py --jobs 2
```

Alternatively, build the included container:

```sh
docker build -t hybridverifier .
docker run --rm -it hybridverifier
```

## Run

Start without a model to inspect structural and resource obligations:

```sh
python3 scripts/run_symexec.py examples/hybrid/findmax_hybrid.c \
  --update-mode gradual -o out/findmax --debug-json
```

`gradual` makes no updater calls. It forgets live NL at transitions and leaves
dependent obligations open. A failed run can still provide useful diagnostics.

For hybrid execution, copy `updater.example.json` to `updater.json` and replace
its command with your updater adapter. The command reads the request from stdin
and writes a JSON reply to `{response_file}`, following `{schema_file}`.

```sh
python3 scripts/run_symexec.py examples/hybrid/findmax_hybrid.c \
  --update-mode step -o out/findmax_hybrid --debug-json
```

The default policy batches paths at semantic boundaries. Outputs include
`result.json`, function-specific traces, and updater records. Use a fresh output
directory for each edited candidate. `--resume` reuses validated replies for an
unchanged hybrid candidate.

Once the specification is fully formal, export Rocq obligations separately:

```sh
python3 scripts/run_symexec.py examples/hybrid/store_pair_verified.c \
  --coq --whole-program -o out/formal
cp examples/hybrid/store_pair_verified_check.v out/formal/
python3 scripts/check_coq.py out/formal --coq-project _CoqProject \
  --module HybridExamples.store_pair_verified_check
```

This small companion example supplies explicit proofs of every exported
obligation. For other programs, complete their manual obligations before checking.

Execution completion is not a proof. Final verification requires complete manual
proofs and a passing Rocq check. Generated automatic proofs retain QCP's existing
trust assumptions. External contracts remain assumptions when function bodies
are unavailable.

## Examples and proofs

- [`examples/hybrid`](examples/hybrid): paired examples and a
  [three-bug diagnostic](examples/hybrid/README.insertion_sort_three_bugs.md).
- [Hybrid skill](.agents/skills/hybrid/SKILL.md): writing, reviewing, and
  formalizing hybrid specifications.
- [`Rocq`](Rocq): separation logic, standard libraries, and shared example lemmas.
- [`formalproof`](formalproof): source semantics, Rocq proofs, and explicit
  soundness boundaries. This is not a proof of the native C executor.

Run the three-bug diagnostic without a model:

```sh
python3 scripts/run_hybrid_three_bug_demo.py
```

Trace mode exposes obligations without validating NL with a model. Configure
your adapter and add `--real-updater` to request real NL updates.

## Preliminary results

Selected single-run results compare complete function verification, including
manual proofs and the final Coq check. Times are wall-clock minutes, including
updater work and waiting.

| Case | Functions | QCP | HybridVerifier | Time reduction |
| --- | ---: | ---: | ---: | ---: |
| CF 1513F — Swapping Problem | 3 | 33.69 | 26.51 | 21.3% |
| CF 1416C — XOR Inverse | 2 | 36.84 | 34.16 | 7.3% |
| CF 1027G — X Mouse in the Campus | 6 | 37.36 | 35.55 | 4.8% |
| CF 886D — Restoration of String | 1 | 29.18 | 26.75 | 8.3% |
| CF 1989E — Distance to Different | 1 | 27.96 | 26.71 | 4.5% |

The three multi-function retests used GPT-6.1 Sol with high reasoning, two CPUs,
and 4 GiB per case. Cases ran sequentially, with review and proof work allowed
to overlap within a case. These selected pilot runs span different runtime
revisions and service profiles; they are not an aggregate speedup or a
statistical comparison. Swapping Problem completed within 30 minutes while its
QCP run took longer.

Source and verification receipt hashes are recorded in
[`preliminary-results.json`](preliminary-results.json).

## Distribution

The package excludes executor source, MCP servers, IDE extensions, private build
files, and personal model configuration. See [license notices](LICENSE) and
[third-party notices](THIRD_PARTY_NOTICES.md).

Check the payload before sharing it:

```sh
python3 scripts/check_distribution.py --write-manifest
sha256sum -c SHA256SUMS
```
