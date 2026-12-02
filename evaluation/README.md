# HybridVerifier Evaluation

The evaluation covers three research questions from the [evaluation plan](../../eval-plan.md).

- **RQ1 — Contract defect localization.** Compare HybridVerifier and HoarePrompt on the same defects using [rq1_runner.py](rq1_runner.py) and the [RQ1 configuration](configs/rq1_localize.json).
- **RQ2 — End-to-end parallel verification.** Compare the [formal](configs/verdict_formal.json) and [hybrid](configs/verdict_hybrid.json) Verdict configurations using [verdict_runner.py](verdict_runner.py).
- **RQ3 — HoarePrompt ablation.** Use the `hoareprompt` method in RQ1 and the [HoarePrompt configuration](configs/verdict_hoareprompt.json) for Verdict.

All configurations default to `codex-personal` with `gpt-6.2-sol` and `reasoning=high`.

## Directory layout

- [configs/](configs/) contains model settings, worker counts, timeouts, container limits, and updater settings.
- [prompts/](prompts/) contains the RQ1, Verdict worker, and alignment prompts.
- [skills/](skills/) contains the HybridVerifier and HoarePrompt alignment skills.
- [runtime/](runtime/) contains the experiment Dockerfile, container launcher, and verification client.
- [manifests/](manifests/) contains host-side case lists and RQ1 labels.
- [dataset/](dataset/) contains the public inputs used to initialize clean workspaces. Reference proofs are kept separately.
- Git ignores generated artifacts under `runs/`, `checks/`, `results/`, and `controller/`.

## Working directory

From the root of the `HybridVerifier` repository, enter the evaluation directory once. Run all subsequent commands from there.

```bash
cd evaluation
```

## Validate the configurations

These dry runs check the configurations, prompts, and skills and print the planned Docker commands. They do not start containers or call a model.

```bash
python3 rq1_runner.py --config configs/rq1_localize.json --dry-run
python3 verdict_runner.py --config configs/verdict_formal.json --dry-run
python3 verdict_runner.py --config configs/verdict_hybrid.json --dry-run
python3 verdict_runner.py --config configs/verdict_hoareprompt.json --dry-run
```

## Build the experiment image

Live runs require Docker, Python 3.11 or later, `jsonschema`, and a working `codex-personal` account. Build the experiment image using the locally cached base image specified in [build.json](configs/build.json).

```bash
python3 build_image.py
```

## Run a single case

Choose a fresh run ID when creating a run. Each method and each verification attempt starts from a fresh copy of the public inputs.

### RQ1

Create the run, evaluate both localization methods, and score the results. To run the methods separately, pass `--method hybrid` or `--method hoareprompt` to the runner and reuse the same run ID for the remaining method.

```bash
python3 create_run.py --config configs/rq1_localize.json --run-id rq1-local --case mut__motivating_insertion_sort_detach
python3 rq1_runner.py --config configs/rq1_localize.json --run-id rq1-local --case mut__motivating_insertion_sort_detach
python3 rq1_runner.py --score runs/rq1-local
```

### Verdict

Create a run for insertion sort, check its frozen inputs, and run the smoke test.

```bash
python3 create_run.py --config configs/verdict_formal.json --run-id verdict-local --case Algorithms__sll_insertion_sort
python3 check_run_ready.py --run-id verdict-local --skip-completed
python3 verdict_smoke.py --run-id verdict-local --case Algorithms__sll_insertion_sort
```

For function-level parallel verification, use `verdict_runner.py` with `--case` for each selected case or `--screen` for the configured screening subset. Add `--dry-run` to preview the selection. The formal runner checks readiness for the entire selection before its first model call. To resume a run, use the same run ID and `--skip-completed`. The runner reuses matching preflight records and skips cases with valid proof certificates. See the [Verdict protocol](VERDICT_PROTOCOL.md) for scheduling and reconciliation details.

To run a command in the frozen workspace, use its generated launcher. For example, list the files for the insertion sort case with

```bash
python3 runs/verdict-local/container.py --case Algorithms__sll_insertion_sort -- ls
```
