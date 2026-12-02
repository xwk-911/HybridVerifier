import os
import time
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import threading
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_run_ready import run_lock
from lib.common import EVAL_ROOT, load_json, save_json
from lib.functions import external_declarations, fixed_interfaces, key, predicate_types
from lib.live import AttemptControl, container, remove_container
from lib.provider import infer
from lib.verdict_schedule import run_case
from verdict_smoke import checked_candidate


class RepairTests(unittest.TestCase):
    def test_entire_external_and_fixed_entry_interfaces(self):
        contract = "/*@ Require emp Ensure emp */"
        source = f"void ext(int n){contract}; void helper(); void helper(){{}} int f(){contract}{{return 0;}}"
        self.assertEqual(["ext"], [name for name, _, _ in external_declarations(source)])
        task = {"fixed_contracts": [{"function": "ext", "role": "external_interface", "text": contract},
                                    {"function": "f", "role": "entry", "text": contract}]}
        with tempfile.TemporaryDirectory() as tmp:
            base, writer = [Path(tmp) / s for s in ("base", "writer")]
            base.mkdir()
            (base / "test.c").write_text(source)
            save_json(base / "task.json", task)
            shutil.copytree(base, writer)
            checked_candidate(base, writer, Path(tmp) / "pass", "test.c")
            for i, bad in enumerate([source.replace(contract, "", 1),
                                     source.replace(contract, contract * 2, 1),
                                     source.replace("{return", contract + "{return")]):
                (writer / "test.c").write_text(bad)
                with self.assertRaises(ValueError):
                    checked_candidate(base, writer, Path(tmp) / str(i), "test.c")

    def test_alpha_and_type_safety(self):
        sig = predicate_types("/*@ Extern Coq (Queue : Z -> list Z -> Assertion) */")
        a = "/*@ With l Require Queue(p,l) Ensure Queue(p,l) */"
        b = a.replace("With l", "With (values : list Z)").replace(",l", ",values")
        self.assertEqual(key(a, sig), key(b, sig))
        self.assertEqual(key(a + "\n" + a, sig), key(b + "\n" + b, sig))
        self.assertNotEqual(key(a, sig), key(b.replace("list Z", "Z"), sig))
        self.assertNotEqual(key(a, sig), key(a.replace("Queue(p,l)", "Queue(q,l)"), sig))
        self.assertNotEqual(key(a, sig), key(a.replace("Ensure Queue", "Ensure exists l, Queue"), sig))
        self.assertNotEqual(key(a.replace("Queue(p,l)", "Queue(p->l,l)"), sig),
                            key(b.replace("Queue(p,values)", "Queue(p->values,values)"), sig))

    def test_manifest_and_controls(self):
        rows = load_json(EVAL_ROOT / "manifests/verdict_cases.json")["cases"]
        self.assertEqual(len(rows), 11)
        for root in (EVAL_ROOT / "dataset/verdict").glob("*/task.json"):
            task = load_json(root)
            fixed_interfaces((root.parent / task["source"]).read_text(), task)

    def test_concurrent_docker_removal_is_idempotent(self):
        from unittest.mock import patch
        replies = [subprocess.CompletedProcess([], 1, "", "removal of container is already in progress"),
                   subprocess.CompletedProcess([], 1, "", "Error: No such container: example")]
        with patch("lib.live.subprocess.run", side_effect=replies) as docker:
            remove_container("example")
            self.assertEqual(docker.call_count, 2)

    def test_model_rpc_cancelled_before_first_response(self):
        from unittest.mock import patch
        from concurrent.futures import ThreadPoolExecutor
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            stub = root / "codex-personal"
            stub.write_text("#!/bin/sh\nexec sleep 30\n")
            stub.chmod(0o755)
            cfg = load_json(EVAL_ROOT / "configs/verdict_formal.json")
            control = AttemptControl()
            with patch.dict(os.environ, PATH=str(root) + ":" + os.environ["PATH"]), ThreadPoolExecutor() as pool:
                pending = pool.submit(infer, cfg["account"], cfg["worker"], "fixture", root / "rpc",
                                      timeout=15, control=control)
                deadline = time.monotonic()+3
                while not control.active and time.monotonic() < deadline:
                    time.sleep(.01)
                self.assertTrue(control.active)
                started = time.monotonic()
                control.cancel()
                with self.assertRaises((RuntimeError, BrokenPipeError, InterruptedError)):
                    pending.result(timeout=2)
                self.assertLess(time.monotonic() - started, 2)
                self.assertFalse(control.active)

    def test_exclusive_host_lock(self):
        with tempfile.TemporaryDirectory() as tmp:
            run = Path(tmp)
            (run / "controller").mkdir()
            with run_lock(run), self.assertRaises(RuntimeError):
                with run_lock(run):
                    self.fail("lock was shared")

    def test_failed_selection_admission_makes_zero_dispatches(self):
        from contextlib import redirect_stdout
        from io import StringIO
        from unittest.mock import patch
        import verdict_runner
        case = "Algorithms__non_overlapping_intervals"
        config = EVAL_ROOT / "configs/verdict_formal.json"
        with tempfile.TemporaryDirectory() as tmp:
            run = Path(tmp) / "runs/test"
            (run / "controller").mkdir(parents=True)
            save_json(run / "run.json", {"cases": {case: "rocq/solution.c"}, "config": load_json(config)})
            argv = ["verdict_runner.py", "--config", str(config), "--run-id", "test", "--case", case]
            with patch.object(verdict_runner, "EVAL_ROOT", Path(tmp)), patch.object(sys, "argv", argv), \
                    patch.object(verdict_runner, "reap"), patch.object(verdict_runner, "check_ready", return_value=False), \
                    patch.object(verdict_runner, "run_case") as dispatch, redirect_stdout(StringIO()):
                self.assertEqual(verdict_runner.main(), 2)
                dispatch.assert_not_called()

    def test_skip_requires_real_kernel_receipts(self):
        from verdict_runner import completed
        with tempfile.TemporaryDirectory() as tmp:
            run = Path(tmp)
            receipt = "cases/example/attempts/f/1/audit/receipts/result.json"
            save_json(run / "controller/example/summary.json", {"coqchk_passed": True, "versions": {"f": 1},
                                                               "certificates": {"f": receipt}})
            self.assertFalse(completed(run, "example"))
            save_json(run / receipt, {"status": "passed", "final_interfaces": ["example_goal_check"]})
            self.assertTrue(completed(run, "example"))

    def schedule(self, run, worker):
        public = run / "cases/sample/workspace"
        public.mkdir(parents=True)
        (public / "input.c").write_text("int g(){return 1;} int f(){return g();}")
        cfg = load_json(EVAL_ROOT / "configs/verdict_formal.json")
        cfg.update(case_timeout_seconds=20)
        save_json(run / "run.json", {"cases": {"sample": "input.c"}, "config": cfg})
        shutil.copyfile(EVAL_ROOT / "runtime/run_container.py", run / "container.py")
        return run_case(run, "sample", worker=worker)

    def exercise_supply(self, with_docker):
        began = threading.Event()
        a = "/*@ With l Require sll(p,l) Ensure sll(p,l) */"
        b = a.replace("With l", "With (xs: list Z)").replace(",l", ",xs")
        with tempfile.TemporaryDirectory() as tmp:
            run = Path(tmp)
            def worker(run, case, fn, index, graph, snapshot, versions, demands, deadline, announce, previous, control):
                assumed = {"g": snapshot["g"] or a} if fn == "f" else {}
                announce(fn, index, assumed)
                if fn == "g":
                    self.assertTrue(began.wait(8))
                elif index == 1 and with_docker:
                    with container(run, run / "cases/sample/workspace", deadline, control=control) as execute:
                        began.set()
                        execute(["sleep", "30"])
                else:
                    began.set()
                return {"attempt":index,"function":fn,"coqchk_passed":True,"contract":
                        ("/*@ Require emp Ensure emp */" if with_docker else b) if fn == "g" else a,
                        "receipt":"fixture","assumed":assumed,"exports":0,"proof_lines":0,"total_tokens":0}
            result = self.schedule(run, worker)
            self.assertEqual(result["status"], "passed")
            if with_docker:
                self.assertEqual(result["cancelled_attempts"], 1)
                self.assertLess(result["conflicts"][0]["cancel_release_latency_s"], 5)
                names = subprocess.check_output(["docker", "ps", "-aq", "--filter",
                                                  "label=hv.eval.run=" + run.name])
                self.assertFalse(names.strip())
            else:
                self.assertEqual(result["reconciliation_round"], 0)
                self.assertEqual(result["alpha_equivalent_skipped"], 1)
                self.assertEqual(len(result["attempts"]), 2)

    @unittest.skipUnless(os.environ.get("HV_TEST_DOCKER"), "set HV_TEST_DOCKER=1 for command limits")
    def test_hard_command_limit_and_readonly_history(self):
        with tempfile.TemporaryDirectory() as tmp:
            run = Path(tmp)
            ws = run / "cases/sample/workspace"
            ws.mkdir(parents=True)
            cfg = load_json(EVAL_ROOT / "configs/verdict_formal.json")
            save_json(run / "run.json", {"config": cfg})
            shutil.copyfile(EVAL_ROOT / "runtime/run_container.py", run / "container.py")
            reference = ws / "previous_attempt_manual.v"
            reference.write_text("Proof. reflexivity. Qed.")
            mount = [(reference, "/workspace/previous_attempt_manual.v")]
            with container(run, ws, time.monotonic()+10, readonly=mount) as execute:
                self.assertNotEqual(execute(["sh", "-c", "echo changed > previous_attempt_manual.v"]).returncode, 0)
                started = time.monotonic()
                proc = execute(["sh", "-c", "sleep 2; touch leaked"], .15)
                self.assertNotEqual(proc.returncode, 0)
                self.assertLess(time.monotonic()-started, 2)
                self.assertEqual(execute(["sh", "-c", "sleep 2; test ! -e leaked"]).returncode, 0)
                self.assertEqual(reference.read_text(), "Proof. reflexivity. Qed.")

    def test_alpha_publication_retains_caller(self):
        self.exercise_supply(False)

    @unittest.skipUnless(os.environ.get("HV_TEST_DOCKER"), "set HV_TEST_DOCKER=1 for live cancellation")
    def test_invalidation_removes_live_container_and_releases_slot(self):
        self.exercise_supply(True)

