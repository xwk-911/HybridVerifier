"""Exercise cross-thread event ordering without a model, Docker, or dataset."""
import json
from pathlib import Path
import sys
import tempfile
import threading
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from lib.common import save_json
from lib.verdict_schedule import run_case


class ReconciliationTest(unittest.TestCase):
    def test_supply_then_demand(self):
        with tempfile.TemporaryDirectory() as tmp:
            run = Path(tmp)
            source = run / "cases/example/workspace/sample.c"
            source.parent.mkdir(parents=True)
            source.write_text("int g(int x){return x;} int f(int x){return g(x);}")
            save_json(run / "run.json", {"cases":{"example":"sample.c"}, "config":{
                "case_timeout_seconds":5, "worker":{"timeout_seconds":5},
                "reconciliation":{"max_rounds":6},
                "concurrency":{"formal_worker_slots":2,"align_worker_slots":0}}})
            began = threading.Event()
            published = threading.Event()
            def worker(run, case, fn, idx, graph, snapshot, versions, demands, deadline, announce, previous, control):
                assumed = {}
                req = None
                if fn == "f":
                    assumed["g"] = snapshot["g"] or "assumed"
                    announce(fn,idx,assumed)
                    began.set()
                    if idx == 1:
                        published.wait(1)
                    elif idx == 2:
                        req = {"callee":"g","requested_contract":"strong","clause":"Ensure","evidence":"fixture"}
                    contract = "caller"
                else:
                    began.wait(1)
                    announce(fn,idx,{})
                    contract = "strong" if demands else "weak"
                    published.set()
                return {"attempt":idx,"function":fn,"coqchk_passed":True,"contract":contract,
                        "receipt":"fixture","demand":req,"assumed":assumed,"exports":1,
                        "proof_lines":3,"total_tokens":10,"token_usage_complete":True}
            result = run_case(run,"example",worker=worker)
            self.assertEqual(result["status"],"passed")
            self.assertEqual([r["direction"] for r in result["conflicts"]],["upward","downward"])
            self.assertEqual(result["wasted_vc_exports"],2)
            self.assertEqual(result["wasted_proof_lines"],6)
            self.assertTrue(result["overlaps"])
            events = [json.loads(l) for l in (run/"controller/events.jsonl").read_text().splitlines()]
            self.assertEqual(max(e["active"] for e in events if e["event"]=="dispatch"),2)
