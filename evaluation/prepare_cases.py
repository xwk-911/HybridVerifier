#!/usr/bin/env python3
"""Prepare cleaned datasets and private ground truth for RQ1, RQ2, and RQ3.

Generates:
  - evaluation/dataset/verdict/<case_id>/      (cleaned initial tasks, no proofs/helper specs)
  - evaluation/groundtruth/verdict/<case_id>/  (host-side verified Rocq ground truth)
  - evaluation/manifests/verdict_cases.json
  - evaluation/dataset/rq1/<case_id>/          (RQ1 spec-bug localization tasks)
  - evaluation/groundtruth/rq1/<case_id>/      (host-side ground truth labels + fixed refs)
  - evaluation/manifests/rq1_cases.json
"""
from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path
import re
import shutil
from typing import Any

from lib.functions import annotations, call_graph, contracts, external_declarations, fixed_interfaces, scan
from lib.common import EVAL_ROOT, save_json

WORKSPACE_ROOT = EVAL_ROOT.parent.parent  # /home/kevinx/sac-c-parser-cloud
ORIG_EVAL = WORKSPACE_ROOT / "evaluation"
PV_BENCH = WORKSPACE_ROOT / "PV-bench" / "benchmarks"
ORS_ROOT = ORIG_EVAL / "experiments" / "origin-rework-screen"
HV_EXAMPLES = EVAL_ROOT.parent / "examples"

SKIP_SUFFIXES = {".vo", ".vos", ".vok", ".glob", ".aux", ".cache", ".pyc", ".o", ".zip"}
SKIP_NAMES = {".lia.cache", ".nia.cache", ".nra.cache", "__pycache__"}


def copy_clean_tree(src: Path, dst: Path) -> int:
    """Copy source text files only (skipping Coq compiled binaries and caches)."""
    copied = 0
    if dst.exists():
        shutil.rmtree(dst)
    dst.mkdir(parents=True, exist_ok=True)
    for item in sorted(src.rglob("*")):
        rel = item.relative_to(src)
        if any(part in SKIP_NAMES or part.startswith(".") for part in rel.parts):
            continue
        if item.is_dir():
            (dst / rel).mkdir(parents=True, exist_ok=True)
            continue
        if item.suffix in SKIP_SUFFIXES:
            continue
        out = dst / rel
        out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(item, out)
        copied += 1
    return copied



def copy_header_with_deps(header_src: Path, dst_dir: Path) -> None:
    dst_dir.mkdir(parents=True, exist_ok=True)
    dst_h = dst_dir / header_src.name
    shutil.copy2(header_src, dst_h)
    h_text = header_src.read_text(encoding="utf-8", errors="ignore")
    for strat in re.findall(r'include\s+strategies\s+"([^"]+)"', h_text):
        for cand in [header_src.parent / strat, HV_EXAMPLES / strat]:
            if cand.exists():
                shutil.copy2(cand, dst_dir / strat)
                break

def slugify(case_rel: str) -> str:
    return case_rel.replace("/", "__").replace(" ", "_")


# ---------------------------------------------------------------------------
# RQ2 & RQ3: Verdict End-to-End Multi-Function Cases (20 verified cases)
# ---------------------------------------------------------------------------

VERDICT_SELECTION: list[tuple[str, str]] = [
    # Data structures, Engineering & Projects (10)
    ("Data_structures/singly_linked_list", "data_structure_heap"),
    ("Data_structures/sll_queue", "data_structure_heap"),
    ("Data_structures/dll_queue", "data_structure_heap"),
    ("Data_structures/stack", "data_structure_heap"),
    ("Data_structures/priority_queue", "data_structure_heap"),
    ("Data_structures/binary_indexed_tree", "data_structure_array"),
    ("Projects/verifast_two_stack_queue", "project_multi_func"),
    ("Projects/verifast_composite_count", "project_multi_func"),
    ("Projects/vst_bst_update_lookup", "project_multi_func"),
    ("Projects/verifast_sentinel_splice", "project_multi_func"),
    # Multi-function Algorithms (6)
    ("Algorithms/sll_insertion_sort", "algorithm_heap"),
    ("Algorithms/sll_merge_sort", "algorithm_heap"),
    ("Algorithms/kosaraju", "algorithm_graph"),
    ("Algorithms/kruskal_union_find", "algorithm_graph"),
    ("Algorithms/non_overlapping_intervals", "algorithm_multi_func"),
    ("Algorithms/discretize", "algorithm_multi_func"),
    # Multi-function Codeforces (4)
    ("Codeforces/examples_shard00/P087_1513F_swapping_problem", "codeforces_multi_func"),
    ("Codeforces/examples_shard01/P081_432E_square_tiling", "codeforces_multi_func"),
    ("Codeforces/examples_shard01/P085_498D_traffic_jams_in_the_land", "codeforces_multi_func"),
    ("Codeforces/examples_shard01/P090_1027G_x_mouse_in_the_campus", "codeforces_multi_func"),
]


def prepare_project(rel, src, dest):
    # PV-bench supplies an entry-only specification with the original executable C.
    rocq = dest / "rocq"
    rocq.mkdir(parents=True, exist_ok=True)
    shutil.copy2(src / "problem.md", dest)
    shutil.copy2(src / "rocq/solution_spec.c", rocq / "solution.c")
    definitions = ["rocq/spec_lib.v", "rocq/helper_lib.v"]
    if (src / "rocq/math_audit.v").is_file():
        definitions.append("rocq/math_audit.v")
    for name in definitions:
        shutil.copy2(src / name, dest / name)
    manifest = json.loads((src / "manifest.json").read_text())
    text = (rocq / "solution.c").read_text()
    interfaces = contracts(text)
    entries = manifest["entry_functions"]
    if set(fn for fn, value in interfaces.items() if value) != set(entries):
        raise ValueError("Expected an entry-contract-only project task")
    save_json(dest / "task.json", {"case": rel, "source": "rocq/solution.c",
        "entry_functions": entries, "public_definitions": definitions,
        "fixed_contracts": [{"function":fn, "role":"entry", "text":interfaces[fn]} for fn in entries],
        "fixed":["C tokens", "entry contracts", "external library interfaces", "public mathematical definitions"]})


# Keep the original controls reproducible and repair their public interfaces too.
VERDICT_CONTROLS = [
    ("Engineering/minisat/vec", "engineering_heap"),
    ("Data_structures/functional_queue", "data_structure_heap"),
    ("Data_structures/priority_queue_decrease_key", "data_structure_heap"),
]


def restore_external_interfaces(public, reference):
    path = public / "rocq/solution.c"
    source = path.read_text()
    metadata = json.loads((public / "task.json").read_text())
    annotated = reference / "rocq/solution_annotated.c"
    by_name = {}
    def collect(path):
        text = path.read_text()
        definitions, declarations = scan(text)
        for name, start, end in declarations:
            values = annotations(text[start:end])
            if values and name not in definitions:
                choices = by_name.setdefault(name, [])
                if values not in choices:
                    choices.append(values)
    collect(annotated)
    pending = [annotated]
    visited = {annotated}
    while pending:
        including = pending.pop()
        for rel in re.findall(r'^\s*#\s*include\s+"([^"]+)"', including.read_text(), re.M):
            header = including.parent / rel
            if header.is_file() and header not in visited:
                collect(header)
                visited.add(header)
                pending.append(header)
    fixed = [item for item in metadata["fixed_contracts"] if item["role"] != "external_interface"]
    changes = []
    for name, start, end in external_declarations(source):
        choices = by_name.get(name, [])
        if not choices:
            raise ValueError(f"{reference.name}: ambiguous or missing reference for {name}")
        values = tuple(dict.fromkeys(a for group in choices for a in group))
        fixed.extend({"function": name, "role": "external_interface", "text": a} for a in values)
        if annotations(source[start:end]) != values:
            changes.append((start, end, "\n" + "\n".join(values) + "\n"))
    for start, end, replacement in reversed(changes):
        source = source[:start] + replacement + source[end:]
    # Preserve the existing order and records for already-correct interfaces.
    ordered = []
    for item in metadata["fixed_contracts"]:
        if item in fixed:
            ordered.append(item)
            fixed.remove(item)
    metadata["fixed_contracts"] = ordered + fixed
    fixed_interfaces(source, metadata)
    if changes:
        path.write_text(source)
    save_json(public / "task.json", metadata)


def prepare_verdict_dataset() -> list[dict[str, Any]]:
    entries: list[dict[str, Any]] = []
    ds_root = EVAL_ROOT / "dataset" / "verdict"
    gt_root = EVAL_ROOT / "groundtruth" / "verdict"
    ds_root.mkdir(parents=True, exist_ok=True)
    gt_root.mkdir(parents=True, exist_ok=True)

    for rel, category in VERDICT_SELECTION + VERDICT_CONTROLS:
        case_id = slugify(rel)
        src_ds = ORIG_EVAL / "dataset" / rel
        if rel.startswith("Projects/"):
            src_gt = PV_BENCH / rel
        else:
            src_gt = ORIG_EVAL / "groundtruth" / rel

        if not src_ds.exists() and not rel.startswith("Projects/"):
            raise FileNotFoundError(f"Missing cleaned source dataset: {src_ds}")
        if not src_gt.exists():
            raise FileNotFoundError(f"Missing groundtruth source: {src_gt}")

        dst_ds = ds_root / case_id
        dst_gt = gt_root / case_id
        if src_ds.is_dir():
            copy_clean_tree(src_ds, dst_ds)
        else:
            prepare_project(rel, src_gt, dst_ds)
        copy_clean_tree(src_gt, dst_gt)

        restore_external_interfaces(dst_ds, dst_gt)
        task_meta = json.loads((dst_ds / "task.json").read_text(encoding="utf-8"))
        c_path = dst_ds / "rocq" / "solution.c"
        graph = call_graph(c_path.read_text(encoding="utf-8"))

        entry_fns = task_meta.get("entry_functions") or (
            [task_meta["entry_function"]] if task_meta.get("entry_function") else list(graph.keys())[-1:]
        )

        # Ensure header files referenced by #include "..." exist alongside solution.c
        c_text = c_path.read_text(encoding="utf-8")
        for inc in re.findall(r'#include\s+"([^"]+)"', c_text):
            target_h = c_path.parent / inc
            if not target_h.exists():
                for cand in [src_gt / "rocq" / inc, src_gt / inc, HV_EXAMPLES / inc]:
                    if cand.exists():
                        target_h.parent.mkdir(parents=True, exist_ok=True)
                        copy_header_with_deps(cand, target_h.parent)
                        break

        if (rel, category) in VERDICT_CONTROLS:
            continue
        pending = json.loads((dst_gt / "manifest.json").read_text()).get("verification", {}).get("rocq_proof_checked") is False
        status = "pending" if pending else "complete"
        if not pending and not list((dst_gt / "rocq/groundtruth").glob("*_proof_manual.v")):
            raise ValueError("Missing reference proof: " + rel)
        entries.append(
            {
                "case_id": case_id,
                "origin_case": rel,
                "reference_proof_status": status,
                "category": category,
                "source_file": str(c_path.relative_to(EVAL_ROOT)),
                "spec_lib": str((dst_ds / "rocq" / "spec_lib.v").relative_to(EVAL_ROOT)),
                "entry_functions": entry_fns,
                "function_count": len(graph),
                "functions": list(graph.keys()),
                "call_graph": graph,
                "groundtruth_dir": str(dst_gt.relative_to(EVAL_ROOT)),
                "groundtruth_spec": str((dst_gt / "rocq" / "solution_spec.c").relative_to(EVAL_ROOT))
                if (dst_gt / "rocq" / "solution_spec.c").exists()
                else None,
                "groundtruth_annotated": str((dst_gt / "rocq" / "solution_annotated.c").relative_to(EVAL_ROOT))
                if (dst_gt / "rocq" / "solution_annotated.c").exists()
                else None,
            }
        )

    save_json(
        EVAL_ROOT / "manifests" / "verdict_cases.json",
        {
            "schema": "hybrid-eval.verdict-manifest.v1",
            "description": "Multi-function C benchmarks with cleaned initial tasks and host-side reference artifacts. Project reference proofs may be pending.",
            "total_cases": len(entries),
            "cases": entries,
        },
    )
    return entries


# ---------------------------------------------------------------------------
# RQ1: Spec-Bug Localization Micro-Benchmark (30 cases with ground truth)
# ---------------------------------------------------------------------------

ORS_RQ1_CASES: list[dict[str, Any]] = [
    # Memory / pointer-binding / ownership bugs (10)
    {
        "origin_case": "AlgoVeri/bst_zigzag",
        "target_function": "rotate_right",
        "clause": "Ensure",
        "category": "memory_ownership",
        "summary": "Return postcondition requires HeapTree at nodes@pre/root@pre, but premises only constrain updated nodes without linking nodes == nodes@pre.",
    },
    {
        "origin_case": "AlgoVeri/bst_zigzig",
        "target_function": "rotate_right",
        "clause": "Ensure",
        "category": "memory_ownership",
        "summary": "Return goal leaves nodes@pre/root@pre unconstrained relative to current nodes base, making required heap ownership unreachable.",
    },
    {
        "origin_case": "AlgoVeri/llrbt_insert",
        "target_function": "fixup_rb",
        "clause": "Ensure",
        "category": "memory_ownership",
        "summary": "fixup_rb return VCs require HeapTree at unconstrained nodes@pre while ownership is only held at current nodes.",
    },
    {
        "origin_case": "AlgoVeri/llrbt_flipcolor",
        "target_function": "algoveri_llrbt_flipcolor",
        "clause": "Ensure",
        "category": "memory_ownership",
        "summary": "Return postcondition demands heap ownership at unconstrained nodes@pre/root@pre.",
    },
    {
        "origin_case": "AlgoVeri/llrbt_rotateright",
        "target_function": "algoveri_llrbt_rotateright",
        "clause": "Ensure",
        "category": "memory_ownership",
        "summary": "Return postcondition demands heap ownership at unconstrained nodes@pre/root@pre.",
    },
    {
        "origin_case": "AlgoVeri/linearsys_gf2",
        "target_function": "algoveri_linearsys_gf2",
        "clause": "Ensure",
        "category": "memory_ownership",
        "summary": "Return goals quantify over unlinked current array pointers and entry pointers, failing to return ownership at entry addresses.",
    },
    {
        "origin_case": "AlgoVeri/segmenttree_query",
        "target_function": "algoveri_segmenttree_build_from_array",
        "clause": "Ensure",
        "category": "memory_ownership",
        "summary": "Build return postcondition requires array ownership at a@pre and nodes@pre without retaining equality to current pointers.",
    },
    {
        "origin_case": "Projects/verifast_sentinel_splice",
        "target_function": "queue_splice",
        "clause": "Inv",
        "category": "memory_ownership",
        "summary": "Loop invariant owns current sentinel queues but omits first == first@pre, breaking return ownership at first@pre.",
    },
    {
        "origin_case": "Projects/vst_fifo_batch",
        "target_function": "fifo_fill",
        "clause": "Inv",
        "category": "memory_ownership",
        "summary": "Loop invariant drops entry pointer link q == q@pre, so loop exit cannot satisfy postcondition fifo ownership at q@pre.",
    },
    {
        "origin_case": "Algorithms/prim_adjacency_matrix_return_matrix",
        "target_function": "prim_adjacency_matrix_return_matrix",
        "clause": "Inv",
        "category": "memory_ownership",
        "summary": "Missing 0 <= i < n guard allows empty segment i == n while demanding an owned pointer cell at mst + i * sizeof(PTR).",
    },
    # Pure logic / boundary / semantic invariant bugs (8)
    {
        "origin_case": "AlgoVeri/bipartite_check",
        "target_function": "algoveri_bipartite_check",
        "clause": "Assert",
        "category": "pure_logic",
        "summary": "Post-BFS cutpoint admits s == n instead of strict s < n required by the next outer iteration.",
    },
    {
        "origin_case": "AlgoVeri/edmond_karp",
        "target_function": "algoveri_edmond_karp",
        "clause": "Inv",
        "category": "pure_logic",
        "summary": "Invariant omits source-parent constraint on path array ps, admitting a 2-node counterexample.",
    },
    {
        "origin_case": "AlgoVeri/llrbt_delete",
        "target_function": "fixup_rb",
        "clause": "Assert",
        "category": "pure_logic",
        "summary": "Pre-rotation Assert omits color/child guard, yielding an inconsistent obligation (1 == 0) on a 2-node black tree.",
    },
    {
        "origin_case": "AlgoVeri/max_matching",
        "target_function": "algoveri_max_matching",
        "clause": "Inv",
        "category": "pure_logic",
        "summary": "Invariant allows a free right vertex to be marked visited while reporting augmenting-path failure.",
    },
    {
        "origin_case": "AlgoVeri/unionfind_find",
        "target_function": "algoveri_unionfind_find",
        "clause": "Inv",
        "category": "pure_logic",
        "summary": "Invariant drops n == n@pre and allows negative n@pre = -1 on a 1-element forest.",
    },
    {
        "origin_case": "Projects/verifast_composite_count",
        "target_function": "subtree_get_count",
        "clause": "Ensure",
        "category": "pure_logic",
        "summary": "Helper return contract mismatches count/tree relation on a 1-node tree.",
    },
    {
        "origin_case": "Algorithms/kosaraju",
        "target_function": "kosaraju",
        "clause": "Inv",
        "category": "pure_logic",
        "summary": "Invariant allows visited record from one vertex ordering to be reused for a different ordering (4-vertex counterexample).",
    },
    {
        "origin_case": "Algorithms/concatenating_numbers",
        "target_function": "quicksort_numbers",
        "clause": "Inv",
        "category": "pure_logic",
        "summary": "Partition invariant omits scan < high, allowing scan == high and failing scan + 1 <= high.",
    },
]


def _motivating_c(detach_bug: bool, insertion_missing_sorted: bool) -> str:
    detach_ensure = (
        """      Ensure exists h q a T,
             L == cons(a, T) &&
             (data_at(pp, struct list *, q) * sll(q, T) *
              data_at(&(h->data), int, a) *
              undef_data_at(&(h->next), struct list *))"""
        if detach_bug
        else """      Ensure exists q a T,
             L == cons(a, T) &&
             __return != 0 &&
             (data_at(pp, struct list *, q) * sll(q, T) *
              data_at(&(__return->data), int, a) *
              undef_data_at(&(__return->next), struct list *))"""
    )
    ins_ensure = (
        """      Ensure exists T,
             sll(__return, T) && Permutation(app(R, cons(a, nil)), T)"""
        if insertion_missing_sorted
        else """      Ensure exists T,
             sll(__return, T) && Permutation(app(R, cons(a, nil)), T) &&
             (increasing(R) => increasing(T))"""
    )
    return f"""#include "sll_def.h"

/*@ Import Coq Require Import sll_insert_sort_lib */

/*@ Extern Coq (Permutation: list Z -> list Z -> Prop)
               (increasing: list Z -> Prop)
 */

struct list *insertion(struct list *p, struct list *node)
  /*@ With R a
      Require node != 0 &&
              (sll(p, R) * data_at(&(node->data), int, a)
                         * undef_data_at(&(node->next), struct list *))
{ins_ensure}
  */
{{
    struct list *res = p;
    struct list **link = &res;
    /*@ Inv NL("link points into res; all nodes before *link have data < a; node is disjoint from res with data == a and writable next.") */
    while (*link != (void *)0 && (*link)->data < node->data)
        link = &(*link)->next;
    node->next = *link;
    *link = node;
    return res;
}}

struct list *detach_head(struct list **pp)
  /*@ With p L
      Require p != 0 &&
              (data_at(pp, struct list *, p) * sll(p, L))
{detach_ensure}
  */
{{
    struct list *node = *pp;
    *pp = node->next;
    return node;
}}

struct list *insertion_sort(struct list *p)
  /*@ With L
      Require sll(p, L)
      Ensure exists T, sll(__return, T) &&
             Permutation(L, T) &&
             NL("The returned list is in nondecreasing order.")
  */
{{
    if (p == (void *)0) return (void *)0;
    struct list *res = detach_head(&p);
    res->next = (void *)0;
    /*@ Inv
          NL("The lists at res and p own disjoint nodes.") &&
          NL("p roots the unprocessed suffix of L.") &&
          NL("res holds a permutation of the processed prefix.") &&
          NL("The values at res are in nondecreasing order.")
    */
    while (p != (void *)0) {{
        struct list *node = detach_head(&p);
        res = insertion(res, node);
    }}
    return res;
}}
"""


def _insertion_sort_variant(bug: str | None) -> str:
    req_next = "" if bug == "missing_next_perm" else " * undef_data_at(&(node->next), struct list *)"
    if bug == "missing_return_sll":
        ens = "Ensure exists l0, __return != 0 && l0 == insert(a, l) && emp"
    elif bug == "strict_order":
        ens = (
            "Ensure exists l0, __return != 0 && l0 == insert(a, l) && "
            "(forall (i: Z) (j: Z), (0 <= i && i < j && j < Zlength(l0)) => (Znth(i, l0, 0) < Znth(j, l0, 0))) && "
            "sll(__return, l0)"
        )
    else:
        ens = "Ensure exists l0, __return != 0 && l0 == insert(a, l) && sll(__return, l0)"

    return f"""#include "sll_def.h"

/*@ Import Coq Require Import sll_insert_sort_lib */

/*@ Extern Coq (Permutation: list Z -> list Z -> Prop)
               (increasing: list Z -> Prop)
               (insert: Z -> list Z -> list Z)
 */

struct list *insertion(struct list *p, struct list *node)
  /*@ With l a
      Require node != 0 && data_at(&(node->data), int, a) * sll(p, l){req_next}
      {ens}
  */
{{
    struct list *res = p;
    struct list **p2 = &res;
    /*@ Inv NL("p2 traverses the prefix of l whose elements are strictly less than a, separating prefix and suffix without overlap; node is disjoint with data == a.") */
    while (*p2 != (void *)0 && (*p2)->data < node->data) {{
        p2 = &((*p2)->next);
    }}
    node->next = *p2;
    *p2 = node;
    return res;
}}

struct list *insertion_sort(struct list *x)
  /*@ With l
      Require sll(x, l)
      Ensure exists l0, Permutation(l, l0) && increasing(l0) && sll(__return, l0)
  */
{{
    struct list *res = (void *)0, *p = x, *q;
    /*@ Inv NL("res and p own disjoint lists partitioning l; res is a nondecreasing permutation of the processed prefix and p roots the unprocessed suffix.") */
    while (p != (void *)0) {{
        q = p->next;
        res = insertion(res, p);
        p = q;
    }}
    return res;
}}
"""


def _sll_ops_variant(bug: str | None) -> str:
    rev_ens = "Ensure sll(__return, l)" if bug == "reverse_wrong_order" else "Ensure sll(__return, rev(l))"
    app_ens = (
        "Ensure exists h, sll(h, app(l1, l2))"
        if bug == "append_misbound_return"
        else "Ensure sll(__return, app(l1, l2))"
    )
    return f"""#include "sll_def.h"

int length(struct list *p)
  /*@ With l
      Require sll(p, l) && Zlength(l) <= 2147483647
      Ensure __return == Zlength(l) && sll(p@pre, l)
  */
{{
    int n = 0;
    struct list *cur = p;
    /*@ Inv NL("cur points to the remaining suffix of l; n equals the number of traversed nodes; original list ownership from p@pre is preserved.") */
    while (cur != (void *)0) {{
        n = n + 1;
        cur = cur->next;
    }}
    return n;
}}

struct list *reverse(struct list *p)
  /*@ With l
      Require sll(p, l)
      {rev_ens}
  */
{{
    struct list *w = (void *)0, *v = p;
    /*@ Inv NL("w and v own disjoint lists; rev(w) ++ v equals the original sequence l.") */
    while (v != (void *)0) {{
        struct list *t = v->next;
        v->next = w;
        w = v;
        v = t;
    }}
    return w;
}}

struct list *append(struct list *x, struct list *y)
  /*@ With l1 l2
      Require sll(x, l1) * sll(y, l2)
      {app_ens}
  */
{{
    struct list *t, *u;
    if (x == (void *)0) {{
        return y;
    }}
    t = x;
    u = t->next;
    /*@ Inv NL("t points to a node in x with next == u; the segment from x to t, node t, suffix u, and list y are disjoint and concatenate to l1 ++ l2.") */
    while (u != (void *)0) {{
        t = u;
        u = t->next;
    }}
    t->next = y;
    return x;
}}
"""


def prepare_rq1_dataset() -> list[dict[str, Any]]:
    entries: list[dict[str, Any]] = []
    ds_root = EVAL_ROOT / "dataset" / "rq1"
    gt_root = EVAL_ROOT / "groundtruth" / "rq1"
    ds_root.mkdir(parents=True, exist_ok=True)
    gt_root.mkdir(parents=True, exist_ok=True)

    ors_rows = {r["case"]: r for r in csv.DictReader((ORS_ROOT / "candidates.csv").open(encoding="utf-8"))}

    # --- Subset 1: 18 real first-export bugs from origin-rework-screen ---
    for item in ORS_RQ1_CASES:
        origin = item["origin_case"]
        row = ors_rows[origin]
        group, name = origin.split("/", 1)
        case_id = f"real__{slugify(origin)}"
        fe_dir = ORS_ROOT / "runs" / group / name / "reports" / row["first_export"] / "inputs"
        ref_dir = (ORIG_EVAL / "groundtruth" / origin) if group == "Algorithms" else (PV_BENCH / origin)

        dst_ds = ds_root / case_id
        dst_gt = gt_root / case_id
        copy_clean_tree(fe_dir, dst_ds)
        copy_clean_tree(ref_dir, dst_gt)

        bugs = [
            {
                "target_function": item["target_function"],
                "clause": item["clause"],
                "category": item["category"],
                "description": item["summary"],
                "failing_vc": row["vc"],
                "rocq_evidence": row["evidence"],
            }
        ]
        save_json(
            dst_gt / "groundtruth.json",
            {
                "case_id": case_id,
                "source_subset": "real_first_export",
                "origin_case": origin,
                "first_export": row["first_export"],
                "bugs": bugs,
            },
        )
        entries.append(
            {
                "case_id": case_id,
                "source_subset": "real_first_export",
                "origin_case": origin,
                "source_file": str((dst_ds / "solution.c").relative_to(EVAL_ROOT)),
                "groundtruth_dir": str(dst_gt.relative_to(EVAL_ROOT)),
                "bugs": bugs,
            }
        )

    # --- Subset 2: 6 controlled hybrid cross-procedure mutations ---
    controlled_muts = [
        (
            "mut__motivating_insertion_sort_detach",
            _motivating_c(detach_bug=True, insertion_missing_sorted=True),
            _motivating_c(detach_bug=False, insertion_missing_sorted=False),
            [
                {
                    "target_function": "detach_head",
                    "clause": "Ensure",
                    "category": "memory_ownership",
                    "description": "Detached node fields are bound to existential h instead of __return.",
                },
                {
                    "target_function": "insertion",
                    "clause": "Ensure",
                    "category": "pure_logic",
                    "description": "Postcondition omits sortedness preservation (increasing(R) => increasing(T)).",
                },
            ],
        ),
        (
            "mut__insertion_missing_next_perm",
            _insertion_sort_variant("missing_next_perm"),
            _insertion_sort_variant(None),
            [
                {
                    "target_function": "insertion",
                    "clause": "Require",
                    "category": "memory_ownership",
                    "description": "Require omits writable permission undef_data_at(&(node->next), struct list *).",
                }
            ],
        ),
        (
            "mut__insertion_missing_return_sll",
            _insertion_sort_variant("missing_return_sll"),
            _insertion_sort_variant(None),
            [
                {
                    "target_function": "insertion",
                    "clause": "Ensure",
                    "category": "memory_ownership",
                    "description": "Ensure returns emp instead of returning sll(__return, l0) ownership to caller.",
                }
            ],
        ),
        (
            "mut__insertion_strict_order",
            _insertion_sort_variant("strict_order"),
            _insertion_sort_variant(None),
            [
                {
                    "target_function": "insertion",
                    "clause": "Ensure",
                    "category": "pure_logic",
                    "description": "Ensure falsely claims strict ordering (<), refuted when inserting duplicate values (e.g., 1 into [1]).",
                }
            ],
        ),
        (
            "mut__sll_append_misbound_return",
            _sll_ops_variant("append_misbound_return"),
            _sll_ops_variant(None),
            [
                {
                    "target_function": "append",
                    "clause": "Ensure",
                    "category": "memory_ownership",
                    "description": "Ensure binds returned list ownership to fresh existential h instead of __return.",
                }
            ],
        ),
        (
            "mut__sll_reverse_wrong_order",
            _sll_ops_variant("reverse_wrong_order"),
            _sll_ops_variant(None),
            [
                {
                    "target_function": "reverse",
                    "clause": "Ensure",
                    "category": "pure_logic",
                    "description": "Ensure claims sll(__return, l) instead of reversed list sll(__return, rev(l)).",
                }
            ],
        ),
    ]

    for case_id, buggy_c, fixed_c, bugs in controlled_muts:
        dst_ds = ds_root / case_id
        dst_gt = gt_root / case_id
        for d in (dst_ds, dst_gt):
            if d.exists():
                shutil.rmtree(d)
            d.mkdir(parents=True, exist_ok=True)
            copy_header_with_deps(HV_EXAMPLES / "sll_def.h", d)
        (dst_ds / "solution.c").write_text(buggy_c, encoding="utf-8")
        (dst_gt / "solution_fixed.c").write_text(fixed_c, encoding="utf-8")
        save_json(
            dst_gt / "groundtruth.json",
            {
                "case_id": case_id,
                "source_subset": "controlled_hybrid_mutation",
                "bugs": bugs,
            },
        )
        entries.append(
            {
                "case_id": case_id,
                "source_subset": "controlled_hybrid_mutation",
                "source_file": str((dst_ds / "solution.c").relative_to(EVAL_ROOT)),
                "groundtruth_dir": str(dst_gt.relative_to(EVAL_ROOT)),
                "bugs": bugs,
            }
        )

    # --- Subset 3: 6 clean negative samples (bugs: []) for FPR measurement ---
    clean_custom = [
        ("neg__motivating_insertion_sort_fixed", _motivating_c(detach_bug=False, insertion_missing_sorted=False)),
        ("neg__sll_insertion_sort_hybrid", _insertion_sort_variant(None)),
        ("neg__singly_linked_list_hybrid", _sll_ops_variant(None)),
    ]
    for case_id, clean_c in clean_custom:
        dst_ds = ds_root / case_id
        dst_gt = gt_root / case_id
        for d in (dst_ds, dst_gt):
            if d.exists():
                shutil.rmtree(d)
            d.mkdir(parents=True, exist_ok=True)
            copy_header_with_deps(HV_EXAMPLES / "sll_def.h", d)
        (dst_ds / "solution.c").write_text(clean_c, encoding="utf-8")
        (dst_gt / "solution_reference.c").write_text(clean_c, encoding="utf-8")
        save_json(
            dst_gt / "groundtruth.json",
            {"case_id": case_id, "source_subset": "clean_hybrid_negative", "bugs": []},
        )
        entries.append(
            {
                "case_id": case_id,
                "source_subset": "clean_hybrid_negative",
                "source_file": str((dst_ds / "solution.c").relative_to(EVAL_ROOT)),
                "groundtruth_dir": str(dst_gt.relative_to(EVAL_ROOT)),
                "bugs": [],
            }
        )

    for rel in [
        "Data_structures/sll_queue",
        "Data_structures/dll_queue",
        "Data_structures/stack",
    ]:
        case_id = f"neg__{slugify(rel)}"
        src_gt = ORIG_EVAL / "groundtruth" / rel
        dst_ds = ds_root / case_id
        dst_gt = gt_root / case_id
        if dst_ds.exists():
            shutil.rmtree(dst_ds)
        dst_ds.mkdir(parents=True, exist_ok=True)
        copy_clean_tree(src_gt, dst_gt)

        shutil.copy2(src_gt / "rocq" / "solution_spec.c", dst_ds / "solution.c")
        if (src_gt / "rocq" / "spec_lib.v").exists():
            shutil.copy2(src_gt / "rocq" / "spec_lib.v", dst_ds / "spec_lib.v")
        c_text = (dst_ds / "solution.c").read_text(encoding="utf-8")
        for inc in re.findall(r'#include\s+"([^"]+)"', c_text):
            for cand in [src_gt / "rocq" / inc, src_gt / inc, HV_EXAMPLES / inc]:
                if cand.exists():
                    copy_header_with_deps(cand, dst_ds)
                    break

        save_json(
            dst_gt / "groundtruth.json",
            {
                "case_id": case_id,
                "source_subset": "clean_hybrid_negative",
                "origin_case": rel,
                "bugs": [],
            },
        )
        entries.append(
            {
                "case_id": case_id,
                "source_subset": "clean_hybrid_negative",
                "origin_case": rel,
                "source_file": str((dst_ds / "solution.c").relative_to(EVAL_ROOT)),
                "groundtruth_dir": str(dst_gt.relative_to(EVAL_ROOT)),
                "bugs": [],
            }
        )

    counts = {
        "total_cases": len(entries),
        "real_first_export": sum(1 for e in entries if e["source_subset"] == "real_first_export"),
        "controlled_hybrid_mutation": sum(1 for e in entries if e["source_subset"] == "controlled_hybrid_mutation"),
        "clean_hybrid_negative": sum(1 for e in entries if e["source_subset"] == "clean_hybrid_negative"),
        "total_bugs": sum(len(e["bugs"]) for e in entries),
        "memory_ownership_bugs": sum(
            1 for e in entries for b in e["bugs"] if b["category"] == "memory_ownership"
        ),
        "pure_logic_bugs": sum(
            1 for e in entries for b in e["bugs"] if b["category"] == "pure_logic"
        ),
    }

    save_json(
        EVAL_ROOT / "manifests" / "rq1_cases.json",
        {
            "schema": "hybrid-eval.rq1-manifest.v1",
            "description": "30-case RQ1 spec-bug localization benchmark (18 real Rocq-refuted first-export bugs + 6 controlled hybrid mutations + 6 clean negative samples).",
            "summary": counts,
            "cases": entries,
        },
    )
    return entries


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=["all", "verdict", "rq1"], default="all")
    args = parser.parse_args()

    if args.only in {"all", "verdict"}:
        v_cases = prepare_verdict_dataset()
        print(f"[Verdict] Prepared {len(v_cases)} cases with cleaned tasks & Rocq ground truth.")
    if args.only in {"all", "rq1"}:
        r_cases = prepare_rq1_dataset()
        n_bugs = sum(len(c["bugs"]) for c in r_cases)
        print(f"[RQ1] Prepared {len(r_cases)} cases ({n_bugs} labeled bugs + clean negatives) with ground truth.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
