#!/usr/bin/env python3
"""Page through a feedback index without hiding later obligations or worker namespaces."""
import argparse
import json
from pathlib import Path


def overview(index, page=1, page_size=20):
    if page_size < 1 or page_size > 40:
        raise ValueError("page_size must be between 1 and 40")
    batch = index.get("schema") == "qcp.function-batch-index.v1"
    sequence = index.get('schema') == 'qcp.program-point-sequence-index.v1'
    entries = index["functions"] if batch else index['queries'] if sequence else index["records"]
    pages = max(1, (len(entries) + page_size - 1) // page_size)
    if not 1 <= page <= pages:
        raise ValueError(f"page must be between 1 and {pages}")
    start = (page - 1) * page_size
    rows = []
    for item in entries[start:start + page_size]:
        if batch or sequence:
            rows.append({key: item.get(key) for key in
                         (("namespace", "name", "exit_code", "index", "error") if batch else
                          ('namespace','point','returncode','status','index','error'))})
            continue
        loc = item.get("source_location") or {}
        rows.append({
            "id": item["id"], "role": item.get("role"),
            "location": [loc.get("file"), loc.get("line"), loc.get("column")],
            "scope": item.get("target_scope"),
            "call": [item.get("callee"), item.get("call_instance")],
            "snapshot_role": item.get("snapshot_role"),
            "derivation": item.get("specification_derivation"),
            "pre_post_present": [item.get("pre_present"), item.get("post_present")],
            "entry_warning_count": len(item.get("entry_identity_warnings") or []),
            "consumed_cell_warning_count": len(item.get("consumed_cell_warnings") or []),
            "raw": item["file"],
        })
    return {
        "header": {
            # Older indexes called the feedback JSON hash source_sha256.
            # Display its actual scope even when reading those archived indexes.
            "feedback_sha256": (index["feedback_sha256"] if "feedback_sha256" in index
                                else index["source_sha256"]),
            "feedback_hash_scope": "indexed feedback JSON bytes, not candidate C source",
            "page": page, "pages": pages, "total_entries": len(entries),
            "entry_range": [start + 1, start + len(rows)] if rows else [],
            "counts": index["counts"], "observations": index["observations"],
            "fatal_error_present": bool(index.get("fatal_error")),
            "navigation_only": True,
            "instruction": ("Read each worker index separately; IDs are worker-local." if batch else
                            "Read each query index separately; IDs are query-local." if sequence else
                            "Read all overview pages, then original PRE/POST for each boundary being changed. "
                            "A listed or read record is not a discharged obligation."),
        },
        "entries": rows,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=Path, help="index.json or its containing directory")
    parser.add_argument("--page", type=int, default=1)
    parser.add_argument("--page-size", type=int, default=20)
    args = parser.parse_args()
    path = args.index / "index.json" if args.index.is_dir() else args.index
    try:
        view = overview(json.loads(path.read_text()), args.page, args.page_size)
    except (ValueError, KeyError) as error:
        parser.error(str(error))
    print(json.dumps(view["header"], ensure_ascii=False))
    for item in view["entries"]:
        print(json.dumps(item, ensure_ascii=False, separators=(",", ":")))


if __name__ == "__main__":
    main()
